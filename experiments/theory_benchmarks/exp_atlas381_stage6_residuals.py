#!/usr/bin/env python3
"""Atlas-381 Programme — Stage 6: Mechanistic Analysis of Prediction Failures & Regime of Validity (Section 6).

Investigates WHY the parameter-free exact two-hop curvature law succeeds in some structural
regimes and incurs errors in others across the expanded 381-network Atlas cohort:

  1. Exact two-hop residual eps_2hop = Delta_SI - Delta_2hop evaluated against all 8
     mechanistic diagnostics (higher-order propagation / frontier U/N2, path redundancy
     tree-vs-exact, finite-size saturation N_pred/N, temporal correlations F6/F5,
     persistent ties I5, hub/partner heterogeneity I4/I7, nonstationarity I1,
     simultaneity F1) for BOTH signed eps_2hop and absolute |eps_2hop|.
  2. Strictly leakage-free family-grouped 10x5-fold CV and Leave-One-Domain-Out (LODO)
     benchmark comparing M1..M7 (+ frozen Cap-4):
       - M1: Network size alone (log10 N)
       - M2: Conventional burstiness descriptors (F1..F8)
       - M3: Nine harmonized structural descriptors (I1..I9)
       - M4: Consensus structural regions (refit strictly inside training folds!)
       - M5: Parameter-free Exact 2-hop curvature prediction (unfitted!)
       - M6: Exact 2-hop + mechanistic residual correction (separate extension; uses ONLY
             local 2-hop-operator & structural observables, never DMP or MC!)
       - M7: Parameter-free Strict-time Temporal DMP
  3. Empirically learned low-dimensional Structural Regime of Validity (Section 6.2):
     learns out-of-sample decision boundaries in (higher-order frontier U/N2, branching
     gain R2, finite-size saturation N2/N, path redundancy) space via family-grouped CV
     (1D rule, depth-2 decision tree, logistic boundary) without assuming boundaries a priori.

Outputs:
    data/atlas381_residual_mechanisms.csv
    data/atlas381_residual_cv_benchmark.csv
    data/atlas381_residual_summary.json
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import stats
from scipy.cluster.hierarchy import fcluster
from sklearn.linear_model import LogisticRegression, RidgeCV
from sklearn.metrics import balanced_accuracy_score, roc_auc_score
from sklearn.model_selection import GroupKFold
from sklearn.preprocessing import OneHotEncoder, StandardScaler
from sklearn.tree import DecisionTreeClassifier

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from exp_atlas_geometry import I_COLS, run_consensus_clustering  # noqa: E402
from exp_atlas_region_dynamics import assign_oos_regions_weighted_knn  # noqa: E402

SEED = 20261212
N_BOOT = 1_000
F_COLS = [
    "F1_simultaneity", "F2_iet_burstiness", "F3_weibull_kappa", "F4_iet_cv",
    "F5_lag1_autocorr", "F6_renewal_defect", "F7_partner_switch", "F8_window_union_log_k",
]


def _family_weighted_eval(
    y: np.ndarray,
    yhat: np.ndarray,
    fams: np.ndarray,
    seed: int = SEED,
) -> dict[str, Any]:
    m = np.isfinite(y) & np.isfinite(yhat)
    y = y[m]; yhat = yhat[m]; fams = fams[m]
    if len(y) < 5:
        return {"n_networks": int(len(y))}
    s_f = pd.Series(fams)
    w = (1.0 / s_f.map(s_f.value_counts()).to_numpy(float))
    w = w / np.sum(w)

    def _m(yv: np.ndarray, pv: np.ndarray, wv: np.ndarray | None) -> dict[str, float]:
        if wv is None:
            r = float(stats.pearsonr(pv, yv).statistic) if np.std(pv) > 1e-12 and np.std(yv) > 1e-12 else float("nan")
            rho = float(stats.spearmanr(pv, yv).statistic) if np.std(pv) > 1e-12 and np.std(yv) > 1e-12 else float("nan")
            mae = float(np.mean(np.abs(pv - yv)))
            rmse = float(np.sqrt(np.mean((pv - yv) ** 2)))
            r2 = float(1.0 - np.sum((yv - pv) ** 2) / max(np.sum((yv - np.mean(yv)) ** 2), 1e-12))
            nt = np.abs(yv) > 0.02
            sacc = float(np.mean((yv[nt] > 0) == (pv[nt] > 0))) if nt.sum() >= 2 else float("nan")
            bacc = float(balanced_accuracy_score(yv[nt] > 0, pv[nt] > 0)) if nt.sum() >= 2 and len(np.unique(yv[nt] > 0)) == 2 else float("nan")
        else:
            mx = float(np.sum(wv * pv)); my = float(np.sum(wv * yv))
            dx = pv - mx; dy = yv - my
            vx = float(np.sum(wv * dx * dx)); vy = float(np.sum(wv * dy * dy))
            r = float(np.sum(wv * dx * dy) / math.sqrt(vx * vy)) if vx > 1e-12 and vy > 1e-12 else float("nan")
            rx = stats.rankdata(pv); ry = stats.rankdata(yv)
            mrx = float(np.sum(wv * rx)); mry = float(np.sum(wv * ry))
            drx = rx - mrx; dry = ry - mry
            vrx = float(np.sum(wv * drx * drx)); vry = float(np.sum(wv * dry * dry))
            rho = float(np.sum(wv * drx * dry) / math.sqrt(vrx * vry)) if vrx > 1e-12 and vry > 1e-12 else float("nan")
            mae = float(np.sum(wv * np.abs(pv - yv)))
            rmse = float(math.sqrt(np.sum(wv * (pv - yv) ** 2)))
            r2 = float(1.0 - np.sum(wv * (yv - pv) ** 2) / max(np.sum(wv * (yv - my) ** 2), 1e-12))
            nt = np.abs(yv) > 0.02
            if nt.sum() >= 2:
                wn = wv[nt] / np.sum(wv[nt])
                yp = yv[nt] > 0; xp = pv[nt] > 0
                sacc = float(np.sum(wn * (yp == xp)))
                tpr = float(np.sum(wn[yp] * xp[yp]) / np.sum(wn[yp])) if yp.sum() else float("nan")
                tnr = float(np.sum(wn[~yp] * (~xp[~yp])) / np.sum(wn[~yp])) if (~yp).sum() else float("nan")
                bacc = 0.5 * (tpr + tnr) if np.isfinite(tpr) and np.isfinite(tnr) else float("nan")
            else:
                sacc = bacc = float("nan")
        return {"pearson_r": r, "spearman_rho": rho, "mae": mae, "rmse": rmse, "r2": r2, "sign_acc": sacc, "balanced_acc": bacc}

    net_m = _m(y, yhat, None)
    fam_m = _m(y, yhat, w)

    # Canonical-family cluster bootstrap 95% CIs
    u_f = np.unique(fams)
    idx_f = [np.flatnonzero(fams == fid) for fid in u_f]
    nf = len(u_f)
    rng = np.random.default_rng(seed)
    br = np.empty(N_BOOT, float); bmae = np.empty(N_BOOT, float); br2 = np.empty(N_BOOT, float)
    for b in range(N_BOOT):
        pk = rng.integers(0, nf, size=nf)
        rb = np.concatenate([idx_f[i] for i in pk])
        wb = np.concatenate([np.full(len(idx_f[i]), 1.0 / (nf * len(idx_f[i]))) for i in pk])
        cm = _m(y[rb], yhat[rb], wb)
        br[b] = cm["pearson_r"]; bmae[b] = cm["mae"]; br2[b] = cm["r2"]

    return {
        "n_networks": int(len(y)),
        "n_families": int(nf),
        "network_level": net_m,
        "family_weighted": fam_m,
        "family_boot_ci95": {
            "pearson_r": [float(np.nanquantile(br, 0.025)), float(np.nanquantile(br, 0.975))],
            "mae": [float(np.nanquantile(bmae, 0.025)), float(np.nanquantile(bmae, 0.975))],
            "r2": [float(np.nanquantile(br2, 0.025)), float(np.nanquantile(br2, 0.975))],
        },
    }


def _fit_predict_ridge(X_tr: np.ndarray, y_tr: np.ndarray, X_te: np.ndarray, sample_weight: np.ndarray | None = None) -> np.ndarray:
    """Strictly inside-fold median imputation + standardization + RidgeCV."""
    Xtr = X_tr.copy().astype(float)
    Xte = X_te.copy().astype(float)
    for j in range(Xtr.shape[1]):
        col = Xtr[:, j]
        med = float(np.nanmedian(col)) if np.isfinite(col).any() else 0.0
        col[~np.isfinite(col)] = med
        Xtr[:, j] = col
        te_c = Xte[:, j]
        te_c[~np.isfinite(te_c)] = med
        Xte[:, j] = te_c
    sc = StandardScaler().fit(Xtr)
    Xtr_s = sc.transform(Xtr)
    Xte_s = sc.transform(Xte)
    alphas = np.logspace(-2, 4, 25)
    reg = RidgeCV(alphas=alphas)
    reg.fit(Xtr_s, y_tr, sample_weight=sample_weight)
    return reg.predict(Xte_s)


def _fit_predict_regions_m4(X_I_tr: np.ndarray, y_tr: np.ndarray, X_I_te: np.ndarray, sw_tr: np.ndarray, fold_seed: int) -> np.ndarray:
    """Strictly inside-fold consensus Leiden clustering + weighted kNN OOS region assignment."""
    sc = StandardScaler().fit(X_I_tr)
    Z_tr = sc.transform(X_I_tr)
    Z_te = sc.transform(X_I_te)
    n_tr = len(Z_tr)
    ks_use = [min(k, max(5, n_tr - 2)) for k in (12, 18, 25)]
    _, Z_link, _, _ = run_consensus_clustering(
        Z_tr, ks=ks_use, resolutions=[0.8, 1.0, 1.2], n_seeds=4, base_seed=fold_seed,
        graph_type="umap_fuzzy", algorithm="leiden",
    )
    k_reg = min(9, max(3, n_tr // 15))
    lbl_tr = fcluster(Z_link, t=k_reg, criterion="maxclust")
    lbl_te = assign_oos_regions_weighted_knn(Z_tr, lbl_tr, Z_te, k=min(15, max(3, n_tr - 1)))
    ohe = OneHotEncoder(sparse_output=False, handle_unknown="ignore")
    H_tr = ohe.fit_transform(lbl_tr.reshape(-1, 1))
    H_te = ohe.transform(lbl_te.reshape(-1, 1))
    reg = RidgeCV(alphas=np.logspace(-1, 3, 17))
    reg.fit(H_tr, y_tr, sample_weight=sw_tr)
    return reg.predict(H_te)


def main() -> None:
    parser = argparse.ArgumentParser(description="Atlas-381 Stage 6: Residual Mechanisms & Validity Regime.")
    parser.add_argument("--seed", type=int, default=SEED)
    args = parser.parse_args()

    t0 = time.time()
    data_dir = REPO_ROOT / "data"
    elig = pd.read_csv(data_dir / "atlas381_eligibility.csv")
    sp = pd.read_csv(data_dir / "atlas381_spreading.csv")

    prim = sp[(sp["is_primary"] == True) & (sp["status"] == "evaluated")].copy()
    # Merge structural & timing descriptors from frozen eligibility matrix
    merge_cols = [
        "dataset_id", "umap_x", "umap_y", "block_frac_tied_events", "block_max_arity",
        "block_mean_arity", "frac_events_recurring_ge2",
    ] + I_COLS + F_COLS
    merge_cols = [c for c in merge_cols if c in elig.columns]
    df = prim.merge(elig[merge_cols].drop_duplicates("dataset_id"), on="dataset_id", how="left").reset_index(drop=True)
    print(f"[Stage 6] Loaded {len(df)} evaluated networks ({df['canonical_family_id'].nunique()} canonical families)...", flush=True)

    # ------------------------------------------------------------------
    # 1. Exact 2-hop residual & all 8 candidate explanatory mechanisms
    # ------------------------------------------------------------------
    df["eps_2hop"] = df["delta_mc"] - df["delta_2hop"]
    df["abs_eps_2hop"] = df["eps_2hop"].abs()
    df["eps_cap4"] = df["delta_mc"] - df["delta_cap4"]
    df["abs_eps_cap4"] = df["eps_cap4"].abs()
    df["eps_dmp"] = df["delta_mc"] - df["delta_dmp"]
    df["abs_eps_dmp"] = df["eps_dmp"].abs()

    # Mechanism 1: Higher-order propagation (both local-operator observable AND realized beyond-2-hop)
    df["mech_ho_frontier_orig"] = df["U_orig"] / df["N2_exact_orig"].clip(lower=1.0)
    df["mech_ho_frontier_shuf"] = df["U_shuf"] / df["N2_exact_shuf"].clip(lower=1.0)
    df["mech_ho_frontier_max"] = np.maximum(df["mech_ho_frontier_orig"], df["mech_ho_frontier_shuf"])
    df["mech_ho_frontier_log"] = np.log10(df["mech_ho_frontier_max"] + 1e-4)
    df["mech_ho_frontier_asym"] = np.log1p(df["mech_ho_frontier_shuf"]) - np.log1p(df["mech_ho_frontier_orig"])
    df["mech_branching_R2_orig"] = df["g2_exact_orig"] / df["g1_orig"].clip(lower=1e-6)
    df["mech_branching_R2_shuf"] = df["g2_exact_shuf"] / df["g1_shuf"].clip(lower=1e-6)
    df["mech_branching_R2_max"] = np.maximum(df["mech_branching_R2_orig"], df["mech_branching_R2_shuf"])
    df["mech_branching_R2_log"] = np.log10(df["mech_branching_R2_max"] + 1e-4)
    df["mech_branching_R2_asym"] = np.log1p(df["mech_branching_R2_shuf"]) - np.log1p(df["mech_branching_R2_orig"])
    df["mech_g3_ratio_max"] = np.maximum(df["g3_tree_orig"] / df["N2_exact_orig"].clip(lower=1.0), df["g3_tree_shuf"] / df["N2_exact_shuf"].clip(lower=1.0))
    df["mech_g3_ratio_log"] = np.log10(df["mech_g3_ratio_max"] + 1e-4)
    df["mech_ho_realized_beyond2hop"] = np.log(df["N_mc_shuf"] / df["N2_exact_shuf"].clip(lower=1.0)) - np.log(df["N_mc_orig"] / df["N2_exact_orig"].clip(lower=1.0))
    df["mech_ho_realized_mag"] = np.maximum(
        np.log(df["N_mc_orig"].clip(lower=1.0) / df["N2_exact_orig"].clip(lower=1.0)).clip(lower=0.0),
        np.log(df["N_mc_shuf"].clip(lower=1.0) / df["N2_exact_shuf"].clip(lower=1.0)).clip(lower=0.0),
    )

    # Mechanism 2: Path redundancy (tree vs. exact two-hop discrepancy)
    df["mech_redundancy_orig"] = np.log(df["N2_tree_orig"].clip(lower=1.0) / df["N2_exact_orig"].clip(lower=1.0))
    df["mech_redundancy_shuf"] = np.log(df["N2_tree_shuf"].clip(lower=1.0) / df["N2_exact_shuf"].clip(lower=1.0))
    df["mech_path_redundancy_mean"] = 0.5 * (df["mech_redundancy_orig"] + df["mech_redundancy_shuf"])
    df["mech_path_redundancy_asym"] = df["mech_redundancy_shuf"] - df["mech_redundancy_orig"]

    # Mechanism 3: Finite-size saturation (predicted reach relative to network size N)
    df["mech_finite_sat_2hop"] = np.maximum(df["N2_exact_orig"], df["N2_exact_shuf"]) / df["block_nodes"].clip(lower=2.0)
    df["mech_finite_sat_uncap"] = np.maximum(df["N_uncap_orig"], df["N_uncap_shuf"]) / df["block_nodes"].clip(lower=2.0)
    df["mech_finite_sat_log"] = np.log10(df["mech_finite_sat_2hop"].clip(lower=1e-6))
    df["mech_finite_sat_asym"] = (df["N2_exact_shuf"] - df["N2_exact_orig"]) / df["block_nodes"].clip(lower=2.0)

    # Mechanisms 4–8 (direct structural/temporal descriptors)
    df["mech_renewal_defect"] = df["F6_renewal_defect"]
    df["mech_lag1_autocorr"] = df["F5_lag1_autocorr"]
    df["mech_tie_recurrence"] = df["I5_tie_recurrence"]
    df["mech_hub_dominance"] = df["I4_hub_dominance"]
    df["mech_partner_het"] = df["I7_partner_heterogeneity"]
    df["mech_nonstationarity"] = df["I1_macro_modulation"]
    df["mech_simultaneity"] = df["block_frac_tied_events"]
    df["log10_N"] = np.log10(df["block_nodes"].clip(lower=2.0))
    df["pred_cap4_minus_2hop"] = df["delta_cap4"] - df["delta_2hop"]

    # Evaluate univariate family-level Spearman associations for all 8 mechanisms against signed & absolute residuals
    mech_audit_list = [
        ("1_higher_order_frontier_log", "mech_ho_frontier_log"),
        ("1_higher_order_frontier_asym", "mech_ho_frontier_asym"),
        ("1_branching_R2_log", "mech_branching_R2_log"),
        ("1_branching_R2_asym", "mech_branching_R2_asym"),
        ("1_g3_ratio_log", "mech_g3_ratio_log"),
        ("1_realized_beyond2hop_mag", "mech_ho_realized_mag"),
        ("2_path_redundancy_mean", "mech_path_redundancy_mean"),
        ("2_path_redundancy_asym", "mech_path_redundancy_asym"),
        ("3_finite_size_sat_2hop", "mech_finite_sat_2hop"),
        ("3_finite_size_sat_log", "mech_finite_sat_log"),
        ("3_finite_size_sat_asym", "mech_finite_sat_asym"),
        ("4_renewal_defect_F6", "mech_renewal_defect"),
        ("4_lag1_autocorr_F5", "mech_lag1_autocorr"),
        ("5_tie_recurrence_I5", "mech_tie_recurrence"),
        ("6_hub_dominance_I4", "mech_hub_dominance"),
        ("6_partner_het_I7", "mech_partner_het"),
        ("7_nonstationarity_I1", "mech_nonstationarity"),
        ("8_simultaneity_F1", "mech_simultaneity"),
    ]
    # Equal-weight canonical-family aggregation for independent statistical testing
    fam_means = df.groupby("canonical_family_id", as_index=False)[
        ["eps_2hop", "abs_eps_2hop"] + [c for _, c in mech_audit_list]
    ].mean()

    mech_corrs = {}
    for label, col in mech_audit_list:
        s_abs = fam_means[["abs_eps_2hop", col]].dropna()
        s_sgn = fam_means[["eps_2hop", col]].dropna()
        r_abs, p_abs = stats.spearmanr(s_abs[col], s_abs["abs_eps_2hop"]) if len(s_abs) >= 6 else (float("nan"), float("nan"))
        r_sgn, p_sgn = stats.spearmanr(s_sgn[col], s_sgn["eps_2hop"]) if len(s_sgn) >= 6 else (float("nan"), float("nan"))
        # Also network-level Spearman
        sn_abs = df[["abs_eps_2hop", col]].dropna()
        rn_abs = float(stats.spearmanr(sn_abs[col], sn_abs["abs_eps_2hop"]).statistic) if len(sn_abs) >= 6 else float("nan")
        mech_corrs[label] = {
            "n_families": int(len(s_abs)),
            "fam_spearman_vs_abs_eps": float(r_abs),
            "fam_p_vs_abs_eps": float(p_abs),
            "net_spearman_vs_abs_eps": rn_abs,
            "fam_spearman_vs_signed_eps": float(r_sgn),
            "fam_p_vs_signed_eps": float(p_sgn),
        }

    # ------------------------------------------------------------------
    # 2. Section 6.1: Strictly Leakage-Free Family-Grouped CV & LODO (M1..M7 + Cap4)
    # ------------------------------------------------------------------
    y_all = df["delta_mc"].to_numpy(float)
    fams_all = df["canonical_family_id"].astype(str).to_numpy()
    doms_all = df["canonical_domain"].astype(str).to_numpy()

    # Family weights inside training folds (equal weight per canonical family)
    X_M1 = df[["log10_N"]].to_numpy(float)
    X_M2 = df[F_COLS].to_numpy(float)
    X_M3 = df[I_COLS].to_numpy(float)
    # M6 observable mechanistic residual features (strictly local 2-hop operator + structural observables — ZERO DMP/MC!)
    M6_FEATS = [
        "delta_2hop", "pred_cap4_minus_2hop",
        "mech_ho_frontier_log", "mech_ho_frontier_asym",
        "mech_branching_R2_log", "mech_branching_R2_asym",
        "mech_g3_ratio_log",
        "mech_path_redundancy_mean", "mech_path_redundancy_asym",
        "mech_finite_sat_log", "mech_finite_sat_asym",
        "log10_N", "I1_macro_modulation", "I4_hub_dominance", "I5_tie_recurrence",
        "I7_partner_heterogeneity", "F1_simultaneity", "F5_lag1_autocorr", "F6_renewal_defect",
    ]
    X_M6 = df[M6_FEATS].to_numpy(float)
    p_M5 = df["delta_2hop"].to_numpy(float)
    p_Cap4 = df["delta_cap4"].to_numpy(float)
    p_Mid = 0.5 * (p_M5 + np.log(df["N_ub_tight_shuf"].to_numpy(float) / df["N_ub_tight_orig"].to_numpy(float)))
    p_M7 = df["delta_dmp"].to_numpy(float)
    df["delta_sandwich_mid"] = p_Mid

    # 10x5-fold canonical-family-grouped CV (shuffle canonical family IDs into 5 folds across 10 repeats)
    u_fams = np.unique(fams_all)
    n_rep_cv = 10
    n_folds = 5
    oof_store_cv: dict[str, np.ndarray] = {m: np.zeros((n_rep_cv, len(df)), dtype=float) for m in ("M1_size", "M2_burstiness", "M3_structural_9", "M4_consensus_regions", "M6_2hop_plus_mech_resid")}

    print(f"[Stage 6.1] Running strictly leakage-free 10x5-fold family-grouped CV ({len(u_fams)} families)...", flush=True)
    for rep in range(n_rep_cv):
        rng_r = np.random.default_rng(args.seed + 100 * rep)
        perm_f = rng_r.permutation(u_fams)
        fold_of_fam = {fid: idx % n_folds for idx, fid in enumerate(perm_f)}
        fold_ids = np.array([fold_of_fam[f] for f in fams_all], dtype=int)
        for fk in range(n_folds):
            te = fold_ids == fk
            tr = ~te
            # Equal family weight inside training fold
            tr_fams = pd.Series(fams_all[tr])
            sw_tr = 1.0 / tr_fams.map(tr_fams.value_counts()).to_numpy(float)
            sw_tr = sw_tr * (len(sw_tr) / np.sum(sw_tr))

            oof_store_cv["M1_size"][rep, te] = _fit_predict_ridge(X_M1[tr], y_all[tr], X_M1[te], sw_tr)
            oof_store_cv["M2_burstiness"][rep, te] = _fit_predict_ridge(X_M2[tr], y_all[tr], X_M2[te], sw_tr)
            oof_store_cv["M3_structural_9"][rep, te] = _fit_predict_ridge(X_M3[tr], y_all[tr], X_M3[te], sw_tr)
            # Refit consensus Leiden regions strictly inside training fold on first 3 repeats (fast + exact), or all 10!
            # On N~275, 4-seed Leiden consensus takes ~0.25s -> 50 folds ~ 12s! Run ALL 10 repeats!
            oof_store_cv["M4_consensus_regions"][rep, te] = _fit_predict_regions_m4(X_M3[tr], y_all[tr], X_M3[te], sw_tr, args.seed + 1000 * rep + fk)
            # M6: predict residual y - delta_2hop strictly inside training fold, then add back to parameter-free delta_2hop!
            resid_tr = y_all[tr] - p_M5[tr]
            resid_hat_te = _fit_predict_ridge(X_M6[tr], resid_tr, X_M6[te], sw_tr)
            oof_store_cv["M6_2hop_plus_mech_resid"][rep, te] = p_M5[te] + resid_hat_te

    # Leave-One-Domain-Out (LODO) validation
    print(f"[Stage 6.1] Running Leave-One-Domain-Out (LODO) across {len(np.unique(doms_all))} domains...", flush=True)
    oof_lodo: dict[str, np.ndarray] = {m: np.full(len(df), np.nan, dtype=float) for m in ("M1_size", "M2_burstiness", "M3_structural_9", "M4_consensus_regions", "M6_2hop_plus_mech_resid")}
    for d_idx, dom in enumerate(sorted(np.unique(doms_all))):
        te = doms_all == dom
        tr = ~te
        tr_fams = pd.Series(fams_all[tr])
        sw_tr = 1.0 / tr_fams.map(tr_fams.value_counts()).to_numpy(float)
        sw_tr = sw_tr * (len(sw_tr) / np.sum(sw_tr))

        oof_lodo["M1_size"][te] = _fit_predict_ridge(X_M1[tr], y_all[tr], X_M1[te], sw_tr)
        oof_lodo["M2_burstiness"][te] = _fit_predict_ridge(X_M2[tr], y_all[tr], X_M2[te], sw_tr)
        oof_lodo["M3_structural_9"][te] = _fit_predict_ridge(X_M3[tr], y_all[tr], X_M3[te], sw_tr)
        oof_lodo["M4_consensus_regions"][te] = _fit_predict_regions_m4(X_M3[tr], y_all[tr], X_M3[te], sw_tr, args.seed + 9000 + d_idx)
        resid_tr = y_all[tr] - p_M5[tr]
        oof_lodo["M6_2hop_plus_mech_resid"][te] = p_M5[te] + _fit_predict_ridge(X_M6[tr], resid_tr, X_M6[te], sw_tr)

    # Save out-of-fold M6 prediction on df for downstream plotting & error reduction audit
    df["pred_M6_oof_cv"] = np.mean(oof_store_cv["M6_2hop_plus_mech_resid"], axis=0)
    df["pred_M6_oof_lodo"] = oof_lodo["M6_2hop_plus_mech_resid"]
    df["abs_eps_M6_cv"] = (df["delta_mc"] - df["pred_M6_oof_cv"]).abs()

    # Assemble tidy CV & LODO benchmark table
    bench_rows: list[dict[str, Any]] = []
    model_preds_cv = {
        "M1_size": (np.mean(oof_store_cv["M1_size"], axis=0), False),
        "M2_burstiness": (np.mean(oof_store_cv["M2_burstiness"], axis=0), False),
        "M3_structural_9": (np.mean(oof_store_cv["M3_structural_9"], axis=0), False),
        "M4_consensus_regions": (np.mean(oof_store_cv["M4_consensus_regions"], axis=0), False),
        "M5_exact_2hop_paramfree": (p_M5, True),
        "M5b_cap4_frozen_paramfree": (p_Cap4, True),
        "M5c_sandwich_midpoint_paramfree": (p_Mid, True),
        "M6_2hop_plus_mech_resid": (np.mean(oof_store_cv["M6_2hop_plus_mech_resid"], axis=0), False),
        "M7_dmp_paramfree": (p_M7, True),
    }
    model_preds_lodo = {
        "M1_size": (oof_lodo["M1_size"], False),
        "M2_burstiness": (oof_lodo["M2_burstiness"], False),
        "M3_structural_9": (oof_lodo["M3_structural_9"], False),
        "M4_consensus_regions": (oof_lodo["M4_consensus_regions"], False),
        "M5_exact_2hop_paramfree": (p_M5, True),
        "M5b_cap4_frozen_paramfree": (p_Cap4, True),
        "M5c_sandwich_midpoint_paramfree": (p_Mid, True),
        "M6_2hop_plus_mech_resid": (oof_lodo["M6_2hop_plus_mech_resid"], False),
        "M7_dmp_paramfree": (p_M7, True),
    }

    for eval_scheme, pred_map in [("family_grouped_10x5_cv", model_preds_cv), ("leave_one_domain_out", model_preds_lodo)]:
        for mname, (yhat, is_pf) in pred_map.items():
            ev = _family_weighted_eval(y_all, yhat, fams_all, seed=args.seed + 77)
            bench_rows.append({
                "eval_scheme": eval_scheme,
                "model": mname,
                "parameter_free": is_pf,
                "n_networks": ev["n_networks"],
                "n_families": ev["n_families"],
                "net_r": ev["network_level"]["pearson_r"],
                "net_rho": ev["network_level"]["spearman_rho"],
                "net_mae": ev["network_level"]["mae"],
                "net_rmse": ev["network_level"]["rmse"],
                "net_r2": ev["network_level"]["r2"],
                "net_sign_acc": ev["network_level"]["sign_acc"],
                "net_bal_acc": ev["network_level"]["balanced_acc"],
                "famw_r": ev["family_weighted"]["pearson_r"],
                "famw_r_ci_lo": ev["family_boot_ci95"]["pearson_r"][0],
                "famw_r_ci_hi": ev["family_boot_ci95"]["pearson_r"][1],
                "famw_rho": ev["family_weighted"]["spearman_rho"],
                "famw_mae": ev["family_weighted"]["mae"],
                "famw_mae_ci_lo": ev["family_boot_ci95"]["mae"][0],
                "famw_mae_ci_hi": ev["family_boot_ci95"]["mae"][1],
                "famw_rmse": ev["family_weighted"]["rmse"],
                "famw_r2": ev["family_weighted"]["r2"],
                "famw_sign_acc": ev["family_weighted"]["sign_acc"],
                "famw_bal_acc": ev["family_weighted"]["balanced_acc"],
            })
    bench_df = pd.DataFrame(bench_rows)
    bench_df.to_csv(data_dir / "atlas381_residual_cv_benchmark.csv", index=False)

    # ------------------------------------------------------------------
    # 3. Section 6.2: Empirically Learned Low-Dimensional Regime of Validity!
    # ------------------------------------------------------------------
    # Define empirical two-hop sufficiency (primary threshold |eps_2hop| <= 0.15, plus sensitivity 0.10, 0.20, 0.25)
    regime_results: dict[str, Any] = {}
    REGIME_COORDS = ["mech_ho_frontier_log", "mech_branching_R2_log", "mech_finite_sat_log", "mech_path_redundancy_mean"]
    X_reg = df[REGIME_COORDS].to_numpy(float)

    gkf = GroupKFold(n_splits=5)
    for thresh in (0.10, 0.15, 0.20, 0.25):
        y_suff = (df["abs_eps_2hop"].to_numpy(float) <= thresh).astype(int)
        # Evaluate 1D frontier rule, depth-2 interpretable decision tree, and 4D logistic regression via family-grouped CV
        oof_1d = np.zeros(len(df), float)
        oof_tree = np.zeros(len(df), float)
        oof_log = np.zeros(len(df), float)
        thresh_1d_folds = []
        for tr, te in gkf.split(X_reg, y_suff, groups=fams_all):
            tr_f = pd.Series(fams_all[tr])
            sw = 1.0 / tr_f.map(tr_f.value_counts()).to_numpy(float)
            sw = sw * (len(sw) / sw.sum())
            # 1D logistic on higher-order frontier log10(U/N2) alone
            sc1 = StandardScaler().fit(X_reg[tr, :1])
            lr1 = LogisticRegression(C=1.0).fit(sc1.transform(X_reg[tr, :1]), y_suff[tr], sample_weight=sw)
            oof_1d[te] = lr1.predict_proba(sc1.transform(X_reg[te, :1]))[:, 1]
            # Learned 1D cutoff where P(sufficient) = 0.5
            cut_std = -float(lr1.intercept_[0] / lr1.coef_[0, 0]) if abs(lr1.coef_[0, 0]) > 1e-9 else 0.0
            thresh_1d_folds.append(float(sc1.inverse_transform([[cut_std]])[0, 0]))

            # Depth-2 interpretable decision tree in (frontier, branching, saturation, redundancy)
            dt = DecisionTreeClassifier(max_depth=2, min_samples_leaf=15, class_weight="balanced", random_state=args.seed)
            dt.fit(X_reg[tr], y_suff[tr], sample_weight=sw)
            oof_tree[te] = dt.predict_proba(X_reg[te])[:, 1]

            # 4D logistic boundary
            sc4 = StandardScaler().fit(X_reg[tr])
            lr4 = LogisticRegression(C=0.5, class_weight="balanced").fit(sc4.transform(X_reg[tr]), y_suff[tr], sample_weight=sw)
            oof_log[te] = lr4.predict_proba(sc4.transform(X_reg[te]))[:, 1]

        regime_results[f"thresh_{thresh:.2f}"] = {
            "n_sufficient": int(y_suff.sum()),
            "frac_sufficient_net": float(y_suff.mean()),
            "oof_1d_frontier_auroc": float(roc_auc_score(y_suff, oof_1d)) if len(np.unique(y_suff)) == 2 else float("nan"),
            "oof_1d_frontier_bacc": float(balanced_accuracy_score(y_suff, oof_1d >= 0.5)) if len(np.unique(y_suff)) == 2 else float("nan"),
            "learned_1d_frontier_log10_U_over_N2_cutoff": float(np.median(thresh_1d_folds)),
            "learned_1d_frontier_U_over_N2_cutoff": float(10.0 ** np.median(thresh_1d_folds)),
            "oof_tree_d2_auroc": float(roc_auc_score(y_suff, oof_tree)) if len(np.unique(y_suff)) == 2 else float("nan"),
            "oof_tree_d2_bacc": float(balanced_accuracy_score(y_suff, oof_tree >= 0.5)) if len(np.unique(y_suff)) == 2 else float("nan"),
            "oof_4d_logistic_auroc": float(roc_auc_score(y_suff, oof_log)) if len(np.unique(y_suff)) == 2 else float("nan"),
            "oof_4d_logistic_bacc": float(balanced_accuracy_score(y_suff, oof_log >= 0.5)) if len(np.unique(y_suff)) == 2 else float("nan"),
        }

    # Fit final interpretable depth-2 tree & logistic on full sample at primary thresh=0.15 to extract learned boundaries
    y_suff_15 = (df["abs_eps_2hop"].to_numpy(float) <= 0.15).astype(int)
    fam_w_all = 1.0 / df.groupby("canonical_family_id")["dataset_id"].transform("count").to_numpy(float)
    fam_w_all = fam_w_all * (len(fam_w_all) / fam_w_all.sum())
    sc_full = StandardScaler().fit(X_reg)
    lr_full = LogisticRegression(C=0.5, class_weight="balanced").fit(sc_full.transform(X_reg), y_suff_15, sample_weight=fam_w_all)
    dt_full = DecisionTreeClassifier(max_depth=2, min_samples_leaf=15, class_weight="balanced", random_state=args.seed).fit(X_reg, y_suff_15, sample_weight=fam_w_all)

    # Extract learned tree rules cleanly & assign empirical validity regimes
    cut_u = regime_results["thresh_0.15"]["learned_1d_frontier_U_over_N2_cutoff"]
    # Also compute median saturation among high-frontier networks to split finite-size vs deep-branching regimes empirically
    high_f = df[df["mech_ho_frontier_max"] > cut_u]
    sat_split = float(high_f["mech_finite_sat_2hop"].median()) if len(high_f) else 0.05

    def _assign_learned_regime(r: pd.Series) -> str:
        if float(r["mech_ho_frontier_max"]) <= cut_u:
            return "Regime_I_local_2hop_sufficient"
        if float(r["mech_finite_sat_2hop"]) >= sat_split:
            return "Regime_II_high_frontier_finite_size"
        return "Regime_III_high_frontier_deep_branching"

    df["learned_validity_regime"] = df.apply(_assign_learned_regime, axis=1)
    df["twohop_sufficient_0p15"] = y_suff_15
    df["p_sufficient_4d_logistic"] = lr_full.predict_proba(sc_full.transform(X_reg))[:, 1]

    regime_breakdown = {}
    for reg_name, g in df.groupby("learned_validity_regime", sort=True):
        regime_breakdown[str(reg_name)] = {
            "n_networks": int(len(g)),
            "n_families": int(g["canonical_family_id"].nunique()),
            "frac_sufficient_0p15": float(g["twohop_sufficient_0p15"].mean()),
            "median_abs_eps_2hop": float(g["abs_eps_2hop"].median()),
            "median_abs_eps_cap4": float(g["abs_eps_cap4"].median()),
            "median_abs_eps_dmp": float(g["abs_eps_dmp"].median()),
            "median_abs_eps_M6_cv": float(g["abs_eps_M6_cv"].median()),
            "r_2hop": float(stats.pearsonr(g["delta_2hop"], g["delta_mc"]).statistic) if len(g) >= 5 else float("nan"),
            "r_cap4": float(stats.pearsonr(g["delta_cap4"], g["delta_mc"]).statistic) if len(g) >= 5 else float("nan"),
            "r_dmp": float(stats.pearsonr(g["delta_dmp"], g["delta_mc"]).statistic) if len(g) >= 5 else float("nan"),
            "cert_coverage": float((g["certified_sign"] != 0).mean()),
        }

    # Per-Atlas-region residual breakdown (across all 9 structural UMAP regions!)
    by_atlas_region = {}
    for reg_id, g in df.groupby("region_k9", sort=True):
        by_atlas_region[f"R{int(reg_id)}"] = {
            "n_networks": int(len(g)),
            "n_families": int(g["canonical_family_id"].nunique()),
            "median_delta_mc": float(g["delta_mc"].median()),
            "median_abs_eps_2hop": float(g["abs_eps_2hop"].median()),
            "median_eps_2hop": float(g["eps_2hop"].median()),
            "median_abs_eps_dmp": float(g["abs_eps_dmp"].median()),
            "median_ho_frontier": float(g["mech_ho_frontier_max"].median()),
            "frac_sufficient_0p15": float(g["twohop_sufficient_0p15"].mean()),
        }

    df.to_csv(data_dir / "atlas381_residual_mechanisms.csv", index=False)

    summary = {
        "elapsed_sec": round(time.time() - t0, 2),
        "n_evaluated_networks": int(len(df)),
        "n_evaluated_families": int(df["canonical_family_id"].nunique()),
        "residual_distribution": {
            "eps_2hop_median": float(df["eps_2hop"].median()),
            "eps_2hop_iqr": [float(df["eps_2hop"].quantile(0.25)), float(df["eps_2hop"].quantile(0.75))],
            "abs_eps_2hop_median": float(df["abs_eps_2hop"].median()),
            "abs_eps_2hop_p90": float(df["abs_eps_2hop"].quantile(0.90)),
            "abs_eps_cap4_median": float(df["abs_eps_cap4"].median()),
            "abs_eps_dmp_median": float(df["abs_eps_dmp"].median()),
            "abs_eps_M6_cv_median": float(df["abs_eps_M6_cv"].median()),
        },
        "mechanistic_correlations": mech_corrs,
        "learned_validity_boundary": {
            "thresholds": regime_results,
            "logistic_4d_std_coefs_at_0p15": {
                col: float(c) for col, c in zip(REGIME_COORDS, lr_full.coef_[0])
            },
            "tree_d2_feature_importances_at_0p15": {
                col: float(imp) for col, imp in zip(REGIME_COORDS, dt_full.feature_importances_)
            },
            "learned_cutoffs_primary": {
                "U_over_N2_cutoff": float(cut_u),
                "finite_sat_split_within_high_frontier": float(sat_split),
            },
            "learned_regime_breakdown": regime_breakdown,
        },
        "by_atlas_region_k9": by_atlas_region,
    }
    with open(data_dir / "atlas381_residual_summary.json", "w") as f:
        json.dump(summary, f, indent=2)

    print(f"\n[Stage 6] ALL DONE in {time.time()-t0:.1f}s!", flush=True)
    print("  === Out-of-Sample Family-Grouped 10x5-Fold CV & LODO Benchmark ===")
    for _, r in bench_df.iterrows():
        print(f"  [{r['eval_scheme']:22s}] {r['model']:26s} | famw r={r['famw_r']:+.3f} [{r['famw_r_ci_lo']:+.3f},{r['famw_r_ci_hi']:+.3f}] MAE={r['famw_mae']:.3f} R2={r['famw_r2']:+.3f} BalAcc={r['famw_bal_acc']*100:.1f}%")
    print("  === Top Mechanisms Explaining |eps_2hop| (Canonical-Family Spearman) ===")
    for k, v in sorted(mech_corrs.items(), key=lambda kv: -abs(kv[1]["fam_spearman_vs_abs_eps"] or 0.0))[:8]:
        print(f"    {k:32s}: rho(|eps|)={v['fam_spearman_vs_abs_eps']:+.3f} (P={v['fam_p_vs_abs_eps']:.2e}) | rho(signed)={v['fam_spearman_vs_signed_eps']:+.3f}")
    print("  === Learned Regime of Validity (|eps_2hop| <= 0.15) ===")
    print(json.dumps(regime_results["thresh_0.15"], indent=2))
    print(json.dumps(regime_breakdown, indent=2))


if __name__ == "__main__":
    main()
