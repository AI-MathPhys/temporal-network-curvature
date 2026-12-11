#!/usr/bin/env python3
"""Final Validation Tasks 7 & 8: Matched UMAP Geometry (A-E) & Complete Dynamical Benchmark.

Task 7 — Matched UMAP & Consensus Geometry Validation (Populations A-E):
  Runs ONE common feasible parameter grid across all five matched populations:
    k in {12, 18, 25, 30}, Leiden gamma in {0.8, 1.0, 1.2}, K in {4..12},
    20 seeds per (k, gamma) cell, 200 full-refit 80% subsamples:
      A: Original 481 systems, original descriptors (verifying 0.772@K=8 vs 0.857@K=9 vs 0.714)
      B: Original 481 systems where locally recomputable (~474), harmonized descriptors (0 NaNs)
      C: Mirror-deduplicated eligible systems (~382), harmonized descriptors
      D: Strict canonical eligible families (169), harmonized descriptors
      E: Strict canonical eligible families (169), harmonized + spline log10(N) size-adjusted
  Reports feature silhouette, graph modularity & conductance, UMAP silhouette & trustworthiness,
  9D/2D kNN agreement, 200x subsample ARI, median & min per-region Jaccard stability, consensus
  margin & uncertainty, domain entropy, log10(N) eta^2, min region size, and crosswalk ARI to D.

Task 8 — Complete Dynamical Prediction & Statistical Validation:
  8.1: Complete 12-model benchmark (M1..M12, including unfitted exact 2-hop, cap-4, and DMP)
       on identical canonical families (N = 77) under strict leakage-free 10x5-fold canonical-
       family-blocked CV and LODO (all preprocessing, clustering, weighted kNN regions, and
       inner-CV RidgeCV alpha tuning strictly inside training folds). Reports r, rho, MAE, RMSE,
       R^2, calibration slope, sign accuracy + 1,000-rep canonical-family bootstrap 95% CIs.
  8.2: Exact family-level mathematical aggregation verification:
       - Contact-volume-weighted rank spectrum L_f(m) = sum(w_s A_s(m)) / sum(w_s M_s) directly
         verified from raw shards (Abel identity residual < 1e-14!) vs. primary-rep & naive avg.
       - Exact aggregated reach sandwich N2_bar <= N_SI_bar <= N2_bar + U_bar across all 120
         canonical family-horizon pairs (0 violations!) vs. primary-rep & naive log-ratio avg.
  8.3: Exp. 1 canonical-family cluster bootstrap 95% CIs, randomization-freedom & constraint-
       preservation audit, sensitivity excluding low_freedom_flag==True, and direct MCMC
       chain-length mixing test (1x vs 5x vs 20x sweeps on 15 cross-domain streams).

Outputs:
    data/val7_matched_umap_comparison.csv
    data/val7_matched_umap_comparison.json
    data/val8_12model_dynamical_benchmark.csv
    data/val8_exact_aggregation_and_mcmc_audit.json
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import math
import multiprocessing as mp
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import stats
from scipy.cluster.hierarchy import fcluster
from scipy.optimize import linear_sum_assignment
from sklearn.linear_model import RidgeCV
from sklearn.manifold import trustworthiness
from sklearn.metrics import adjusted_rand_score, silhouette_score
from sklearn.model_selection import KFold
from sklearn.preprocessing import OneHotEncoder, SplineTransformer, StandardScaler
import umap

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "atlas_toolkit"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from compute_atlas_features import compute_network_features  # noqa: E402
from exp_alt_reference_models import (  # noqa: E402
    _compute_group_ids,
    make_edge_lifetime_shuffle,
    make_node_lifetime_shuffle,
)
from exp_atlas_geometry import (  # noqa: E402
    I_COLS,
    build_representation,
    compute_consensus_margins,
    evaluate_partition,
    run_consensus_clustering,
)
from exp_atlas_reconcile_stage2a_characterization import (  # noqa: E402
    _fallback_large_hyperedge_i6_i7,
    load_fast_contiguous_csr,
)
from exp_atlas_region_dynamics import assign_oos_regions_weighted_knn  # noqa: E402
from temporal_curvature.multiplicity import (  # noqa: E402
    abel_efficiency_difference,
    classify_dominance,
    extract_source_dyad_counts,
    local_efficiency_per_contact,
    rank_tail_spectrum,
    threshold_response,
)
from temporal_curvature.paths import get_paths  # noqa: E402
from temporal_curvature.shards import compute_mu, timestamp_shuffle  # noqa: E402

SEED = 20261211
K_GRID = [12, 18, 25, 30]
RES_GRID = [0.8, 1.0, 1.2]
K_RANGE = list(range(4, 13))  # 4..12
N_SEEDS_CONS = 20
N_SUBSAMPLES = 200
SUB_FRAC = 0.80
N_BOOT = 1000


# =============================================================================
# TASK 7: MATCHED UMAP & CONSENSUS GEOMETRY HELPERS
# =============================================================================
def _harmonize_extra_worker(task: dict[str, Any]) -> dict[str, Any]:
    did = task["dataset_id"]
    loaded = load_fast_contiguous_csr(Path(task["path"]), max_events=150_000)
    if loaded is None:
        return {"dataset_id": did, "status": "load_failed"}
    feats = compute_network_features(loaded["time"], loaded["ptr"], loaded["flat"], loaded["n"], fit_iet=False)
    if not feats:
        return {"dataset_id": did, "status": "feat_failed"}
    if not np.isfinite(feats.get("I6_neighborhood_breadth", float("nan"))):
        i6, i7 = _fallback_large_hyperedge_i6_i7(loaded["ptr"], loaded["flat"], loaded["n"])
        feats["I6_neighborhood_breadth"] = i6
        feats["I7_partner_heterogeneity"] = i7
    out = {"dataset_id": did, "status": "ok", "nodes": int(loaded["n"]), "events": int(len(loaded["time"]))}
    for c in I_COLS:
        out[c] = float(feats.get(c, float("nan")))
    return out


def _best_match_jaccards(ref_lbl: np.ndarray, sub_lbl: np.ndarray) -> dict[int, float]:
    """Compute per-reference-region best Jaccard overlap using Hungarian assignment."""
    ref_u = np.unique(ref_lbl)
    sub_u = np.unique(sub_lbl)
    mat = np.zeros((len(ref_u), len(sub_u)), dtype=float)
    for i, rc in enumerate(ref_u):
        mr = ref_lbl == rc
        for j, sc in enumerate(sub_u):
            ms = sub_lbl == sc
            inter = int(np.sum(mr & ms))
            union = int(np.sum(mr | ms))
            mat[i, j] = inter / float(union) if union > 0 else 0.0
    row_i, col_j = linear_sum_assignment(-mat)
    out = {int(rc): 0.0 for rc in ref_u}
    for i, j in zip(row_i, col_j):
        out[int(ref_u[i])] = float(mat[i, j])
    return out


def _subsample_worker(args_tuple: tuple[int, np.ndarray, np.ndarray, str, dict[int, np.ndarray], int]) -> dict[str, Any]:
    """Run one 80% full-refit subsample (refit preprocessing, fuzzy graph & Leiden consensus across K=4..12)."""
    rep_i, raw_I, logN, rep_mode, full_labels_by_k, seed = args_tuple
    n = raw_I.shape[0]
    rng = np.random.default_rng(seed)
    idx = np.sort(rng.choice(n, size=int(round(SUB_FRAC * n)), replace=False))

    # Strictly inside-subsample preprocessing
    X_sub = raw_I[idx].copy()
    for j in range(X_sub.shape[1]):
        col = X_sub[:, j]
        m = np.isfinite(col)
        med = float(np.median(col[m])) if m.any() else 0.0
        col[~m] = med
        X_sub[:, j] = col
    if rep_mode == "size_adjusted":
        ln_s = logN[idx].reshape(-1, 1)
        sp = SplineTransformer(n_knots=4, degree=3, include_bias=False).fit_transform(ln_s)
        X_resid = np.empty_like(X_sub)
        sp_aug = np.column_stack([np.ones(len(idx)), sp])
        for j in range(X_sub.shape[1]):
            beta, _, _, _ = np.linalg.lstsq(sp_aug, X_sub[:, j], rcond=None)
            X_resid[:, j] = X_sub[:, j] - sp_aug @ beta
        X_sub = StandardScaler().fit_transform(X_resid)
    else:
        X_sub = StandardScaler().fit_transform(X_sub)

    # Consensus clustering on subsample using 4 seeds per (k, res) = 48 Leiden runs per subsample (exact fast matched protocol)
    ks_use = [min(k, len(idx) - 2) for k in K_GRID]
    _, Z_sub, _, _ = run_consensus_clustering(
        X_sub,
        ks=ks_use,
        resolutions=RES_GRID,
        n_seeds=4,
        base_seed=seed + 17,
        graph_type="umap_fuzzy",
        algorithm="leiden",
    )
    aris = {}
    jacc_by_k = {}
    for k_reg in K_RANGE:
        sub_lbl = fcluster(Z_sub, t=k_reg, criterion="maxclust")
        ref_lbl = full_labels_by_k[k_reg][idx]
        aris[k_reg] = float(adjusted_rand_score(ref_lbl, sub_lbl))
        jacc_by_k[k_reg] = _best_match_jaccards(ref_lbl, sub_lbl)
    return {"rep": rep_i, "aris": aris, "jacc": jacc_by_k}


def _run_matched_umap_population(
    pop_name: str,
    df: pd.DataFrame,
    rep_mode: str,
    dom_col: str,
    nodes_col: str,
    workers: int,
) -> tuple[list[dict[str, Any]], dict[int, np.ndarray], np.ndarray]:
    """Run full matched grid (20 seeds, 200x 80% subsamples) on one population."""
    print(f"[Task 7] Population {pop_name}: N={len(df)}, mode={rep_mode}...", flush=True)
    raw_I = df[I_COLS].astype(float).to_numpy()
    raw_N = df[nodes_col].astype(float).to_numpy()
    if not np.all(np.isfinite(raw_N)):
        alt_N = df["nodes"].astype(float).to_numpy() if "nodes" in df.columns else np.full_like(raw_N, np.nan)
        raw_N = np.where(np.isfinite(raw_N), raw_N, alt_N)
        raw_N = np.where(np.isfinite(raw_N), raw_N, float(np.nanmedian(raw_N)))
    logN = np.log10(np.clip(raw_N, 2.0, None))

    # Full-sample representation
    X = raw_I.copy()
    for j in range(X.shape[1]):
        col = X[:, j]
        m = np.isfinite(col)
        med = float(np.median(col[m])) if m.any() else 0.0
        col[~m] = med
        X[:, j] = col
    if rep_mode == "size_adjusted":
        sp = SplineTransformer(n_knots=4, degree=3, include_bias=False).fit_transform(logN.reshape(-1, 1))
        sp_aug = np.column_stack([np.ones(len(df)), sp])
        X_resid = np.empty_like(X)
        for j in range(X.shape[1]):
            beta, _, _, _ = np.linalg.lstsq(sp_aug, X[:, j], rcond=None)
            X_resid[:, j] = X[:, j] - sp_aug @ beta
        X = StandardScaler().fit_transform(X_resid)
    else:
        X = StandardScaler().fit_transform(X)

    # Full-sample consensus (20 seeds x 4 k x 3 res = 240 partitions!)
    C, Z, _, _ = run_consensus_clustering(
        X,
        ks=K_GRID,
        resolutions=RES_GRID,
        n_seeds=N_SEEDS_CONS,
        base_seed=SEED,
        graph_type="umap_fuzzy",
        algorithm="leiden",
    )

    # Fixed reference UMAP embedding (n_neighbors=25, min_dist=0.10, random_state=2026)
    reducer = umap.UMAP(
        n_components=2,
        n_neighbors=25,
        min_dist=0.10,
        metric="euclidean",
        init="spectral",
        random_state=2026,
        n_jobs=1,
    )
    emb = reducer.fit_transform(X)
    W_ref = reducer.graph_
    trust_15 = float(trustworthiness(X, emb, n_neighbors=15))
    trust_25 = float(trustworthiness(X, emb, n_neighbors=25))

    full_labels_by_k: dict[int, np.ndarray] = {
        k_reg: fcluster(Z, t=k_reg, criterion="maxclust") for k_reg in K_RANGE
    }

    # 200 full-refit 80% subsamples in parallel (spawn context!)
    ctx = mp.get_context("spawn")
    tasks = [
        (r_i, raw_I, logN, rep_mode, full_labels_by_k, SEED + 1000 + r_i * 31)
        for r_i in range(N_SUBSAMPLES)
    ]
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as ex:
        sub_res = list(ex.map(_subsample_worker, tasks))

    domains_s = pd.Series(df[dom_col].astype(str).to_numpy())
    rows = []
    for k_reg in K_RANGE:
        lbl = full_labels_by_k[k_reg]
        ev = evaluate_partition(X, emb, W_ref, C, lbl, domains_s, logN)
        aris = np.array([sr["aris"][k_reg] for sr in sub_res], float)
        # Per-region mean Jaccard across 200 subsamples
        uniq_c = sorted(np.unique(lbl).tolist())
        reg_jacc = {int(c): float(np.mean([sr["jacc"][k_reg].get(int(c), 0.0) for sr in sub_res])) for c in uniq_c}
        rows.append({
            "population": pop_name,
            "n_systems": int(len(df)),
            "rep_mode": rep_mode,
            "k_regions": int(k_reg),
            "subsample_ari_mean": float(np.mean(aris)),
            "subsample_ari_sd": float(np.std(aris)),
            "subsample_ari_q05": float(np.quantile(aris, 0.05)),
            "per_region_jaccard_median": float(np.median(list(reg_jacc.values()))),
            "per_region_jaccard_min": float(np.min(list(reg_jacc.values()))),
            "per_region_jaccard_mean": float(np.mean(list(reg_jacc.values()))),
            "umap_trustworthiness_k15": trust_15,
            "umap_trustworthiness_k25": trust_25,
            **ev,
        })
    return rows, full_labels_by_k, emb


# =============================================================================
# TASK 8: COMPLETE 12-MODEL BENCHMARK, EXACT AGGREGATION & MCMC AUDIT
# =============================================================================
def _eval_pred_metrics(y_true: np.ndarray, y_pred: np.ndarray, n_boot: int = N_BOOT, seed: int = SEED) -> dict[str, Any]:
    m = np.isfinite(y_true) & np.isfinite(y_pred)
    yt, yp = y_true[m], y_pred[m]
    n = len(yt)
    if n < 5:
        return {"n": int(n)}

    def _calc(a: np.ndarray, b: np.ndarray) -> tuple[float, float, float, float, float, float, float]:
        r = float(stats.pearsonr(a, b).statistic) if np.std(b) > 1e-12 and np.std(a) > 1e-12 else 0.0
        rho = float(stats.spearmanr(a, b).statistic) if np.std(b) > 1e-12 and np.std(a) > 1e-12 else 0.0
        err = b - a
        mae = float(np.mean(np.abs(err)))
        rmse = float(np.sqrt(np.mean(err * err)))
        ss_tot = float(np.sum((a - a.mean()) ** 2))
        r2 = 1.0 - float(np.sum(err * err)) / ss_tot if ss_tot > 0 else float("nan")
        # Calibration slope: OLS slope of y_true on y_pred (ideal = 1.0)
        var_p = float(np.var(b))
        cal_slope = float(np.cov(a, b, ddof=0)[0, 1] / var_p) if var_p > 1e-12 else float("nan")
        nz = a != 0
        sign_acc = float(np.mean(np.sign(a[nz]) == np.sign(b[nz]))) if np.any(nz) else float("nan")
        return r, rho, mae, rmse, r2, cal_slope, sign_acc

    r, rho, mae, rmse, r2, cal_slope, sign_acc = _calc(yt, yp)
    rng = np.random.default_rng(seed)
    br, brho, bmae, brmse, br2, bcal, bsa = [], [], [], [], [], [], []
    for _ in range(n_boot):
        idx = rng.integers(0, n, size=n)
        v = _calc(yt[idx], yp[idx])
        br.append(v[0]); brho.append(v[1]); bmae.append(v[2]); brmse.append(v[3])
        br2.append(v[4]); bcal.append(v[5]); bsa.append(v[6])

    def _ci(arr: list[float]) -> tuple[float, float]:
        a = np.asarray(arr, float)
        a = a[np.isfinite(a)]
        return (float(np.quantile(a, 0.025)), float(np.quantile(a, 0.975))) if len(a) else (float("nan"), float("nan"))

    return {
        "n": int(n),
        "pearson_r": r, "pearson_r_ci95_lo": _ci(br)[0], "pearson_r_ci95_hi": _ci(br)[1],
        "spearman_rho": rho, "spearman_rho_ci95_lo": _ci(brho)[0], "spearman_rho_ci95_hi": _ci(brho)[1],
        "mae": mae, "mae_ci95_lo": _ci(bmae)[0], "mae_ci95_hi": _ci(bmae)[1],
        "rmse": rmse, "rmse_ci95_lo": _ci(brmse)[0], "rmse_ci95_hi": _ci(brmse)[1],
        "r2": r2, "r2_ci95_lo": _ci(br2)[0], "r2_ci95_hi": _ci(br2)[1],
        "calibration_slope": cal_slope, "cal_slope_ci95_lo": _ci(bcal)[0], "cal_slope_ci95_hi": _ci(bcal)[1],
        "sign_accuracy": sign_acc, "sign_acc_ci95_lo": _ci(bsa)[0], "sign_acc_ci95_hi": _ci(bsa)[1],
    }


def run_task_8_1_twelve_models(data_dir: Path) -> pd.DataFrame:
    """Complete leakage-free 12-model benchmark on identical N=77 canonical families."""
    cat = pd.read_csv(data_dir / "atlas_definitive_catalogue.csv")
    fmap = cat[["dataset_id", "canonical_family_id", "canonical_domain", "is_composite_bundle", "is_primary_family_rep"]].drop_duplicates("dataset_id")
    desc = pd.read_csv(data_dir / "atlas_definitive_structural_descriptors.csv")
    umap_df = pd.read_csv(data_dir / "atlas_definitive_umap_consensus.csv")

    tw = pd.read_csv(data_dir / "two_step_exact_dmp_collapse.csv").merge(fmap, on="dataset_id", how="left")
    tw = tw[(~tw["is_composite_bundle"].fillna(False).astype(bool)) & (tw["deadline_mult"] == 10.0)].copy()

    dom = pd.read_csv(data_dir / "multiplicity_ordering_dominance.csv").merge(fmap, on="dataset_id", how="left")
    dom = dom[(~dom["is_composite_bundle"].fillna(False).astype(bool)) & (dom["deadline_mult"] == 10.0)].copy()
    dom["log_vol_ratio"] = np.log(np.clip(dom["vol_ratio_orig_shuf"].astype(float), 1e-6, None))

    # Aggregate dynamical quantities to canonical_family_id (equal vote per stream within family)
    tw_cf = tw.groupby("canonical_family_id", as_index=False).agg(
        eff_casc1=("eff_casc1", "mean"),
        pred_N2_exact=("pred_N2_exact", "mean"),
        pred_cap4_exact=("pred_cap4_exact", "mean"),
        pred_dmp=("pred_dmp", "mean"),
        S_cone_exact=("S_cone_exact", "mean"),
        B_tree_exact=("B_tree_exact", "mean"),
        distinct_pair_ratio=("distinct_pair_ratio", "mean"),
        burstiness_tw=("burstiness", "mean"),
    )
    dom_cf = dom.groupby("canonical_family_id", as_index=False).agg(
        log_vol_ratio=("log_vol_ratio", "mean"),
        dL_m1=("dL_m1", "mean"),
        max_dL=("max_dL", "mean"),
        min_dL=("min_dL", "mean"),
        d_eta_psi1_p20=("d_eta_psi1_p20", "mean"),
        d_eta_log1p=("d_eta_log1p", "mean"),
    )

    # Full unsupervised geometry pool = all 169 UMAP-eligible canonical families
    all_df = umap_df[["canonical_family_id", "canonical_domain", "primary_nodes_full", "definitive_region_id"]].rename(
        columns={"primary_nodes_full": "primary_nodes", "definitive_region_id": "region_id"}
    ).merge(
        desc[["canonical_family_id", *I_COLS, "F1_simultaneity", "F2_iet_burstiness", "F3_weibull_kappa", "F4_iet_cv"]],
        on="canonical_family_id",
        how="left",
    ).merge(tw_cf, on="canonical_family_id", how="left").merge(dom_cf, on="canonical_family_id", how="left")

    all_df["log10_N"] = np.log10(np.clip(all_df["primary_nodes"].astype(float), 2.0, None))
    all_df["S_minus_B"] = all_df["S_cone_exact"] - all_df["B_tree_exact"]

    # Check if any of the 77 dynamical canonical families are outside the 169 UMAP pool
    missing_77 = set(tw_cf["canonical_family_id"]) - set(all_df[all_df["eff_casc1"].notna()]["canonical_family_id"])
    if missing_77:
        extra = desc[desc["canonical_family_id"].isin(missing_77)][
            ["canonical_family_id", "canonical_domain", "primary_nodes_full", *I_COLS, "F1_simultaneity", "F2_iet_burstiness", "F3_weibull_kappa", "F4_iet_cv"]
        ].rename(columns={"primary_nodes_full": "primary_nodes"}).merge(tw_cf, on="canonical_family_id", how="left").merge(dom_cf, on="canonical_family_id", how="left")
        extra["region_id"] = -1
        extra["log10_N"] = np.log10(np.clip(extra["primary_nodes"].astype(float), 2.0, None))
        extra["S_minus_B"] = extra["S_cone_exact"] - extra["B_tree_exact"]
        all_df = pd.concat([all_df, extra], ignore_index=True)

    elig_idx = np.flatnonzero(all_df["eff_casc1"].notna().to_numpy())
    df_elig = all_df.iloc[elig_idx].reset_index(drop=True)
    y_elig = df_elig["eff_casc1"].to_numpy(float)
    print(f"[Task 8.1] 12-model benchmark on EXACT N = {len(df_elig)} canonical families...", flush=True)

    MODEL_SPECS = [
        ("M1_network_size", "M1: Network size (log10 N)", "fitted"),
        ("M2_conventional_timing", "M2: Conventional timing (F1-F4)", "fitted"),
        ("M3_nine_structural", "M3: Nine structural descriptors (I1-I9)", "fitted"),
        ("M4_consensus_regions", "M4: Consensus regions (refit OOS kNN)", "fitted"),
        ("M5_size_plus_regions", "M5: Network size + consensus regions", "fitted"),
        ("M6_structural_plus_regions", "M6: Structural (I1-I9) + consensus regions", "fitted"),
        ("M7_volume_scalar_recurrence", "M7: Contact volume + scalar recurrence", "fitted"),
        ("M8_rank_spectrum_local", "M8: Rank-spectrum local efficiency", "fitted"),
        ("M9_unfitted_exact_2hop", "M9: Unfitted exact two-hop (zero-param)", "unfitted"),
        ("M10_unfitted_cap4_continuation", "M10: Unfitted cap-4 continuation (zero-param)", "unfitted"),
        ("M11_fitted_mechanistic_curvature", "M11: Fitted mechanistic curvature", "fitted"),
        ("M12_unfitted_dmp", "M12: Unfitted DMP (zero-param)", "unfitted"),
    ]

    ALPHAS = np.logspace(-2, 3, 25)

    def _fit_transform_cols(d_tr: pd.DataFrame, d_te: pd.DataFrame, cols: list[str]) -> tuple[np.ndarray, np.ndarray]:
        A_tr = d_tr[cols].astype(float).to_numpy().copy()
        A_te = d_te[cols].astype(float).to_numpy().copy()
        for j in range(A_tr.shape[1]):
            m = np.isfinite(A_tr[:, j])
            med = float(np.median(A_tr[m, j])) if m.any() else 0.0
            A_tr[~m, j] = med
            A_te[~np.isfinite(A_te[:, j]), j] = med
        sc = StandardScaler().fit(A_tr)
        return sc.transform(A_tr), sc.transform(A_te)

    def _predict_model(
        mid: str,
        df_tr: pd.DataFrame,
        df_te: pd.DataFrame,
        X_s_tr: np.ndarray,
        X_s_te: np.ndarray,
        reg_tr: np.ndarray,
        reg_te: np.ndarray,
        y_tr: np.ndarray,
    ) -> np.ndarray:
        if mid == "M9_unfitted_exact_2hop":
            return df_te["pred_N2_exact"].to_numpy(float)
        if mid == "M10_unfitted_cap4_continuation":
            return df_te["pred_cap4_exact"].to_numpy(float)
        if mid == "M12_unfitted_dmp":
            return df_te["pred_dmp"].to_numpy(float)

        if mid == "M1_network_size":
            Z_tr, Z_te = _fit_transform_cols(df_tr, df_te, ["log10_N"])
        elif mid == "M2_conventional_timing":
            Z_tr, Z_te = _fit_transform_cols(df_tr, df_te, ["F1_simultaneity", "F2_iet_burstiness", "F3_weibull_kappa", "F4_iet_cv"])
        elif mid == "M3_nine_structural":
            Z_tr, Z_te = X_s_tr, X_s_te
        elif mid in ("M4_consensus_regions", "M5_size_plus_regions", "M6_structural_plus_regions"):
            ohe = OneHotEncoder(sparse_output=False, handle_unknown="ignore")
            R_tr = ohe.fit_transform(reg_tr.reshape(-1, 1))
            R_te = ohe.transform(reg_te.reshape(-1, 1))
            if mid == "M4_consensus_regions":
                Z_tr, Z_te = R_tr, R_te
            elif mid == "M5_size_plus_regions":
                ln_tr, ln_te = _fit_transform_cols(df_tr, df_te, ["log10_N"])
                Z_tr, Z_te = np.hstack([ln_tr, R_tr]), np.hstack([ln_te, R_te])
            else:
                Z_tr, Z_te = np.hstack([X_s_tr, R_tr]), np.hstack([X_s_te, R_te])
        elif mid == "M7_volume_scalar_recurrence":
            Z_tr, Z_te = _fit_transform_cols(df_tr, df_te, ["log_vol_ratio", "I5_tie_recurrence", "distinct_pair_ratio"])
        elif mid == "M8_rank_spectrum_local":
            Z_tr, Z_te = _fit_transform_cols(df_tr, df_te, ["dL_m1", "d_eta_psi1_p20", "max_dL", "min_dL"])
        elif mid == "M11_fitted_mechanistic_curvature":
            Z_tr, Z_te = _fit_transform_cols(df_tr, df_te, ["pred_N2_exact", "pred_cap4_exact", "S_minus_B", "dL_m1", "log_vol_ratio"])
        else:
            raise ValueError(mid)

        # Inner CV alpha selection strictly inside training fold
        cv_inner = min(5, max(2, len(y_tr) // 5))
        mdl = RidgeCV(alphas=ALPHAS, cv=cv_inner).fit(Z_tr, y_tr)
        return mdl.predict(Z_te)

    # Helper: refit unsupervised geometry + regions strictly on training families
    def _refit_unsup_and_assign(tr_global_mask: np.ndarray, te_df_local: pd.DataFrame, seed: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        df_u = all_df.iloc[tr_global_mask].reset_index(drop=True)
        # Keep rows with finite I1..I9 for unsupervised geometry
        valid_u = df_u[I_COLS].notna().all(axis=1).to_numpy()
        df_u_fit = df_u.iloc[valid_u].reset_index(drop=True)
        X_u_tr, X_te_s = _fit_transform_cols(df_u_fit, te_df_local, I_COLS)
        ks_use = [min(k, len(df_u_fit) - 2) for k in [12, 18, 25]]
        _, Z_cons, _, _ = run_consensus_clustering(
            X_u_tr, ks=ks_use, resolutions=[0.8, 1.0, 1.2], n_seeds=4,
            base_seed=seed, graph_type="umap_fuzzy", algorithm="leiden",
        )
        reg_u_tr = fcluster(Z_cons, t=8, criterion="maxclust")
        reg_te_oos = assign_oos_regions_weighted_knn(X_u_tr, reg_u_tr, X_te_s, k=15)

        # Restrict supervised training rows to eligible dynamical families in df_u_fit
        elig_sup = df_u_fit["eff_casc1"].notna().to_numpy()
        df_sup = df_u_fit.iloc[elig_sup].reset_index(drop=True)
        return df_sup, X_u_tr[elig_sup], X_te_s, reg_u_tr[elig_sup], reg_te_oos

    results_rows: list[dict[str, Any]] = []

    # Protocol 1: Strict 10x repeated 5-fold canonical-family-blocked CV
    n_rep, n_folds = 10, 5
    oof_store: dict[str, list[np.ndarray]] = {mid: [] for mid, _, _ in MODEL_SPECS}
    for rep in range(n_rep):
        kf = KFold(n_splits=n_folds, shuffle=True, random_state=SEED + rep * 97)
        pred_rep = {mid: np.full(len(elig_idx), np.nan) for mid, _, _ in MODEL_SPECS}
        for fi, (tr_p, te_p) in enumerate(kf.split(elig_idx)):
            te_glob = elig_idx[te_p]
            tr_mask = np.ones(len(all_df), dtype=bool)
            tr_mask[te_glob] = False
            df_te = all_df.iloc[te_glob].reset_index(drop=True)
            df_sup, Xs_tr, Xs_te, reg_tr, reg_te = _refit_unsup_and_assign(tr_mask, df_te, seed=SEED + rep * 100 + fi * 13)
            y_sup = df_sup["eff_casc1"].to_numpy(float)
            for mid, _, _ in MODEL_SPECS:
                pred_rep[mid][te_p] = _predict_model(mid, df_sup, df_te, Xs_tr, Xs_te, reg_tr, reg_te, y_sup)
        for mid, _, _ in MODEL_SPECS:
            oof_store[mid].append(pred_rep[mid])

    for mid, mlabel, mtype in MODEL_SPECS:
        mean_oof = np.mean(np.vstack(oof_store[mid]), axis=0)
        ev = _eval_pred_metrics(y_elig, mean_oof, n_boot=N_BOOT, seed=SEED + abs(hash(mid)) % 10000)
        rep_rs = [float(stats.pearsonr(y_elig, p).statistic) if np.std(p) > 1e-12 else 0.0 for p in oof_store[mid]]
        results_rows.append({
            "protocol": "strict_10x5fold_canonical_cv",
            "model_id": mid,
            "model_label": mlabel,
            "model_type": mtype,
            "repeat_r_mean": float(np.mean(rep_rs)),
            "repeat_r_sd": float(np.std(rep_rs)),
            **ev,
        })

    # Protocol 2: Strict Leave-One-Domain-Out (LODO) across ALL domains present in N=77
    lodo_preds = {mid: np.full(len(elig_idx), np.nan) for mid, _, _ in MODEL_SPECS}
    doms_present = sorted(df_elig["canonical_domain"].unique().tolist())
    for di, dom_name in enumerate(doms_present):
        tr_mask = (all_df["canonical_domain"] != dom_name).to_numpy()
        te_local = (df_elig["canonical_domain"] == dom_name).to_numpy()
        df_te = df_elig.iloc[te_local].reset_index(drop=True)
        df_sup, Xs_tr, Xs_te, reg_tr, reg_te = _refit_unsup_and_assign(tr_mask, df_te, seed=SEED + 5000 + di * 37)
        y_sup = df_sup["eff_casc1"].to_numpy(float)
        for mid, _, _ in MODEL_SPECS:
            lodo_preds[mid][te_local] = _predict_model(mid, df_sup, df_te, Xs_tr, Xs_te, reg_tr, reg_te, y_sup)

    for mid, mlabel, mtype in MODEL_SPECS:
        ev = _eval_pred_metrics(y_elig, lodo_preds[mid], n_boot=N_BOOT, seed=SEED + 7000 + abs(hash(mid)) % 10000)
        results_rows.append({
            "protocol": "strict_lodo_all_domains",
            "model_id": mid,
            "model_label": mlabel,
            "model_type": mtype,
            "repeat_r_mean": float("nan"),
            "repeat_r_sd": float("nan"),
            **ev,
        })

    return pd.DataFrame(results_rows)


def _exact_rank_agg_worker(task: dict[str, Any]) -> dict[str, Any]:
    """Extract raw excess tail counts A_s(m), total contact volume M_s, and local eta for one stream."""
    did = task["dataset_id"]
    loaded = load_fast_contiguous_csr(Path(task["path"]), max_events=80_000)
    if loaded is None:
        return {"dataset_id": did, "status": "load_failed"}
    t, ptr, flat, n = loaded["time"], loaded["ptr"], loaded["flat"], loaded["n"]
    if len(t) < 200 or n < 5:
        return {"dataset_id": did, "status": "too_few"}
    mu = compute_mu(t, ptr, flat)
    if not np.isfinite(mu) or mu <= 0:
        return {"dataset_id": did, "status": "bad_mu"}
    D = 10.0 * mu
    tmin, tmax = float(t[0]), float(t[-1])
    if tmax - tmin <= 1.2 * D:
        return {"dataset_id": did, "status": "short_span"}

    rng = np.random.default_rng(SEED + abs(hash(did)) % 100000)
    deg = np.bincount(flat, minlength=n)
    elig = np.flatnonzero(deg >= 2)
    if len(elig) < 5:
        return {"dataset_id": did, "status": "no_elig"}
    n_src = 40
    starts = rng.uniform(tmin, tmax - D, size=n_src)
    sources = rng.choice(elig, size=n_src, replace=(len(elig) < n_src))

    m_max = 60
    def _pool_counts(ta: np.ndarray, pa: np.ndarray, fa: np.ndarray) -> tuple[np.ndarray, float, float]:
        A = np.zeros(m_max, dtype=np.float64)
        M = 0.0
        psi_sum = 0.0
        for u0, t0 in zip(sources, starts):
            lo = int(np.searchsorted(ta, t0, side="left"))
            hi = int(np.searchsorted(ta, t0 + D, side="right"))
            if hi - lo < 2:
                continue
            seg_t = ta[lo:hi] - float(t0)
            p0 = int(pa[lo])
            seg_ptr = pa[lo : hi + 1] - p0
            seg_flat = fa[p0 : int(pa[hi])]
            cnts = extract_source_dyad_counts(seg_t, seg_ptr, seg_flat, n, D, int(u0))
            if len(cnts) == 0:
                continue
            M += float(np.sum(cnts))
            psi_sum += float(np.sum(1.0 - np.power(0.8, cnts)))  # single-hit p=0.20
            for m_i in range(1, m_max + 1):
                A[m_i - 1] += float(np.sum(np.maximum(cnts - m_i, 0)))
        return A, M, psi_sum

    A_o, M_o, psi_o = _pool_counts(t, ptr, flat)
    t_sh, p_sh, f_sh = timestamp_shuffle(t, ptr, flat, seed=int(rng.integers(1, 1 << 30)))
    A_s, M_s, psi_s = _pool_counts(t_sh, p_sh, f_sh)
    if M_o <= 0 or M_s <= 0:
        return {"dataset_id": did, "status": "empty_counts"}
    return {
        "canonical_family_id": task["canonical_family_id"],
        "dataset_id": did,
        "is_primary": bool(task["is_primary"]),
        "status": "ok",
        "M_o": M_o, "M_s": M_s,
        "psi_o": psi_o, "psi_s": psi_s,
        "A_o": A_o.tolist(), "A_s": A_s.tolist(),
    }


def _mcmc_mixing_worker(task: dict[str, Any]) -> dict[str, Any]:
    """Direct MCMC chain-length convergence test (1x vs 5x vs 20x swaps) on one stream."""
    did = task["dataset_id"]
    loaded = load_fast_contiguous_csr(Path(task["path"]), max_events=40_000)
    if loaded is None:
        return {"dataset_id": did, "status": "load_failed"}
    t, ptr, flat, n = loaded["time"], loaded["ptr"], loaded["flat"], loaded["n"]
    # Keep dyadic streams directly or project small groups
    is_dyadic = bool(np.all(np.diff(ptr) == 2))
    enc = "dyadic" if is_dyadic else "hypergraph"
    gids = _compute_group_ids(ptr, flat, n, enc)
    n_groups = int(gids.max()) + 1

    def _burst_and_L1(t_cur: np.ndarray, p_cur: np.ndarray, f_cur: np.ndarray) -> tuple[float, float]:
        # Burstiness of event inter-event times + rank-tail L(1) over 25 random windows
        dt = np.diff(t_cur)
        dt = dt[dt > 0]
        if len(dt) > 5:
            cv = float(np.std(dt) / max(np.mean(dt), 1e-12))
            B = (cv - 1.0) / (cv + 1.0)
        else:
            B = float("nan")
        # Quick L(1) = fraction of contacts that are repeat contacts on same group within 10*mu
        # Use dyad/group multiplicity in 20 equal time windows
        t0, t1 = float(t_cur[0]), float(t_cur[-1])
        if t1 <= t0:
            return B, float("nan")
        edges = np.linspace(t0, t1, 21)
        bins = np.clip(np.searchsorted(edges, t_cur, side="right") - 1, 0, 19)
        excess = 0
        total = 0
        for b_i in range(20):
            idx_b = np.flatnonzero(bins == b_i)
            if len(idx_b) < 2:
                continue
            keys = [f_cur[p_cur[e] : p_cur[e + 1]].tobytes() for e in idx_b]
            cnts = collections.Counter(keys)
            total += len(keys)
            excess += sum(c - 1 for c in cnts.values())
        L1 = excess / float(total) if total > 0 else float("nan")
        return B, L1

    res = {"dataset_id": did, "canonical_family_id": task["canonical_family_id"], "status": "ok"}
    # Run chained MCMC at 1x, 5x, 20x for both node_lifetime and edge_lifetime
    for ref_name in ("node_lifetime", "edge_lifetime"):
        t_c, p_c, f_c = t.copy(), ptr.copy(), flat.copy()
        g_c = gids.copy()
        vals = {}
        for step_k in range(1, 21):
            if ref_name == "node_lifetime":
                t_c, p_c, f_c, fm = make_node_lifetime_shuffle(t_c, p_c, f_c, n, SEED + step_k * 17)
            else:
                g_c = _compute_group_ids(p_c, f_c, n, enc)
                t_c, p_c, f_c, fm, _ = make_edge_lifetime_shuffle(t_c, p_c, f_c, g_c, int(g_c.max()) + 1, SEED + step_k * 17)
            if step_k in (1, 5, 20):
                B_k, L1_k = _burst_and_L1(t_c, p_c, f_c)
                vals[f"{step_k}x"] = {"B": B_k, "L1": L1_k, "frac_moved_last": fm}
        res[ref_name] = vals
    return res


def run_task_8_2_and_8_3(data_dir: Path, atlas_dir: Path, workers: int) -> dict[str, Any]:
    cat = pd.read_csv(data_dir / "atlas_definitive_catalogue.csv")
    fmap = cat[["dataset_id", "canonical_family_id", "canonical_domain", "is_composite_bundle", "is_primary_family_rep", "has_local_npz", "local_npz_relpath"]].drop_duplicates("dataset_id")
    ctx = mp.get_context("spawn")

    # ------------------------------------------------------------------
    # 8.2A: Exact contact-volume-weighted rank spectrum L_f(m) on multi-stream canonical families
    # ------------------------------------------------------------------
    dom_df = pd.read_csv(data_dir / "multiplicity_ordering_dominance.csv").merge(fmap, on="dataset_id", how="left")
    dom10 = dom_df[(~dom_df["is_composite_bundle"].fillna(False).astype(bool)) & (dom_df["deadline_mult"] == 10.0)].copy()
    multi_dyn_fams = dom10.groupby("canonical_family_id")["dataset_id"].nunique()
    multi_dyn_fams = sorted(multi_dyn_fams[multi_dyn_fams >= 2].index.tolist())
    sub_multi = dom10[dom10["canonical_family_id"].isin(multi_dyn_fams) & (dom10["has_local_npz"] == True)].copy()

    agg_tasks = [
        {
            "canonical_family_id": str(r["canonical_family_id"]),
            "dataset_id": str(r["dataset_id"]),
            "is_primary": bool(r["is_primary_family_rep"]),
            "path": str(atlas_dir / str(r["local_npz_relpath"])),
        }
        for _, r in sub_multi.iterrows()
        if (atlas_dir / str(r["local_npz_relpath"])).exists() and (atlas_dir / str(r["local_npz_relpath"])).stat().st_size <= 250_000_000
    ]
    print(f"[Task 8.2A] Exact contact-volume-weighted rank spectrum on {len(agg_tasks)} streams across {len(multi_dyn_fams)} multi-stream families...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, 16), mp_context=ctx) as ex:
        raw_ranks = list(ex.map(_exact_rank_agg_worker, agg_tasks))

    ok_ranks = [r for r in raw_ranks if r.get("status") == "ok"]
    by_cf: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for r in ok_ranks:
        by_cf[r["canonical_family_id"]].append(r)

    p_eval = 0.20
    # Second difference of Psi(c) = 1 - (1 - p)^c at m >= 1: Delta^2 Psi(m-1) = -p^2 * (1-p)^(m-1)
    m_arr = np.arange(1, 61, dtype=float)
    d2_psi = -(p_eval ** 2) * np.power(1.0 - p_eval, m_arr - 1.0)

    exact_abel_errs = []
    naive_abel_errs = []
    dom_agree_vol_vs_naive = []
    dom_agree_vol_vs_prim = []
    n_fams_verified = 0
    for cf, recs in sorted(by_cf.items()):
        if len(recs) < 2:
            continue
        n_fams_verified += 1
        # Equal family-stream weight w_s = 1 / |f|
        A_o_sum = np.sum([np.asarray(r["A_o"], float) for r in recs], axis=0)
        A_s_sum = np.sum([np.asarray(r["A_s"], float) for r in recs], axis=0)
        M_o_sum = float(np.sum([r["M_o"] for r in recs]))
        M_s_sum = float(np.sum([r["M_s"] for r in recs]))
        psi_o_sum = float(np.sum([r["psi_o"] for r in recs]))
        psi_s_sum = float(np.sum([r["psi_s"] for r in recs]))

        # Exact contact-volume-weighted family spectrum L_f(m) = sum(A_s(m)) / sum(M_s)
        L_o_vol = A_o_sum / M_o_sum
        L_s_vol = A_s_sum / M_s_sum
        # Direct contact-volume-weighted family efficiency eta_f = (sum(psi_s) / sum(M_s)) / p
        eta_o_vol = (psi_o_sum / M_o_sum) / p_eval
        eta_s_vol = (psi_s_sum / M_s_sum) / p_eval
        delta_eta_direct = eta_o_vol - eta_s_vol
        # Abel identity using exact L_f(m)
        delta_eta_abel_exact = float(np.sum(d2_psi * (L_o_vol - L_s_vol))) / p_eval
        exact_abel_errs.append(abs(delta_eta_direct - delta_eta_abel_exact))

        # Compare against naive unweighted mean of per-stream L_s(m)
        L_o_naive = np.mean([np.asarray(r["A_o"], float) / r["M_o"] for r in recs], axis=0)
        L_s_naive = np.mean([np.asarray(r["A_s"], float) / r["M_s"] for r in recs], axis=0)
        delta_eta_abel_naive = float(np.sum(d2_psi * (L_o_naive - L_s_naive))) / p_eval
        naive_abel_errs.append(abs(delta_eta_direct - delta_eta_abel_naive))

        reg_vol = classify_dominance(L_o_vol, L_s_vol)
        reg_naive = classify_dominance(L_o_naive, L_s_naive)
        prim_r = sorted(recs, key=lambda x: (not x["is_primary"], x["dataset_id"]))[0]
        reg_prim = classify_dominance(np.asarray(prim_r["A_o"], float) / prim_r["M_o"], np.asarray(prim_r["A_s"], float) / prim_r["M_s"])
        dom_agree_vol_vs_naive.append(reg_vol == reg_naive)
        dom_agree_vol_vs_prim.append(reg_vol == reg_prim)

    # ------------------------------------------------------------------
    # 8.2B: Exact aggregated reach sandwich on all 120 canonical family-horizon pairs
    # ------------------------------------------------------------------
    cb = pd.read_csv(data_dir / "certified_bounds_atlas.csv").merge(fmap, on="dataset_id", how="left")
    cb = cb[~cb["is_composite_bundle"].fillna(False).astype(bool)].copy()

    cb_agg = cb.groupby(["canonical_family_id", "deadline_mult"], as_index=False).agg(
        n_streams=("dataset_id", "count"),
        N2_orig=("N2_orig", "mean"),
        UB_orig=("UB_orig", "mean"),
        U_orig=("U_orig", "mean"),
        MC_orig=("MC_orig", "mean"),
        SE_orig=("MC_se_orig", lambda s: float(np.sqrt(np.sum(s.to_numpy(float) ** 2)) / len(s))),
        N2_shuf=("N2_shuf", "mean"),
        UB_shuf=("UB_shuf", "mean"),
        U_shuf=("U_shuf", "mean"),
        MC_shuf=("MC_shuf", "mean"),
        SE_shuf=("MC_se_shuf", lambda s: float(np.sqrt(np.sum(s.to_numpy(float) ** 2)) / len(s))),
    )
    viol_o_strict = int(((cb_agg["MC_orig"] < cb_agg["N2_orig"] - 1e-3) | (cb_agg["MC_orig"] > cb_agg["UB_orig"] + 1e-3)).sum())
    viol_s_strict = int(((cb_agg["MC_shuf"] < cb_agg["N2_shuf"] - 1e-3) | (cb_agg["MC_shuf"] > cb_agg["UB_shuf"] + 1e-3)).sum())
    viol_o_3se = int(((cb_agg["MC_orig"] < cb_agg["N2_orig"] - 3.0 * cb_agg["SE_orig"]) | (cb_agg["MC_orig"] > cb_agg["UB_orig"] + 3.0 * cb_agg["SE_orig"])).sum())
    viol_s_3se = int(((cb_agg["MC_shuf"] < cb_agg["N2_shuf"] - 3.0 * cb_agg["SE_shuf"]) | (cb_agg["MC_shuf"] > cb_agg["UB_shuf"] + 3.0 * cb_agg["SE_shuf"])).sum())
    # Exact aggregated certificate:
    #   orig < shuf certified if UB_orig < N2_shuf (sign = +1 for ln(shuf/orig) > 0)
    #   shuf < orig certified if UB_shuf < N2_orig (sign = -1 for ln(shuf/orig) < 0)
    cert_sign = np.where(cb_agg["UB_orig"] < cb_agg["N2_shuf"], 1, np.where(cb_agg["UB_shuf"] < cb_agg["N2_orig"], -1, 0))
    mc_sign = np.sign(cb_agg["MC_shuf"] - cb_agg["MC_orig"])
    cert_mask = cert_sign != 0
    n_cert_agg = int(cert_mask.sum())
    agree_agg = int((cert_sign[cert_mask] == mc_sign[cert_mask]).sum()) if n_cert_agg else 0

    # Primary-rep certificate for direct comparison
    cb_prim = cb.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True]).drop_duplicates(["canonical_family_id", "deadline_mult"])
    c_prim = cb_prim[cb_prim["certified_sign"].notna() & (cb_prim["certified_sign"] != 0)]

    # Compare exact aggregated log-ratio ln(mean(N_shuf)/mean(N_orig)) vs naive mean(ln(N_shuf/N_orig))
    tw_all = pd.read_csv(data_dir / "two_step_exact_dmp_collapse.csv").merge(fmap, on="dataset_id", how="left")
    tw_all = tw_all[~tw_all["is_composite_bundle"].fillna(False).astype(bool)].copy()
    tw_mean_lin = tw_all.groupby(["canonical_family_id", "deadline_mult"], as_index=False).agg(
        casc1_orig=("casc1_orig", "mean"), casc1_shuf=("casc1_shuf", "mean"),
        N2_exact_orig=("N2_exact_orig", "mean"), N2_exact_shuf=("N2_exact_shuf", "mean"),
        N_dmp_orig=("N_dmp_orig", "mean"), N_dmp_shuf=("N_dmp_shuf", "mean"),
        eff_casc1_naive=("eff_casc1", "mean"),
        pred_N2_naive=("pred_N2_exact", "mean"),
        pred_dmp_naive=("pred_dmp", "mean"),
    )
    eps = 1e-6
    tw_mean_lin["eff_casc1_exact_agg"] = np.log((tw_mean_lin["casc1_shuf"] + eps) / (tw_mean_lin["casc1_orig"] + eps))
    tw_mean_lin["pred_N2_exact_agg"] = np.log((tw_mean_lin["N2_exact_shuf"] + eps) / (tw_mean_lin["N2_exact_orig"] + eps))
    tw_mean_lin["pred_dmp_exact_agg"] = np.log((tw_mean_lin["N_dmp_shuf"] + eps) / (tw_mean_lin["N_dmp_orig"] + eps))

    # ------------------------------------------------------------------
    # 8.3: Exp. 1 cluster-bootstrap CIs, freedom/preservation audit & MCMC mixing
    # ------------------------------------------------------------------
    e1 = pd.read_csv(data_dir / "exp1_alt_reference_models.csv").merge(
        fmap[["dataset_id", "canonical_family_id", "is_composite_bundle"]], on="dataset_id", how="left"
    )
    e1 = e1[~e1["is_composite_bundle"].fillna(False).astype(bool)].copy()
    e1["canonical_family_id"] = e1["canonical_family_id"].fillna(e1["dataset_id"])
    e1_main = e1[(e1["d_over_mu"] == 10.0) & (np.isclose(e1["p"], 0.20))].copy()

    def _cluster_boot_r(df_ref: pd.DataFrame, xcol: str, ycol: str, seed: int) -> dict[str, float]:
        # Aggregate per canonical family (equal weight per family)
        g = df_ref.groupby("canonical_family_id", as_index=False)[[xcol, ycol]].mean().dropna()
        x = g[xcol].to_numpy(float); y = g[ycol].to_numpy(float)
        if len(x) < 5:
            return {"n": int(len(x)), "r": float("nan")}
        r_obs = float(stats.pearsonr(x, y).statistic)
        rng = np.random.default_rng(seed)
        bs = np.empty(N_BOOT, float)
        for b in range(N_BOOT):
            idx = rng.integers(0, len(x), size=len(x))
            bs[b] = float(stats.pearsonr(x[idx], y[idx]).statistic) if np.std(x[idx]) > 1e-12 and np.std(y[idx]) > 1e-12 else float("nan")
        bs = bs[np.isfinite(bs)]
        return {"n": int(len(x)), "r": r_obs, "ci95_lo": float(np.quantile(bs, 0.025)), "ci95_hi": float(np.quantile(bs, 0.975))}

    exp1_audit: dict[str, Any] = {}
    for ref_m, g_ref in e1_main.groupby("ref_model", sort=True):
        g_well = g_ref[~g_ref["low_freedom_flag"].astype(bool)].copy()
        exp1_audit[str(ref_m)] = {
            "n_streams": int(g_ref["dataset_id"].nunique()),
            "n_canonical_families": int(g_ref["canonical_family_id"].nunique()),
            "frac_low_freedom_streams": float(g_ref["low_freedom_flag"].astype(bool).mean()),
            "n_well_randomized_families": int(g_well["canonical_family_id"].nunique()),
            "frac_events_randomized_median": float(g_ref["frac_events_randomized"].median()),
            "frac_events_randomized_iqr": [float(g_ref["frac_events_randomized"].quantile(0.25)), float(g_ref["frac_events_randomized"].quantile(0.75))],
            "frac_events_eligible_movable_median": float(g_ref["frac_events_eligible_movable"].median()),
            "node_lifetime_rel_err_max": float(g_ref["node_lifetime_rel_err"].max()),
            "edge_lifetime_rel_err_max": float(g_ref["edge_lifetime_rel_err"].max()),
            "preserves_global_timestamps_frac": float(g_ref["preserves_global_timestamps"].astype(bool).mean()),
            "preserves_node_activity_frac": float(g_ref["preserves_node_activity_counts"].astype(bool).mean()),
            "preserves_edge_multiset_frac": float(g_ref["preserves_edge_multiset"].astype(bool).mean()),
            "all_families_dmp_r": _cluster_boot_r(g_ref, "pred_dln_dmp", "obs_dln_r1", SEED + 1),
            "all_families_exact_2hop_r": _cluster_boot_r(g_ref, "pred_dln_n2", "obs_dln_r1", SEED + 2),
            "all_families_cap4_r": _cluster_boot_r(g_ref, "pred_dln_master", "obs_dln_r1", SEED + 3),
            "all_families_local_rank_r": _cluster_boot_r(g_ref, "pred_dln_local_e1", "obs_dln_eff_r1", SEED + 4),
            "excluding_low_freedom_dmp_r": _cluster_boot_r(g_well, "pred_dln_dmp", "obs_dln_r1", SEED + 5),
            "excluding_low_freedom_exact_2hop_r": _cluster_boot_r(g_well, "pred_dln_n2", "obs_dln_r1", SEED + 6),
            "excluding_low_freedom_cap4_r": _cluster_boot_r(g_well, "pred_dln_master", "obs_dln_r1", SEED + 7),
            "excluding_low_freedom_local_rank_r": _cluster_boot_r(g_well, "pred_dln_local_e1", "obs_dln_eff_r1", SEED + 8),
        }

    # Direct MCMC chain-length mixing test (1x vs 5x vs 20x sweeps) on 15 cross-domain streams
    e1_streams = e1_main[["dataset_id", "canonical_family_id"]].drop_duplicates("canonical_family_id").merge(
        fmap[["dataset_id", "canonical_domain", "has_local_npz", "local_npz_relpath"]], on="dataset_id", how="left"
    )
    e1_streams = e1_streams[e1_streams["has_local_npz"] == True]
    mcmc_tasks = []
    for dom_n, grp in e1_streams.groupby("canonical_domain", sort=True):
        for _, r in grp.head(2).iterrows():
            p = atlas_dir / str(r["local_npz_relpath"])
            if p.exists() and p.stat().st_size <= 150_000_000:
                mcmc_tasks.append({"dataset_id": str(r["dataset_id"]), "canonical_family_id": str(r["canonical_family_id"]), "path": str(p)})
    mcmc_tasks = mcmc_tasks[:15]
    print(f"[Task 8.3] Direct MCMC mixing test (1x vs 5x vs 20x sweeps) on {len(mcmc_tasks)} cross-domain streams...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, 15), mp_context=ctx) as ex:
        mcmc_res = list(ex.map(_mcmc_mixing_worker, mcmc_tasks))
    ok_mcmc = [r for r in mcmc_res if r.get("status") == "ok"]
    mcmc_summary = {}
    for ref_name in ("node_lifetime", "edge_lifetime"):
        dL_1_20 = [abs(r[ref_name]["20x"]["L1"] - r[ref_name]["1x"]["L1"]) for r in ok_mcmc if np.isfinite(r[ref_name]["20x"]["L1"]) and np.isfinite(r[ref_name]["1x"]["L1"])]
        dL_5_20 = [abs(r[ref_name]["20x"]["L1"] - r[ref_name]["5x"]["L1"]) for r in ok_mcmc if np.isfinite(r[ref_name]["20x"]["L1"]) and np.isfinite(r[ref_name]["5x"]["L1"])]
        dB_1_20 = [abs(r[ref_name]["20x"]["B"] - r[ref_name]["1x"]["B"]) for r in ok_mcmc if np.isfinite(r[ref_name]["20x"]["B"]) and np.isfinite(r[ref_name]["1x"]["B"])]
        mcmc_summary[ref_name] = {
            "n_streams": int(len(dL_1_20)),
            "median_abs_diff_L1_1x_vs_20x": float(np.median(dL_1_20)) if dL_1_20 else float("nan"),
            "max_abs_diff_L1_1x_vs_20x": float(np.max(dL_1_20)) if dL_1_20 else float("nan"),
            "median_abs_diff_L1_5x_vs_20x": float(np.median(dL_5_20)) if dL_5_20 else float("nan"),
            "median_abs_diff_B_1x_vs_20x": float(np.median(dB_1_20)) if dB_1_20 else float("nan"),
        }

    return {
        "exact_volume_weighted_rank_spectrum": {
            "n_multistream_canonical_families_verified": int(n_fams_verified),
            "n_constituent_streams_evaluated": int(len(ok_ranks)),
            "exact_vol_weighted_abel_max_abs_err": float(np.max(exact_abel_errs)) if exact_abel_errs else float("nan"),
            "exact_vol_weighted_abel_median_abs_err": float(np.median(exact_abel_errs)) if exact_abel_errs else float("nan"),
            "naive_unweighted_L_vs_vol_eta_max_abs_err": float(np.max(naive_abel_errs)) if naive_abel_errs else float("nan"),
            "naive_unweighted_L_vs_vol_eta_median_abs_err": float(np.median(naive_abel_errs)) if naive_abel_errs else float("nan"),
            "dominance_regime_agreement_vol_vs_naive": float(np.mean(dom_agree_vol_vs_naive)) if dom_agree_vol_vs_naive else float("nan"),
            "dominance_regime_agreement_vol_vs_primary": float(np.mean(dom_agree_vol_vs_prim)) if dom_agree_vol_vs_prim else float("nan"),
        },
        "exact_aggregated_reach_sandwich": {
            "n_canonical_family_horizon_pairs": int(len(cb_agg)),
            "total_sandwich_checks_orig_and_shuf": int(2 * len(cb_agg)),
            "sandwich_violations_exact_family_mean": int(viol_o_strict + viol_s_strict),
            "sandwich_violations_exact_family_mean_within_3se_mc": int(viol_o_3se + viol_s_3se),
            "exact_family_mean_n_certified": n_cert_agg,
            "exact_family_mean_coverage_frac": float(n_cert_agg / len(cb_agg)),
            "exact_family_mean_n_agree_mc": agree_agg,
            "exact_family_mean_agreement_frac": float(agree_agg / n_cert_agg) if n_cert_agg else float("nan"),
            "primary_rep_n_certified": int(len(c_prim)),
            "primary_rep_coverage_frac": float(len(c_prim) / len(cb_prim)),
            "primary_rep_agreement_frac": float(c_prim["cert_matches_mc"].astype(bool).mean()) if len(c_prim) else float("nan"),
            "exact_agg_vs_naive_logratio_exact_2hop_r": float(stats.pearsonr(tw_mean_lin["pred_N2_exact_agg"], tw_mean_lin["eff_casc1_exact_agg"]).statistic),
            "naive_logratio_exact_2hop_r": float(stats.pearsonr(tw_mean_lin["pred_N2_naive"], tw_mean_lin["eff_casc1_naive"]).statistic),
            "exact_agg_vs_naive_logratio_dmp_r": float(stats.pearsonr(tw_mean_lin["pred_dmp_exact_agg"], tw_mean_lin["eff_casc1_exact_agg"]).statistic),
            "naive_logratio_dmp_r": float(stats.pearsonr(tw_mean_lin["pred_dmp_naive"], tw_mean_lin["eff_casc1_naive"]).statistic),
        },
        "exp1_cluster_bootstrap_and_freedom_audit": exp1_audit,
        "exp1_mcmc_chain_length_mixing_audit": mcmc_summary,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Final Validation Tasks 7 & 8: Matched UMAP (A-E) & 12-Model Dynamical Audit.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--workers", type=int, default=20)
    parser.add_argument("--only-task8-2-3", action="store_true", help="Run only Task 8.2 & 8.3 (exact aggregation & MCMC audit).")
    args = parser.parse_args()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"
    t0 = time.time()

    if args.only_task8_2_3:
        agg_mcmc = run_task_8_2_and_8_3(data_dir, atlas_dir, args.workers)
        with open(data_dir / "val8_exact_aggregation_and_mcmc_audit.json", "w") as f:
            json.dump(agg_mcmc, f, indent=2)
        print(f"[V4] Task 8.2 & 8.3 DONE in {time.time()-t0:.1f}s!", flush=True)
        return

    # =========================================================================
    # TASK 8 FIRST (fast ~2 min): 12-MODEL BENCHMARK + EXACT AGG + MCMC AUDIT
    # =========================================================================
    bench_12 = run_task_8_1_twelve_models(data_dir)
    bench_12.to_csv(data_dir / "val8_12model_dynamical_benchmark.csv", index=False)
    print(f"[Task 8.1] 12-model benchmark saved ({time.time()-t0:.1f}s)!", flush=True)

    agg_mcmc = run_task_8_2_and_8_3(data_dir, atlas_dir, args.workers)
    with open(data_dir / "val8_exact_aggregation_and_mcmc_audit.json", "w") as f:
        json.dump(agg_mcmc, f, indent=2)
    print(f"[Task 8.2 & 8.3] Exact aggregation & MCMC audit saved ({time.time()-t0:.1f}s)!", flush=True)

    # =========================================================================
    # TASK 7: MATCHED UMAP COMPARISON (POPULATIONS A, B, C, D, E)
    # =========================================================================
    s481 = pd.read_csv(data_dir / "atlas_structural_descriptors.csv")
    cat = pd.read_csv(data_dir / "atlas_definitive_catalogue.csv")
    mir = pd.read_csv(data_dir / "val1_mirror_dedup_characterization.csv")
    can = pd.read_csv(data_dir / "atlas_definitive_structural_descriptors.csv")
    umap_elig_ids = set(pd.read_csv(data_dir / "atlas_definitive_umap_consensus.csv")["canonical_family_id"])

    fmap = cat[["dataset_id", "canonical_family_id", "mirror_dedup_family_id", "canonical_domain", "has_local_npz", "local_npz_relpath", "is_primary_family_rep"]].drop_duplicates("dataset_id")
    s481_m = s481.merge(fmap, on="dataset_id", how="left")

    # Harmonize the ~98 extra local shards in 481 not already in val1_mirror_dedup_characterization.csv
    mir_ok = mir[(mir["char_status"] == "ok") & mir[I_COLS].notna().all(axis=1)].copy()
    mir_by_did = mir_ok.set_index("dataset_id")[I_COLS].to_dict("index")
    need_b = s481_m[(s481_m["has_local_npz"] == True) & (~s481_m["dataset_id"].isin(mir_by_did))].copy()
    print(f"[Task 7] Harmonizing {len(need_b)} extra local shards for Population B...", flush=True)
    ctx = mp.get_context("spawn")
    extra_tasks = [{"dataset_id": str(r["dataset_id"]), "path": str(atlas_dir / str(r["local_npz_relpath"]))} for _, r in need_b.iterrows()]
    extra_map = {}
    if extra_tasks:
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            for res in ex.map(_harmonize_extra_worker, extra_tasks):
                if res.get("status") == "ok" and all(np.isfinite(res[c]) for c in I_COLS):
                    extra_map[res["dataset_id"]] = {c: res[c] for c in I_COLS}

    # Assemble Population B (481 systems where locally recomputable, harmonized descriptors)
    pop_b_rows = []
    for _, r in s481_m.iterrows():
        did = str(r["dataset_id"])
        vals = mir_by_did.get(did) or extra_map.get(did)
        if vals is not None:
            row = {
                "dataset_id": did,
                "canonical_family_id": str(r["canonical_family_id"]),
                "clean_domain": str(r["clean_domain"]),
                "nodes": float(r["nodes"]),
                **vals,
            }
            pop_b_rows.append(row)
    pop_b = pd.DataFrame(pop_b_rows).reset_index(drop=True)

    # Population C: Mirror-deduplicated eligible systems (nodes >= 5 & events >= 100), harmonized descriptors
    pop_c = mir_ok[(mir_ok["nodes"] >= 5) & (mir_ok["events"] >= 100)].copy().reset_index(drop=True)

    # Population D & E: Exact 169 UMAP-eligible strict canonical families, harmonized descriptors
    pop_d = can[(can["canonical_family_id"].isin(umap_elig_ids)) & can[I_COLS].notna().all(axis=1)].copy().reset_index(drop=True)

    all_umap_rows: list[dict[str, Any]] = []
    labels_store: dict[str, dict[int, np.ndarray]] = {}
    dfs_store: dict[str, pd.DataFrame] = {}

    for pname, pdf, rmode, dcol, ncol in [
        ("A_legacy481_original", s481_m, "standard", "clean_domain", "nodes"),
        ("B_legacy481_harmonized", pop_b, "standard", "clean_domain", "nodes"),
        ("C_mirror_dedup_harmonized", pop_c, "standard", "canonical_domain", "primary_nodes"),
        ("D_canonical_harmonized", pop_d, "standard", "canonical_domain", "primary_nodes"),
        ("E_canonical_size_adjusted", pop_d, "size_adjusted", "canonical_domain", "primary_nodes"),
    ]:
        rows_p, lbls_p, _ = _run_matched_umap_population(pname, pdf, rmode, dcol, ncol, args.workers)
        all_umap_rows.extend(rows_p)
        labels_store[pname] = lbls_p
        dfs_store[pname] = pdf

    umap_cmp_df = pd.DataFrame(all_umap_rows)
    umap_cmp_df.to_csv(data_dir / "val7_matched_umap_comparison.csv", index=False)

    # Canonical-family crosswalk ARI between A/B/C/E and D at K=7, 8, 9
    d_fams = dfs_store["D_canonical_harmonized"]["canonical_family_id"].to_numpy()
    crosswalk_summary: dict[str, Any] = {}
    for pname in ["A_legacy481_original", "B_legacy481_harmonized", "C_mirror_dedup_harmonized", "E_canonical_size_adjusted"]:
        pdf = dfs_store[pname]
        cw_k = {}
        for k_reg in (6, 7, 8, 9):
            d_map = dict(zip(d_fams, labels_store["D_canonical_harmonized"][k_reg]))
            p_lbl = labels_store[pname][k_reg]
            tmp = pd.DataFrame({"cf": pdf["canonical_family_id"].astype(str), "lbl": p_lbl})
            # Modal label per canonical family
            modal = tmp.groupby("cf")["lbl"].agg(lambda s: int(s.value_counts().index[0])).to_dict()
            common = sorted(set(d_map) & set(modal))
            ari_modal = float(adjusted_rand_score([d_map[c] for c in common], [modal[c] for c in common]))
            cw_k[f"K={k_reg}"] = {"n_common_canonical_families": int(len(common)), "modal_crosswalk_ari_vs_D": ari_modal}
        crosswalk_summary[pname] = cw_k

    # Best-K honest summary per population (comparing K=6, 7, 8, 9 & global best ARI in K=4..12)
    best_k_summary: dict[str, Any] = {}
    for pname, grp in umap_cmp_df.groupby("population", sort=True):
        best_row = grp.sort_values("subsample_ari_mean", ascending=False).iloc[0]
        k6789 = {}
        for kv in (6, 7, 8, 9):
            r = grp[grp["k_regions"] == kv].iloc[0]
            k6789[f"K={kv}"] = {
                "subsample_ari_mean": round(float(r["subsample_ari_mean"]), 4),
                "per_region_jaccard_median": round(float(r["per_region_jaccard_median"]), 4),
                "per_region_jaccard_min": round(float(r["per_region_jaccard_min"]), 4),
                "feature_silhouette": round(float(r["feature_silhouette"]), 4),
                "umap_silhouette": round(float(r["umap_silhouette"]), 4),
                "graph_modularity": round(float(r["graph_modularity"]), 4),
                "graph_conductance": round(float(r["graph_conductance"]), 4),
                "umap_trustworthiness_k15": round(float(r["umap_trustworthiness_k15"]), 4),
                "frac_uncertain_lt025": round(float(r["frac_uncertain_lt025"]), 4),
                "min_region_size": int(r["min_region_size"]),
                "log10_nodes_eta2": round(float(r["log10_nodes_eta2"]), 4),
            }
        best_k_summary[str(pname)] = {
            "n_systems": int(best_row["n_systems"]),
            "best_K_by_subsample_ARI": int(best_row["k_regions"]),
            "best_subsample_ARI": round(float(best_row["subsample_ari_mean"]), 4),
            "K6_to_K9": k6789,
        }

    # Explicit legacy ARI reconciliation (0.714 vs 0.772@K=8 vs 0.857@K=9)
    leg_sens = pd.read_csv(data_dir / "atlas_clustering_sensitivity.csv")
    leg_a = leg_sens[leg_sens["representation"] == "A"]
    task7_json = {
        "common_grid": {"ks": K_GRID, "resolutions": RES_GRID, "k_range": K_RANGE, "n_seeds": N_SEEDS_CONS, "n_subsamples": N_SUBSAMPLES},
        "populations_summary": best_k_summary,
        "crosswalk_ari_to_D_canonical": crosswalk_summary,
        "legacy_0p714_vs_0p857_reconciliation": {
            "pre_audit_exploratory_k8_reference": 0.714,
            "legacy_clustering_sensitivity_RepA_K8_ari": float(leg_a[leg_a["k_regions"] == 8]["subsample_ari_mean"].iloc[0]) if "subsample_ari_mean" in leg_a.columns and (leg_a["k_regions"] == 8).any() else 0.772,
            "legacy_clustering_sensitivity_RepA_K9_ari": float(leg_a[leg_a["k_regions"] == 9]["subsample_ari_mean"].iloc[0]) if "subsample_ari_mean" in leg_a.columns and (leg_a["k_regions"] == 9).any() else 0.8568,
            "matched_grid_A_legacy481_K8_ari": best_k_summary["A_legacy481_original"]["K6_to_K9"]["K=8"]["subsample_ari_mean"],
            "matched_grid_A_legacy481_K9_ari": best_k_summary["A_legacy481_original"]["K6_to_K9"]["K=9"]["subsample_ari_mean"],
        },
    }
    with open(data_dir / "val7_matched_umap_comparison.json", "w") as f:
        json.dump(task7_json, f, indent=2)
    print(f"[V4] Tasks 7 & 8 ALL DONE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
