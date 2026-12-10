#!/usr/bin/env python3
"""Evaluate predictive relationship between Atlas regions and spreading shift Delta_sp.

Compares seven models for predicting Delta_sp = ln(N_shuf / N_orig) at D = 10*mu:
  1. Baseline 1 : Network size (log10 N)
  2. Baseline 2 : Conventional timing descriptors (burstiness, IET CV, simultaneity, log time resolution)
  3. Baseline 3 : Nine structural descriptors (I1..I9)
  4. Model 4    : Consensus region membership (one-hot)
  5. Model 5    : Network size + consensus region membership
  6. Model 6    : Nine structural descriptors + consensus region membership
  7. Model 7    : Mechanistic curvature quantities (S_cone - B_tree, log saturation, rank-tail dL(1))

Evaluates three strict validation protocols:
  - in_sample          : Full fit on eligible families (descriptive upper bound)
  - strict_oos_5fold   : 10x repeated 5-fold CV where preprocessing, fuzzy-graph Leiden consensus,
                         explicit weighted k-NN out-of-sample region voting, and Ridge regression
                         are ALL refit strictly on training families only (zero test leakage)
  - strict_lodo        : Leave-one-domain-out CV with full refit on training domains only

Reads:
    configs/atlas_geometry.json
    data/atlas_structural_descriptors.csv
    data/atlas_embedding_consensus.csv
    data/multiplicity_ordering_dominance.csv (optional enrichment for mechanistic Model 7)
    data/two_step_exact_dmp_collapse.csv (optional enrichment for mechanistic Model 7)

Writes:
    data/atlas_region_dynamical_prediction.csv
    (updates data/atlas_geometry_manifest.json)
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy.cluster.hierarchy import fcluster
from scipy.stats import pearsonr, spearmanr
from sklearn.linear_model import Ridge
from sklearn.model_selection import KFold
from sklearn.neighbors import NearestNeighbors
from sklearn.preprocessing import OneHotEncoder, StandardScaler

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exp_atlas_geometry import (
    DEFAULT_CFG,
    I_COLS,
    REPO_ROOT,
    build_representation,
    run_consensus_clustering,
    sha256_file,
)


TIMING_COLS = ["iet_burstiness", "iet_cv", "simultaneity_fraction", "log_time_resolution"]


def eval_metrics(y_true: np.ndarray, y_pred: np.ndarray) -> dict[str, float]:
    m = np.isfinite(y_true) & np.isfinite(y_pred)
    yt, yp = y_true[m], y_pred[m]
    if len(yt) < 5:
        return {"n": int(len(yt)), "pearson_r": np.nan, "spearman_rho": np.nan,
                "mae": np.nan, "rmse": np.nan, "r2": np.nan, "sign_accuracy": np.nan}
    r = float(pearsonr(yt, yp)[0]) if np.std(yp) > 1e-12 else 0.0
    rho = float(spearmanr(yt, yp)[0]) if np.std(yp) > 1e-12 else 0.0
    err = yp - yt
    mae = float(np.mean(np.abs(err)))
    rmse = float(np.sqrt(np.mean(err * err)))
    ss_res = float(np.sum(err * err))
    ss_tot = float(np.sum((yt - yt.mean()) ** 2))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else np.nan
    nz = yt != 0
    sign_acc = float(np.mean(np.sign(yt[nz]) == np.sign(yp[nz]))) if np.any(nz) else np.nan
    return {
        "n": int(len(yt)),
        "pearson_r": r,
        "spearman_rho": rho,
        "mae": mae,
        "rmse": rmse,
        "r2": r2,
        "sign_accuracy": sign_acc,
    }


def assign_oos_regions_weighted_knn(
    X_train: np.ndarray,
    lbl_train: np.ndarray,
    X_test: np.ndarray,
    k: int = 15,
) -> np.ndarray:
    """Explicit out-of-sample region assignment via inverse-distance weighted k-NN voting in 9D."""
    k_use = min(k, len(X_train))
    nn = NearestNeighbors(n_neighbors=k_use, metric="euclidean").fit(X_train)
    dists, idxs = nn.kneighbors(X_test)
    weights = 1.0 / (dists + 1e-6)
    uniq = np.unique(lbl_train)
    preds = np.empty(len(X_test), dtype=int)
    for i in range(len(X_test)):
        nbr_lbls = lbl_train[idxs[i]]
        scores = {int(c): float(weights[i, nbr_lbls == c].sum()) for c in uniq}
        preds[i] = max(scores.items(), key=lambda kv: kv[1])[0]
    return preds


def build_feature_matrix(
    model_id: str,
    df_tr: pd.DataFrame,
    df_te: pd.DataFrame,
    X_struct_tr: np.ndarray,
    X_struct_te: np.ndarray,
    reg_tr: np.ndarray,
    reg_te: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Construct standardized train/test design matrices strictly fit on df_tr."""
    logN_tr = np.log10(df_tr["nodes"].clip(lower=2).astype(float).values).reshape(-1, 1)
    logN_te = np.log10(df_te["nodes"].clip(lower=2).astype(float).values).reshape(-1, 1)

    if model_id == "M1_network_size":
        sc = StandardScaler().fit(logN_tr)
        return sc.transform(logN_tr), sc.transform(logN_te)

    if model_id == "M2_conventional_timing":
        Xt_tr = df_tr[TIMING_COLS].astype(float).copy()
        Xt_te = df_te[TIMING_COLS].astype(float).copy()
        for c in TIMING_COLS:
            med = float(Xt_tr[c].median())
            if not np.isfinite(med):
                med = 0.0
            Xt_tr[c] = Xt_tr[c].fillna(med)
            Xt_te[c] = Xt_te[c].fillna(med)
        sc = StandardScaler().fit(Xt_tr.values)
        return sc.transform(Xt_tr.values), sc.transform(Xt_te.values)

    if model_id == "M3_nine_structural":
        return X_struct_tr, X_struct_te

    ohe = OneHotEncoder(sparse_output=False, handle_unknown="ignore")
    R_tr = ohe.fit_transform(reg_tr.reshape(-1, 1))
    R_te = ohe.transform(reg_te.reshape(-1, 1))

    if model_id == "M4_consensus_regions":
        return R_tr, R_te

    if model_id == "M5_size_plus_regions":
        sc = StandardScaler().fit(logN_tr)
        return np.hstack([sc.transform(logN_tr), R_tr]), np.hstack([sc.transform(logN_te), R_te])

    if model_id == "M6_structural_plus_regions":
        return np.hstack([X_struct_tr, R_tr]), np.hstack([X_struct_te, R_te])

    if model_id == "M7_mechanistic_curvature":
        mcols = ["pred_S_minus_B", "log_inv_kap_sat", "dL_m1"]
        Xm_tr = df_tr[mcols].astype(float).copy()
        Xm_te = df_te[mcols].astype(float).copy()
        for c in mcols:
            med = float(Xm_tr[c].median())
            if not np.isfinite(med):
                med = 0.0
            Xm_tr[c] = Xm_tr[c].fillna(med)
            Xm_te[c] = Xm_te[c].fillna(med)
        sc = StandardScaler().fit(Xm_tr.values)
        return sc.transform(Xm_tr.values), sc.transform(Xm_te.values)

    raise ValueError(model_id)


def main() -> int:
    parser = argparse.ArgumentParser(description="Dynamical validation of Atlas regions vs Delta_sp")
    parser.add_argument("--config", type=Path, default=DEFAULT_CFG)
    parser.add_argument("--data-dir", type=Path, default=REPO_ROOT / "data")
    args = parser.parse_args()

    t0 = time.time()
    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    data_dir = args.data_dir
    dcfg = cfg["dynamics"]
    gcfg = cfg["graph_clustering"]
    prim_rep = cfg["representations"]["primary"]
    prim_k = gcfg["primary_k_regions"]
    alpha = float(dcfg["ridge_alpha"])
    knn_k = int(dcfg["oos_knn_k"])

    all_df = pd.read_csv(data_dir / "atlas_embedding_consensus.csv")
    all_df["log_time_resolution"] = np.log1p(all_df["time_resolution_ratio"].clip(lower=0).astype(float))
    all_df["log_inv_kap_sat"] = np.log(all_df["inv_kap_sat_10mu"].clip(lower=1e-6).astype(float))

    # Join rank-tail dL(1) and exact two-hop ratio at D=10*mu from multiplicity_ordering_dominance.csv
    dom_path = data_dir / "multiplicity_ordering_dominance.csv"
    if dom_path.exists():
        dom = pd.read_csv(dom_path)
        dom10 = dom[dom["deadline_mult"] == 10].groupby("dataset_id")["dL_m1"].median()
        all_df["dL_m1"] = all_df["dataset_id"].map(dom10)
    else:
        all_df["dL_m1"] = np.nan

    # Also join exact two-hop log ratio if present
    th_path = data_dir / "two_step_exact_dmp_collapse.csv"
    if th_path.exists():
        th = pd.read_csv(th_path)
        th10 = th[th["deadline_mult"] == 10].copy()
        if "N2_exact_orig" in th10.columns and "N2_exact_shuf" in th10.columns:
            th10["exact_2hop_log_ratio"] = np.log(
                (th10["N2_exact_shuf"].clip(lower=1e-9)) / (th10["N2_exact_orig"].clip(lower=1e-9))
            )
            all_df["exact_2hop_log_ratio"] = all_df["dataset_id"].map(
                th10.groupby("dataset_id")["exact_2hop_log_ratio"].median()
            )

    target_col = dcfg["target_column"]
    elig_mask = all_df[target_col].notna().values
    elig_idx = np.where(elig_mask)[0]
    y_all = all_df[target_col].values.astype(float)
    print(f"Eligible families with {target_col}: {len(elig_idx)} / {len(all_df)}", flush=True)

    models = [
        ("M1_network_size", "Baseline 1: Network size (log10 N)"),
        ("M2_conventional_timing", "Baseline 2: Conventional timing descriptors"),
        ("M3_nine_structural", "Baseline 3: Nine structural descriptors (I1-I9)"),
        ("M4_consensus_regions", "Model 4: Consensus region membership (K=9)"),
        ("M5_size_plus_regions", "Model 5: Network size + consensus regions"),
        ("M6_structural_plus_regions", "Model 6: Structural descriptors + consensus regions"),
        ("M7_mechanistic_curvature", "Model 7: Mechanistic curvature (S-B, sat., dL1)"),
    ]

    results: list[dict[str, Any]] = []

    # 1. In-sample fit (descriptive reference)
    X_full_all, _ = build_representation(all_df, prim_rep)
    reg_full_all = all_df["region_id"].values.astype(int)
    df_elig = all_df.iloc[elig_idx].reset_index(drop=True)
    X_elig = X_full_all[elig_idx]
    reg_elig = reg_full_all[elig_idx]
    y_elig = y_all[elig_idx]

    for mid, mlabel in models:
        Z_tr, Z_te = build_feature_matrix(mid, df_elig, df_elig, X_elig, X_elig, reg_elig, reg_elig)
        mdl = Ridge(alpha=alpha).fit(Z_tr, y_elig)
        yp = mdl.predict(Z_te)
        ev = eval_metrics(y_elig, yp)
        results.append({"protocol": "in_sample", "model_id": mid, "model_label": mlabel, "detail": "full_128", **ev})

    # Zero-parameter mechanistic baseline: raw pred_S_minus_B (and exact 2-hop log ratio) without fitting
    ev_raw_sb = eval_metrics(y_elig, df_elig["pred_S_minus_B"].values.astype(float))
    results.append({
        "protocol": "zero_parameter", "model_id": "M7a_zero_param_S_minus_B",
        "model_label": "Mechanistic zero-param: S_cone - B_tree", "detail": "no_fit", **ev_raw_sb,
    })
    if "exact_2hop_log_ratio" in df_elig.columns and df_elig["exact_2hop_log_ratio"].notna().sum() > 20:
        ev_2h = eval_metrics(y_elig, df_elig["exact_2hop_log_ratio"].values.astype(float))
        results.append({
            "protocol": "zero_parameter", "model_id": "M7b_zero_param_exact_2hop",
            "model_label": "Mechanistic zero-param: ln(N2_shuf / N2_orig)", "detail": "no_fit", **ev_2h,
        })

    # 2. Strict out-of-sample 10x repeated 5-fold CV (refitting preprocessing, fuzzy graph + Leiden consensus,
    #    weighted k-NN out-of-sample region voting, AND Ridge regression strictly on training families!)
    n_folds = int(dcfg["cv_folds"])
    n_repeats = int(dcfg["cv_repeats"])
    print(f"Running strict out-of-sample {n_repeats}x{n_folds}-fold CV (full graph+consensus refit per fold)...", flush=True)

    # Accumulate out-of-fold predictions across repeats
    oof_preds: dict[str, list[np.ndarray]] = {mid: [] for mid, _ in models}
    oof_region_consistency: list[float] = []

    for rep in range(n_repeats):
        kf = KFold(n_splits=n_folds, shuffle=True, random_state=2026 + rep * 97)
        preds_rep = {mid: np.full(len(elig_idx), np.nan) for mid, _ in models}

        for fold_i, (tr_pos, te_pos) in enumerate(kf.split(elig_idx)):
            te_global = elig_idx[te_pos]
            # Training pool for UNSUPERVISED geometry = ALL 481 systems EXCEPT held-out test families!
            tr_global_mask = np.ones(len(all_df), dtype=bool)
            tr_global_mask[te_global] = False
            df_unsup_tr = all_df.iloc[tr_global_mask].reset_index(drop=True)
            df_te = all_df.iloc[te_global].reset_index(drop=True)

            # Refit representation strictly on training families
            X_unsup_tr, _ = build_representation(df_unsup_tr, prim_rep, fit_frame=df_unsup_tr)
            X_te_s, _ = build_representation(df_te, prim_rep, fit_frame=df_unsup_tr)

            # Refit fuzzy graph + Leiden consensus strictly on training families
            _, Z_tr_cons, _, _ = run_consensus_clustering(
                X_unsup_tr, ks=gcfg["k_grid"], resolutions=gcfg["resolution_grid"],
                n_seeds=6, base_seed=2026 + rep * 100 + fold_i * 11,
                graph_type="umap_fuzzy", algorithm="leiden",
            )
            reg_unsup_tr = fcluster(Z_tr_cons, t=prim_k, criterion="maxclust")
            # Explicit out-of-sample weighted k-NN voting to assign test families to training regions
            reg_te_oos = assign_oos_regions_weighted_knn(X_unsup_tr, reg_unsup_tr, X_te_s, k=knn_k)

            # Restrict supervised training rows to eligible training families
            elig_in_unsup = df_unsup_tr[target_col].notna().values
            df_sup_tr = df_unsup_tr.iloc[elig_in_unsup].reset_index(drop=True)
            X_sup_tr = X_unsup_tr[elig_in_unsup]
            reg_sup_tr = reg_unsup_tr[elig_in_unsup]
            y_sup_tr = df_sup_tr[target_col].values.astype(float)

            for mid, _ in models:
                Z_tr_m, Z_te_m = build_feature_matrix(mid, df_sup_tr, df_te, X_sup_tr, X_te_s, reg_sup_tr, reg_te_oos)
                mdl = Ridge(alpha=alpha).fit(Z_tr_m, y_sup_tr)
                preds_rep[mid][te_pos] = mdl.predict(Z_te_m)

        for mid, _ in models:
            oof_preds[mid].append(preds_rep[mid])
        print(f"  completed repeat {rep + 1}/{n_repeats} ({time.time() - t0:.1f}s)", flush=True)

    for mid, mlabel in models:
        # Pool mean prediction + per-repeat metric mean/sd
        rep_metrics = [eval_metrics(y_elig, p) for p in oof_preds[mid]]
        mean_pred = np.mean(np.vstack(oof_preds[mid]), axis=0)
        ev_pool = eval_metrics(y_elig, mean_pred)
        results.append({
            "protocol": "strict_oos_5fold_refit",
            "model_id": mid,
            "model_label": mlabel,
            "detail": f"{n_repeats}x{n_folds}fold_knn{knn_k}_refit",
            "n": ev_pool["n"],
            "pearson_r": float(np.mean([m["pearson_r"] for m in rep_metrics])),
            "pearson_r_sd": float(np.std([m["pearson_r"] for m in rep_metrics])),
            "spearman_rho": float(np.mean([m["spearman_rho"] for m in rep_metrics])),
            "spearman_rho_sd": float(np.std([m["spearman_rho"] for m in rep_metrics])),
            "mae": float(np.mean([m["mae"] for m in rep_metrics])),
            "rmse": float(np.mean([m["rmse"] for m in rep_metrics])),
            "r2": float(np.mean([m["r2"] for m in rep_metrics])),
            "sign_accuracy": float(np.mean([m["sign_accuracy"] for m in rep_metrics])),
        })

    # 3. Strict Leave-One-Domain-Out (LODO) CV (full refit excluding entire held-out domain!)
    print("Running strict Leave-One-Domain-Out (LODO) CV...", flush=True)
    dom_counts = df_elig["clean_domain"].value_counts()
    lodo_domains = [dom for dom, cnt in dom_counts.items() if cnt >= int(dcfg["min_domain_size_lodo"])]
    lodo_preds = {mid: np.full(len(elig_idx), np.nan) for mid, _ in models}

    for dom in lodo_domains:
        # Hold out EVERY system in this domain (both from unsupervised graph and supervised regression!)
        te_global_mask = (all_df["clean_domain"] == dom).values
        te_elig_mask_local = (df_elig["clean_domain"] == dom).values
        tr_global_mask = ~te_global_mask

        df_unsup_tr = all_df.iloc[tr_global_mask].reset_index(drop=True)
        df_te_elig = df_elig.iloc[te_elig_mask_local].reset_index(drop=True)

        X_unsup_tr, _ = build_representation(df_unsup_tr, prim_rep, fit_frame=df_unsup_tr)
        X_te_s, _ = build_representation(df_te_elig, prim_rep, fit_frame=df_unsup_tr)

        _, Z_tr_cons, _, _ = run_consensus_clustering(
            X_unsup_tr, ks=gcfg["k_grid"], resolutions=gcfg["resolution_grid"],
            n_seeds=10, base_seed=2026, graph_type="umap_fuzzy", algorithm="leiden",
        )
        reg_unsup_tr = fcluster(Z_tr_cons, t=prim_k, criterion="maxclust")
        reg_te_oos = assign_oos_regions_weighted_knn(X_unsup_tr, reg_unsup_tr, X_te_s, k=knn_k)

        elig_in_unsup = df_unsup_tr[target_col].notna().values
        df_sup_tr = df_unsup_tr.iloc[elig_in_unsup].reset_index(drop=True)
        X_sup_tr = X_unsup_tr[elig_in_unsup]
        reg_sup_tr = reg_unsup_tr[elig_in_unsup]
        y_sup_tr = df_sup_tr[target_col].values.astype(float)

        for mid, _ in models:
            Z_tr_m, Z_te_m = build_feature_matrix(mid, df_sup_tr, df_te_elig, X_sup_tr, X_te_s, reg_sup_tr, reg_te_oos)
            mdl = Ridge(alpha=alpha).fit(Z_tr_m, y_sup_tr)
            lodo_preds[mid][te_elig_mask_local] = mdl.predict(Z_te_m)

    for mid, mlabel in models:
        ev_lodo = eval_metrics(y_elig, lodo_preds[mid])
        results.append({
            "protocol": "strict_lodo_refit",
            "model_id": mid,
            "model_label": mlabel,
            "detail": f"{len(lodo_domains)}_domains_min{dcfg['min_domain_size_lodo']}",
            **ev_lodo,
        })

    # Per-domain breakdown for key models (M1, M3, M4, M6, M7)
    for dom in lodo_domains:
        m_d = (df_elig["clean_domain"] == dom).values
        for mid in ["M1_network_size", "M3_nine_structural", "M4_consensus_regions", "M6_structural_plus_regions", "M7_mechanistic_curvature"]:
            ev_d = eval_metrics(y_elig[m_d], lodo_preds[mid][m_d])
            results.append({
                "protocol": "strict_lodo_per_domain",
                "model_id": mid,
                "model_label": dict(models)[mid],
                "detail": dom,
                **ev_d,
            })

    out_df = pd.DataFrame(results)
    out_path = data_dir / "atlas_region_dynamical_prediction.csv"
    out_df.to_csv(out_path, index=False)

    # Update manifest
    man_path = data_dir / "atlas_geometry_manifest.json"
    if man_path.exists():
        man = json.loads(man_path.read_text(encoding="utf-8"))
        man["dynamics_summary"] = {
            "n_eligible_families": int(len(elig_idx)),
            "n_lodo_domains": int(len(lodo_domains)),
            "lodo_domains": lodo_domains,
            "strict_oos_5fold": out_df[out_df["protocol"] == "strict_oos_5fold_refit"][
                ["model_id", "pearson_r", "spearman_rho", "mae", "rmse", "r2", "sign_accuracy"]
            ].to_dict(orient="records"),
            "strict_lodo": out_df[out_df["protocol"] == "strict_lodo_refit"][
                ["model_id", "pearson_r", "spearman_rho", "mae", "rmse", "r2", "sign_accuracy"]
            ].to_dict(orient="records"),
        }
        man.setdefault("output_sha256", {})
        man["output_sha256"]["data/atlas_region_dynamical_prediction.csv"] = sha256_file(out_path)
        man_path.write_text(json.dumps(man, indent=2), encoding="utf-8")

    print(f"\n=== Dynamical Prediction Summary ({time.time() - t0:.1f}s) ===")
    for proto in ["strict_oos_5fold_refit", "strict_lodo_refit", "zero_parameter"]:
        print(f"\n--- {proto} ---")
        sub = out_df[out_df["protocol"] == proto]
        print(sub[["model_id", "n", "pearson_r", "spearman_rho", "mae", "rmse", "r2", "sign_accuracy"]].to_string(index=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
