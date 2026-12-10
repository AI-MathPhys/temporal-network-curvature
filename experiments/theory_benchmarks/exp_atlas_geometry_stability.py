#!/usr/bin/env python3
"""200-subsample full-refit stability & per-region Jaccard audit for Atlas geometry.

Within EVERY 80% subsample (200 draws), this script refits:
  1. Representation preprocessing (median imputation + z-score / log / spline size residuals),
  2. UMAP fuzzy neighbourhood graphs across k in {20, 30, 40},
  3. Weighted Leiden community detection across resolutions {0.8, 1.0, 1.2} and seeds,
  4. Average-linkage consensus cuts for K in {4..12}.

Also evaluates historical Ward Euclidean baseline under identical 200 subsamples.

Reads:
    configs/atlas_geometry.json
    data/atlas_structural_descriptors.csv
    data/atlas_embedding_consensus.csv
    data/atlas_clustering_sensitivity.csv
    data/atlas_region_summary.csv
    data/atlas_geometry_manifest.json

Writes / Updates:
    data/atlas_region_stability.csv
    data/atlas_clustering_sensitivity.csv (adds 200-subsample ARI & Jaccard columns)
    data/atlas_region_summary.csv (adds per-region 200-subsample Jaccard stability)
    data/atlas_geometry_manifest.json
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import multiprocessing
import os
import sys
import time
from pathlib import Path
from typing import Any

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMBA_NUM_THREADS", "1")

import numpy as np
import pandas as pd
from scipy.cluster.hierarchy import fcluster, linkage
from scipy.optimize import linear_sum_assignment
from sklearn.metrics import adjusted_rand_score

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exp_atlas_geometry import (
    DEFAULT_CFG,
    REPO_ROOT,
    build_representation,
    run_consensus_clustering,
    sha256_file,
)


def hungarian_region_jaccards(
    full_labels_sub: np.ndarray,
    sub_labels: np.ndarray,
    full_region_ids: list[int],
) -> dict[int, float]:
    """Compute best-matched per-region Jaccard stability via linear sum assignment."""
    sub_ids = sorted(np.unique(sub_labels).tolist())
    n_f = len(full_region_ids)
    n_s = len(sub_ids)
    J = np.zeros((n_f, n_s), dtype=np.float64)
    for i, fid in enumerate(full_region_ids):
        mf = full_labels_sub == fid
        for j, sid in enumerate(sub_ids):
            ms = sub_labels == sid
            inter = int(np.sum(mf & ms))
            union = int(np.sum(mf | ms))
            J[i, j] = (inter / union) if union > 0 else 0.0
    row_ind, col_ind = linear_sum_assignment(-J)
    out = {fid: 0.0 for fid in full_region_ids}
    for r, c in zip(row_ind, col_ind):
        out[full_region_ids[r]] = float(J[r, c])
    return out


# Globals initialized in worker processes via initializer
_G_DF: pd.DataFrame | None = None
_G_KS: list[int] = [20, 30, 40]
_G_RES: list[float] = [0.8, 1.0, 1.2]
_G_SEEDS: int = 10
_G_KGRID: list[int] = list(range(4, 13))
_G_FULL_LBLS: dict[str, dict[int, np.ndarray]] = {}
_G_PRIM_K: int = 9
_G_PRIM_REP: str = "A_original"


def _init_worker(df_dict, ks, res, n_seeds, k_grid, full_lbls, prim_rep, prim_k):
    global _G_DF, _G_KS, _G_RES, _G_SEEDS, _G_KGRID, _G_FULL_LBLS, _G_PRIM_REP, _G_PRIM_K
    _G_DF = pd.DataFrame(df_dict)
    _G_KS = ks
    _G_RES = res
    _G_SEEDS = n_seeds
    _G_KGRID = k_grid
    _G_FULL_LBLS = full_lbls
    _G_PRIM_REP = prim_rep
    _G_PRIM_K = prim_k


def _run_one_subsample(args: tuple[int, np.ndarray, list[str]]) -> dict[str, Any]:
    b, idx, rep_list = args
    assert _G_DF is not None
    sub_df = _G_DF.iloc[idx].reset_index(drop=True)
    res_ari: dict[tuple[str, str, int], float] = {}
    prim_jacc: dict[int, float] = {}
    jacc_by_rep_k: dict[tuple[str, str, int], tuple[float, float]] = {}

    for rname in rep_list:
        X_sub, _ = build_representation(sub_df, rname)
        _, Z_sub, _, _ = run_consensus_clustering(
            X_sub, ks=_G_KS, resolutions=_G_RES, n_seeds=_G_SEEDS,
            base_seed=20261210 + b * 31, graph_type="umap_fuzzy", algorithm="leiden",
        )
        for K in _G_KGRID:
            l_sub = fcluster(Z_sub, t=K, criterion="maxclust")
            l_full_sub = _G_FULL_LBLS[f"{rname}::leiden"][K][idx]
            ari = float(adjusted_rand_score(l_full_sub, l_sub))
            res_ari[(rname, "umap_fuzzy_leiden_consensus", K)] = ari
            fids = sorted(np.unique(_G_FULL_LBLS[f"{rname}::leiden"][K]).tolist())
            jmap = hungarian_region_jaccards(l_full_sub, l_sub, fids)
            jvals = list(jmap.values())
            jacc_by_rep_k[(rname, "umap_fuzzy_leiden_consensus", K)] = (float(np.mean(jvals)), float(np.min(jvals)))
            if rname == _G_PRIM_REP and K == _G_PRIM_K:
                prim_jacc = jmap

        # Also evaluate Ward Euclidean baseline on primary representation
        if rname == _G_PRIM_REP:
            Z_w = linkage(X_sub, method="ward")
            for K in _G_KGRID:
                l_w = fcluster(Z_w, t=K, criterion="maxclust")
                l_full_w = _G_FULL_LBLS[f"{rname}::ward"][K][idx]
                ari_w = float(adjusted_rand_score(l_full_w, l_w))
                res_ari[(rname, "ward_euclidean_baseline", K)] = ari_w
                fids_w = sorted(np.unique(_G_FULL_LBLS[f"{rname}::ward"][K]).tolist())
                jmap_w = hungarian_region_jaccards(l_full_w, l_w, fids_w)
                jvals_w = list(jmap_w.values())
                jacc_by_rep_k[(rname, "ward_euclidean_baseline", K)] = (float(np.mean(jvals_w)), float(np.min(jvals_w)))

    return {"b": b, "ari": res_ari, "jacc": jacc_by_rep_k, "prim_jacc": prim_jacc}


def main() -> int:
    parser = argparse.ArgumentParser(description="200-subsample stability audit for Atlas geometry")
    parser.add_argument("--config", type=Path, default=DEFAULT_CFG)
    parser.add_argument("--data-dir", type=Path, default=REPO_ROOT / "data")
    parser.add_argument("--n-subsamples", type=int, default=None)
    parser.add_argument("--workers", type=int, default=8)
    args = parser.parse_args()

    t0 = time.time()
    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    data_dir = args.data_dir
    scfg = cfg["stability"]
    gcfg = cfg["graph_clustering"]
    n_sub = args.n_subsamples or scfg["n_subsamples"]
    frac = scfg["subsample_fraction"]
    sub_seeds = scfg["subsample_seeds_per_cell"]
    prim_rep = cfg["representations"]["primary"]
    prim_k = gcfg["primary_k_regions"]
    k_grid = gcfg["candidate_k_regions"]

    df = pd.read_csv(data_dir / "atlas_structural_descriptors.csv")
    emb_df = pd.read_csv(data_dir / "atlas_embedding_consensus.csv")
    assert (df["independent_family"].values == emb_df["independent_family"].values).all()

    rep_list = ["A_original", "B_transformed", "C_size_spline"]
    print(f"Building full reference partitions for {rep_list} + Ward baseline...", flush=True)
    full_lbls: dict[str, dict[int, np.ndarray]] = {}
    for rname in rep_list:
        X_full, _ = build_representation(df, rname)
        _, Z_full, _, _ = run_consensus_clustering(
            X_full, ks=gcfg["k_grid"], resolutions=gcfg["resolution_grid"],
            n_seeds=gcfg["n_seeds"], base_seed=gcfg["base_seed"],
            graph_type="umap_fuzzy", algorithm="leiden",
        )
        full_lbls[f"{rname}::leiden"] = {}
        for K in k_grid:
            if rname == prim_rep and K == prim_k:
                full_lbls[f"{rname}::leiden"][K] = emb_df["region_id"].values.astype(int)
            else:
                full_lbls[f"{rname}::leiden"][K] = fcluster(Z_full, t=K, criterion="maxclust")
        if rname == prim_rep:
            Z_w = linkage(X_full, method="ward")
            full_lbls[f"{rname}::ward"] = {K: fcluster(Z_w, t=K, criterion="maxclust") for K in k_grid}

    rng = np.random.default_rng(scfg["base_seed"])
    n_total = len(df)
    m_sub = int(round(frac * n_total))
    tasks = [(b, np.sort(rng.choice(n_total, size=m_sub, replace=False)), rep_list) for b in range(n_sub)]

    print(f"Running {n_sub} full-refit {int(frac*100)}% subsamples across {args.workers} workers...", flush=True)
    df_cols_needed = [
        "independent_family", "nodes",
        "I1_macro_modulation", "I2_participation_entropy", "I3_active_core_ratio",
        "I4_hub_dominance", "I5_tie_recurrence", "I6_neighborhood_breadth",
        "I7_partner_heterogeneity", "I8_native_log_arity", "I9_native_order_entropy",
    ]
    df_dict = df[df_cols_needed].to_dict(orient="list")

    ari_accum: dict[tuple[str, str, int], list[float]] = {}
    jmean_accum: dict[tuple[str, str, int], list[float]] = {}
    jmin_accum: dict[tuple[str, str, int], list[float]] = {}
    prim_jacc_accum: dict[int, list[float]] = {r: [] for r in range(1, prim_k + 1)}

    done = 0
    ctx = multiprocessing.get_context("spawn")
    with concurrent.futures.ProcessPoolExecutor(
        max_workers=args.workers,
        mp_context=ctx,
        initializer=_init_worker,
        initargs=(df_dict, gcfg["k_grid"], gcfg["resolution_grid"], sub_seeds, k_grid, full_lbls, prim_rep, prim_k),
    ) as ex:
        for out in ex.map(_run_one_subsample, tasks, chunksize=4):
            for key, val in out["ari"].items():
                ari_accum.setdefault(key, []).append(val)
            for key, (jm, jmn) in out["jacc"].items():
                jmean_accum.setdefault(key, []).append(jm)
                jmin_accum.setdefault(key, []).append(jmn)
            for r, jv in out["prim_jacc"].items():
                prim_jacc_accum[r].append(jv)
            done += 1
            if done % 40 == 0 or done == n_sub:
                print(f"  completed {done}/{n_sub} subsamples ({time.time() - t0:.1f}s)", flush=True)

    # Update atlas_clustering_sensitivity.csv with exact 200-subsample metrics
    sens_path = data_dir / "atlas_clustering_sensitivity.csv"
    sens_df = pd.read_csv(sens_path)
    for col in ["subsample_ari_mean", "subsample_ari_sd", "subsample_ari_q10", "subsample_ari_q90",
                "subsample_jaccard_mean", "subsample_jaccard_min_mean"]:
        if col not in sens_df.columns:
            sens_df[col] = np.nan

    for idx_row, row in sens_df.iterrows():
        key = (str(row["representation"]), str(row["method"]), int(row["k_regions"]))
        if key in ari_accum:
            arr = np.asarray(ari_accum[key], dtype=np.float64)
            sens_df.at[idx_row, "subsample_ari_mean"] = float(arr.mean())
            sens_df.at[idx_row, "subsample_ari_sd"] = float(arr.std())
            sens_df.at[idx_row, "subsample_ari_q10"] = float(np.quantile(arr, 0.10))
            sens_df.at[idx_row, "subsample_ari_q90"] = float(np.quantile(arr, 0.90))
            sens_df.at[idx_row, "subsample_jaccard_mean"] = float(np.mean(jmean_accum[key]))
            sens_df.at[idx_row, "subsample_jaccard_min_mean"] = float(np.mean(jmin_accum[key]))
    sens_df.to_csv(sens_path, index=False)

    # Export per-region stability & ambiguity table (atlas_region_stability.csv)
    reg_sum_path = data_dir / "atlas_region_summary.csv"
    reg_sum = pd.read_csv(reg_sum_path)
    stab_rows: list[dict[str, Any]] = []
    for _, rrow in reg_sum.iterrows():
        rid = int(rrow["region_id"])
        jarr = np.asarray(prim_jacc_accum[rid], dtype=np.float64)
        sub_e = emb_df[emb_df["region_id"] == rid]
        margs = sub_e["consensus_margin"].values
        stab_rows.append({
            "region_id": rid,
            "region_name": rrow["region_name"],
            "n_systems": int(rrow["n_systems"]),
            "n_subsamples": n_sub,
            "jaccard_mean": float(jarr.mean()),
            "jaccard_sd": float(jarr.std()),
            "jaccard_median": float(np.median(jarr)),
            "jaccard_q10": float(np.quantile(jarr, 0.10)),
            "jaccard_q90": float(np.quantile(jarr, 0.90)),
            "jaccard_frac_ge_075": float(np.mean(jarr >= 0.75)),
            "conductance_k30": float(rrow["conductance_k30"]),
            "margin_mean": float(np.mean(margs)),
            "margin_median": float(np.median(margs)),
            "margin_q10": float(np.quantile(margs, 0.10)),
            "frac_uncertain_lt025": float(np.mean(margs < 0.25)),
            "frac_borderline_lt040": float(np.mean(margs < 0.40)),
            "n_uncertain_lt025": int(np.sum(margs < 0.25)),
            "frac_missing_any": float(sub_e["missing_any"].mean()),
        })
    stab_df = pd.DataFrame(stab_rows)
    stab_df.to_csv(data_dir / "atlas_region_stability.csv", index=False)

    # Merge key Jaccard stability columns into atlas_region_summary.csv
    for col in ["jaccard_mean", "jaccard_sd", "jaccard_median", "jaccard_frac_ge_075"]:
        reg_sum[col] = stab_df[col].values
    reg_sum.to_csv(reg_sum_path, index=False)

    # Update manifest
    man_path = data_dir / "atlas_geometry_manifest.json"
    if man_path.exists():
        man = json.loads(man_path.read_text(encoding="utf-8"))
        prim_arr = np.asarray(ari_accum[(prim_rep, "umap_fuzzy_leiden_consensus", prim_k)])
        ward5_arr = np.asarray(ari_accum[(prim_rep, "ward_euclidean_baseline", 5)])
        man["stability_summary"] = {
            "n_subsamples": n_sub,
            "subsample_fraction": frac,
            "elapsed_seconds": round(time.time() - t0, 2),
            "primary_subsample_ari_mean": float(prim_arr.mean()),
            "primary_subsample_ari_sd": float(prim_arr.std()),
            "primary_mean_region_jaccard": float(stab_df["jaccard_mean"].mean()),
            "primary_min_region_jaccard": float(stab_df["jaccard_mean"].min()),
            "ward_k5_subsample_ari_mean": float(ward5_arr.mean()),
            "ward_k5_subsample_ari_sd": float(ward5_arr.std()),
        }
        man.setdefault("output_sha256", {})
        for fn in ["atlas_region_stability.csv", "atlas_clustering_sensitivity.csv", "atlas_region_summary.csv"]:
            man["output_sha256"][f"data/{fn}"] = sha256_file(data_dir / fn)
        man_path.write_text(json.dumps(man, indent=2), encoding="utf-8")

    print(f"\n=== 200-Subsample Stability Summary ({time.time() - t0:.1f}s) ===")
    prim_sub = sens_df[(sens_df["representation"] == prim_rep) & (sens_df["method"] == "umap_fuzzy_leiden_consensus")]
    print(prim_sub[["k_regions", "feature_silhouette", "graph_modularity", "umap_silhouette",
                    "median_consensus_margin", "subsample_ari_mean", "subsample_ari_sd",
                    "subsample_jaccard_mean", "min_region_size"]].to_string(index=False))
    print("\nPer-region Jaccard stability (Primary K=9):")
    print(stab_df[["region_id", "region_name", "n_systems", "jaccard_mean", "jaccard_sd",
                   "margin_median", "frac_uncertain_lt025"]].to_string(index=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
