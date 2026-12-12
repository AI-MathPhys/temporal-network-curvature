#!/usr/bin/env python3
"""Atlas-381 Programme — Stage 1: Full-Cohort Eligibility, Frozen UMAP & Provenance Audit.

Freezes the exact 381-network structural Atlas cohort (mirror-deduplicated, harmonized
zero-NaN structural descriptors spanning 169 canonical families; Figure 1d / Population C
of the matched-grid validation) with deterministic UMAP coordinates, consensus Leiden
region assignments (K=9 primary best-ARI & K=8 continuity), and complete raw-shard
provenance and eligibility diagnostics for every downstream dynamical experiment.

Mutually exclusive 5-category status taxonomy per experiment:
  - ``eligible`` (updated to ``evaluated`` after each experiment completes)
  - ``statistically_ineligible`` (e.g., invalid/non-positive mu, insufficient nodes/events,
    insufficient temporal span for requested horizon, or zero recurring groups)
  - ``incompatible_event_representation`` (e.g., coarse static/snapshot frames with too few
    distinct timestamps or unresolvable continuous inter-event scale)
  - ``unavailable_data`` (raw temporal event stream missing on disk)
  - ``computationally_unresolved`` (wall-clock / memory budget exceeded during execution)

Outputs:
    data/atlas381_eligibility.csv
    data/atlas381_eligibility_summary.json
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
from scipy.cluster.hierarchy import fcluster
from sklearn.preprocessing import StandardScaler
import umap

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "atlas_toolkit"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from exp_atlas_geometry import (  # noqa: E402
    I_COLS,
    compute_consensus_margins,
    run_consensus_clustering,
)
from exp_atlas_reconcile_stage2a_characterization import (  # noqa: E402
    load_fast_contiguous_csr,
)
from temporal_curvature.paths import get_paths  # noqa: E402
from temporal_curvature.shards import compute_mu  # noqa: E402

SEED = 20261211
K_GRID = [12, 18, 25, 30]
RES_GRID = [0.8, 1.0, 1.2]
N_SEEDS_CONS = 20
HORIZON_LADDER = [1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0, 200.0]
DEFAULT_MAX_EVENTS = 150_000


def _count_valid_windows(times: np.ndarray, deadline: float, min_events_in_window: int = 12) -> int:
    """Count candidate non-overlapping-stride observation windows [t0, t0 + deadline]."""
    n_ev = len(times)
    if n_ev < min_events_in_window or not np.isfinite(deadline) or deadline <= 0:
        return 0
    t_end = float(times[-1])
    if t_end - float(times[0]) < deadline:
        return 0
    step = max(1, n_ev // 3000)
    # Count distinct candidate starting indices
    cnt = 0
    for i in range(0, n_ev, step):
        t0 = float(times[i])
        if t0 + deadline > t_end:
            break
        hi = int(np.searchsorted(times, t0 + deadline, side="right"))
        if hi - i >= min_events_in_window:
            cnt += 1
    return cnt


def _audit_one_shard(task: dict[str, Any]) -> dict[str, Any]:
    did = task["dataset_id"]
    rel = task["local_npz_relpath"]
    path = Path(task["atlas_dir"]) / rel if rel else None

    out: dict[str, Any] = {
        "dataset_id": did,
        "has_raw_events": False,
        "shard_size_bytes": 0,
        "block_loaded": False,
        "block_load_error": "",
        "block_nodes": 0,
        "block_events": 0,
        "block_incidences": 0,
        "block_distinct_timestamps": 0,
        "block_duration": float("nan"),
        "block_dt_min_pos": float("nan"),
        "block_dt_median_pos": float("nan"),
        "block_frac_tied_events": float("nan"),
        "block_mu": float("nan"),
        "block_span_over_mu": float("nan"),
        "block_mean_arity": float("nan"),
        "block_max_arity": 0,
        "block_frac_dyadic": float("nan"),
        "block_frac_higher_order": float("nan"),
        "native_representation": "unknown",
        "n_unique_groups": 0,
        "n_recurring_groups_ge2": 0,
        "n_recurring_groups_ge3": 0,
        "frac_events_recurring_ge2": float("nan"),
        "n_unique_pairs": 0,
        "n_recurring_pairs_ge2": 0,
    }
    for dm in HORIZON_LADDER:
        out[f"n_cand_win_d{int(dm)}"] = 0

    if path is None or not path.exists():
        out["block_load_error"] = "file_not_found"
        return out

    out["has_raw_events"] = True
    out["shard_size_bytes"] = int(path.stat().st_size)

    try:
        loaded = load_fast_contiguous_csr(path, max_events=DEFAULT_MAX_EVENTS)
    except Exception as exc:
        out["block_load_error"] = f"exception:{type(exc).__name__}"
        return out

    if loaded is None:
        out["block_load_error"] = "loader_returned_none"
        return out

    t = np.asarray(loaded["time"], dtype=np.float64)
    ptr = np.asarray(loaded["ptr"], dtype=np.int64)
    flat = np.asarray(loaded["flat"], dtype=np.int64)
    n_nodes = int(loaded["n"])
    n_ev = int(len(t))
    if n_ev < 2 or n_nodes < 2:
        out["block_load_error"] = "too_small_block"
        return out

    out["block_loaded"] = True
    out["block_nodes"] = n_nodes
    out["block_events"] = n_ev
    out["block_incidences"] = int(len(flat))

    # Timestamp structure & ties
    uniq_t = np.unique(t)
    n_uniq_t = int(len(uniq_t))
    out["block_distinct_timestamps"] = n_uniq_t
    dur = float(t[-1] - t[0])
    out["block_duration"] = dur
    if n_uniq_t >= 2:
        dt_u = np.diff(uniq_t)
        pos_dt = dt_u[dt_u > 0]
        if len(pos_dt) > 0:
            out["block_dt_min_pos"] = float(np.min(pos_dt))
            out["block_dt_median_pos"] = float(np.median(pos_dt))
    # Fraction of events sharing a timestamp with >= 1 other event
    diffs_all = np.diff(t)
    is_tied = np.zeros(n_ev, dtype=bool)
    eq = diffs_all == 0.0
    is_tied[:-1] |= eq
    is_tied[1:] |= eq
    out["block_frac_tied_events"] = float(np.mean(is_tied))

    # Native arity
    sizes = np.diff(ptr)
    out["block_mean_arity"] = float(np.mean(sizes))
    out["block_max_arity"] = int(np.max(sizes))
    frac_dyad = float(np.mean(sizes == 2))
    frac_ho = float(np.mean(sizes >= 3))
    out["block_frac_dyadic"] = frac_dyad
    out["block_frac_higher_order"] = frac_ho
    out["native_representation"] = "native_higher_order" if frac_ho > 0.01 else "native_dyadic"

    # Characteristic inter-event time mu
    mu = float(compute_mu(t, ptr, flat))
    out["block_mu"] = mu
    if np.isfinite(mu) and mu > 0:
        out["block_span_over_mu"] = dur / mu
        for dm in HORIZON_LADDER:
            # Need window of length dm * mu with >= 12 events (matches spreading protocol)
            out[f"n_cand_win_d{int(dm)}"] = _count_valid_windows(t, dm * mu, min_events_in_window=12)

    # Recurring groups & pairs audit (fast Counter on contiguous block)
    grp_counts: collections.Counter[tuple[int, ...]] = collections.Counter()
    pair_counts: collections.Counter[tuple[int, int]] = collections.Counter()
    for e in range(n_ev):
        a = int(ptr[e])
        b = int(ptr[e + 1])
        sz = b - a
        if sz == 2:
            u, v = int(flat[a]), int(flat[a + 1])
            if u != v:
                g = (u, v) if u < v else (v, u)
                grp_counts[g] += 1
                pair_counts[g] += 1
        elif sz > 2:
            g = tuple(sorted(set(int(x) for x in flat[a:b])))
            if len(g) >= 2:
                grp_counts[g] += 1
                # Avoid O(k^2) blowup on gigantic hyperedges for pair counting
                if len(g) <= 64:
                    lg = len(g)
                    for i1 in range(lg):
                        u1 = g[i1]
                        for i2 in range(i1 + 1, lg):
                            pair_counts[(u1, g[i2])] += 1

    out["n_unique_groups"] = int(len(grp_counts))
    rec2 = sum(1 for c in grp_counts.values() if c >= 2)
    rec3 = sum(1 for c in grp_counts.values() if c >= 3)
    ev_rec2 = sum(c for c in grp_counts.values() if c >= 2)
    out["n_recurring_groups_ge2"] = int(rec2)
    out["n_recurring_groups_ge3"] = int(rec3)
    out["frac_events_recurring_ge2"] = float(ev_rec2 / max(1, sum(grp_counts.values())))
    out["n_unique_pairs"] = int(len(pair_counts))
    out["n_recurring_pairs_ge2"] = int(sum(1 for c in pair_counts.values() if c >= 2))
    return out


def _classify_eligibility(row: pd.Series) -> dict[str, Any]:
    """Assign 5-category status & explicit exclusion reason for every experiment."""
    has_raw = bool(row["has_raw_events"])
    loaded = bool(row["block_loaded"])
    n_nodes = int(row["block_nodes"])
    n_ev = int(row["block_events"])
    n_uniq_t = int(row["block_distinct_timestamps"])
    mu = float(row["block_mu"])
    span_mu = float(row["block_span_over_mu"]) if np.isfinite(row["block_span_over_mu"]) else 0.0
    max_arity = int(row["block_max_arity"])

    # Helper for spreading/multiplicity eligibility at a given horizon
    def _check_dyn(dm: int, min_nodes: int = 8, min_events: int = 200, min_win: int = 4) -> tuple[str, str]:
        if not has_raw:
            return "unavailable_data", "raw_npz_missing"
        if not loaded:
            return "computationally_unresolved", f"shard_load_failed:{row['block_load_error']}"
        if n_uniq_t < 10 or (str(row["event_class"]) == "snapshot" and n_uniq_t < 50):
            return "incompatible_event_representation", f"too_few_distinct_timestamps:{n_uniq_t}"
        if not (np.isfinite(mu) and mu > 0):
            return "incompatible_event_representation", "nonpositive_or_nan_mu"
        if n_nodes < min_nodes:
            return "statistically_ineligible", f"too_few_nodes:{n_nodes}<{min_nodes}"
        if n_ev < min_events:
            return "statistically_ineligible", f"too_few_events:{n_ev}<{min_events}"
        if span_mu < float(dm) * 1.05:
            return "statistically_ineligible", f"span_lt_horizon:{span_mu:.2f}<{dm}"
        n_win = int(row[f"n_cand_win_d{dm}"])
        if n_win < min_win:
            return "statistically_ineligible", f"too_few_valid_windows_d{dm}:{n_win}<{min_win}"
        return "eligible", "ok"

    st_sp10, rs_sp10 = _check_dyn(10)
    st_sp1, rs_sp1 = _check_dyn(1)
    st_sp100, rs_sp100 = _check_dyn(100)
    st_sp200, rs_sp200 = _check_dyn(200)

    # Check how many horizons out of 8 are eligible
    horizons_elig = []
    for dm in HORIZON_LADDER:
        s_h, _ = _check_dyn(int(dm))
        if s_h == "eligible":
            horizons_elig.append(int(dm))
    n_horizons_elig = len(horizons_elig)
    if n_horizons_elig >= 4:
        st_8h, rs_8h = "eligible", f"eligible_{n_horizons_elig}_of_8_horizons"
    elif st_sp10 != "eligible":
        st_8h, rs_8h = st_sp10, rs_sp10
    else:
        st_8h, rs_8h = "statistically_ineligible", f"only_{n_horizons_elig}_horizons_supported"

    # Group propensity pre-eligibility
    if not has_raw:
        st_gp, rs_gp = "unavailable_data", "raw_npz_missing"
    elif not loaded:
        st_gp, rs_gp = "computationally_unresolved", f"shard_load_failed:{row['block_load_error']}"
    elif n_ev < 300:
        st_gp, rs_gp = "statistically_ineligible", f"too_few_events:{n_ev}<300"
    elif n_uniq_t < 20:
        st_gp, rs_gp = "incompatible_event_representation", f"too_few_distinct_timestamps:{n_uniq_t}"
    elif int(row["n_recurring_groups_ge3"]) < 2:
        st_gp, rs_gp = "statistically_ineligible", f"fewer_than_2_recurring_groups_ge3:{int(row['n_recurring_groups_ge3'])}"
    else:
        st_gp, rs_gp = "eligible", "ok"

    # Observation robustness eligibility
    if not has_raw:
        st_obs, rs_obs = "unavailable_data", "raw_npz_missing"
    elif not loaded:
        st_obs, rs_obs = "computationally_unresolved", f"shard_load_failed:{row['block_load_error']}"
    elif not (np.isfinite(mu) and mu > 0) or n_uniq_t < 10:
        st_obs, rs_obs = "incompatible_event_representation", "invalid_mu_or_timestamps"
    elif n_ev < 400 or n_nodes < 8:
        st_obs, rs_obs = "statistically_ineligible", f"small_stream_n{n_nodes}_e{n_ev}"
    else:
        st_obs, rs_obs = "eligible", "ok"

    # Spreading pairwise-clique vs native higher-order flag
    ho_flag = str(row["native_representation"]) == "native_higher_order"
    large_he_flag = max_arity > 256

    return {
        "elig_spreading_d10": st_sp10,
        "reason_spreading_d10": rs_sp10,
        "elig_multiplicity_d10": st_sp10,
        "reason_multiplicity_d10": rs_sp10,
        "elig_certified_d10": st_sp10,
        "reason_certified_d10": rs_sp10,
        "elig_spreading_d1": st_sp1,
        "elig_spreading_d100": st_sp100,
        "elig_spreading_d200": st_sp200,
        "n_horizons_eligible": n_horizons_elig,
        "eligible_all_8_horizons": bool(n_horizons_elig == 8),
        "elig_crossovers_8h": st_8h,
        "reason_crossovers_8h": rs_8h,
        "elig_group_propensity": st_gp,
        "reason_group_propensity": rs_gp,
        "elig_observation_robustness": st_obs,
        "reason_observation_robustness": rs_obs,
        "requires_higher_order_separation": ho_flag,
        "has_large_hyperedge_gt256": large_he_flag,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Atlas-381 Stage 1: Freeze 381 Cohort & Eligibility Audit.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--workers", type=int, default=32)
    args = parser.parse_args()

    t0 = time.time()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"

    # 1. Load exact 381-network Population C cohort (Figure 1d)
    mir = pd.read_csv(data_dir / "val1_mirror_dedup_characterization.csv")
    cat = pd.read_csv(data_dir / "atlas_definitive_catalogue.csv")

    mir_ok = mir[(mir["char_status"] == "ok") & mir[I_COLS].notna().all(axis=1)].copy()
    pop_c = mir_ok[(mir_ok["nodes"] >= 5) & (mir_ok["events"] >= 100)].copy().reset_index(drop=True)
    assert len(pop_c) == 381, f"Expected exact 381 networks, got {len(pop_c)}"
    assert pop_c["canonical_family_id"].nunique() == 169, (
        f"Expected 169 canonical families, got {pop_c['canonical_family_id'].nunique()}"
    )

    # 2. Deterministically compute & freeze Figure 1d UMAP coordinates & consensus Leiden regions (K=9 & K=8)
    print(f"[Stage 1] Computing deterministic UMAP & consensus Leiden regions for {len(pop_c)} networks...", flush=True)
    X_raw = pop_c[I_COLS].astype(float).to_numpy()
    X_std = StandardScaler().fit_transform(X_raw)

    C, Z, _, _ = run_consensus_clustering(
        X_std,
        ks=K_GRID,
        resolutions=RES_GRID,
        n_seeds=N_SEEDS_CONS,
        base_seed=SEED,
        graph_type="umap_fuzzy",
        algorithm="leiden",
    )
    lbl_k9 = fcluster(Z, t=9, criterion="maxclust")
    lbl_k8 = fcluster(Z, t=8, criterion="maxclust")
    mar_k9 = compute_consensus_margins(C, lbl_k9)
    mar_k8 = compute_consensus_margins(C, lbl_k8)

    reducer = umap.UMAP(
        n_components=2,
        n_neighbors=25,
        min_dist=0.10,
        metric="euclidean",
        init="spectral",
        random_state=2026,
        n_jobs=1,
    )
    emb = reducer.fit_transform(X_std)

    pop_c["umap_x"] = emb[:, 0].astype(float)
    pop_c["umap_y"] = emb[:, 1].astype(float)
    pop_c["region_k9"] = lbl_k9.astype(int)
    pop_c["region_k9_margin"] = mar_k9.astype(float)
    pop_c["region_k8"] = lbl_k8.astype(int)
    pop_c["region_k8_margin"] = mar_k8.astype(float)

    # Save consensus matrix and exact frozen UMAP coordinates for downstream reuse
    np.savez_compressed(
        data_dir / "atlas381_frozen_geometry.npz",
        dataset_id=pop_c["dataset_id"].astype(str).to_numpy(),
        canonical_family_id=pop_c["canonical_family_id"].astype(str).to_numpy(),
        X_std=X_std,
        umap_xy=emb,
        consensus_C=C,
        region_k9=lbl_k9,
        region_k8=lbl_k8,
    )

    # 3. Merge catalogue provenance & legacy benchmark membership
    cat_cols = [
        "dataset_id",
        "title",
        "repository",
        "license_spdx",
        "redistribution_tier",
        "subdomain",
        "event_class",
        "export_content",
        "representation_type",
        "is_primary_family_rep",
        "is_composite_bundle",
        "has_local_npz",
        "local_npz_relpath",
        "verified_events",
        "verified_nodes",
        "verified_k_max",
        "verified_k_ge3_frac",
        "verified_span",
    ]
    df = pop_c.merge(cat[cat_cols].drop_duplicates("dataset_id"), on="dataset_id", how="left")

    # Verified legacy dataset_id & canonical_family_id reconciliation
    cat_fmap = cat[["dataset_id", "canonical_family_id"]].drop_duplicates("dataset_id")
    legacy_specs = {
        "in_legacy_165_short": "two_step_exact_dmp_collapse.csv",
        "in_legacy_76_long": "atlas_contagion_76_long.csv",
        "in_legacy_113_crossover": "horizon_crossover_failure_audit.csv",
        "in_legacy_165_ordering": "multiplicity_ordering_dominance.csv",
        "in_legacy_certified_241": "certified_bounds_atlas.csv",
    }
    legacy_short_fams: set[str] = set()
    for col, fname in legacy_specs.items():
        fpath = data_dir / fname
        if fpath.exists():
            ldf = pd.read_csv(fpath)
            if fname == "two_step_exact_dmp_collapse.csv" and "deadline_mult" in ldf.columns:
                ldf = ldf[ldf["deadline_mult"] == 10.0]
            dids = set(ldf["dataset_id"].astype(str))
            df[col] = df["dataset_id"].astype(str).isin(dids)
            if col == "in_legacy_165_short":
                legacy_short_fams = set(
                    ldf[["dataset_id"]].merge(cat_fmap, on="dataset_id", how="left")["canonical_family_id"].dropna().astype(str)
                )
        else:
            df[col] = False

    # Cohort partition for Task 8 freeze-and-test generalization audit
    def _cohort_split(r: pd.Series) -> str:
        if bool(r["in_legacy_165_short"]):
            return "legacy_benchmark_76"
        if str(r["canonical_family_id"]) in legacy_short_fams:
            return "new_obs_of_legacy_family"
        return "brand_new_canonical_family"

    df["legacy_vs_new_stratum"] = df.apply(_cohort_split, axis=1)

    # Deterministic primary representative within the 381 cohort per canonical family
    # (uses catalogue is_primary_family_rep first, then largest verified_events, then dataset_id)
    df = df.sort_values(
        ["canonical_family_id", "is_primary_family_rep", "primary_events_full", "dataset_id"],
        ascending=[True, False, False, True],
    ).reset_index(drop=True)
    first_idx = df.groupby("canonical_family_id", sort=False).head(1).index
    df["is_cohort_canonical_rep"] = df.index.isin(first_idx)
    assert int(df["is_cohort_canonical_rep"].sum()) == 169
    # Restore canonical deterministic dataset_id order matching frozen geometry
    df = df.set_index("dataset_id").loc[pop_c["dataset_id"]].reset_index()

    # 4. Raw-shard provenance & eligibility audit in parallel (spawn context!)
    print(f"[Stage 1] Auditing all {len(df)} local .npz shards across {args.workers} workers...", flush=True)
    tasks = [
        {
            "dataset_id": str(r["dataset_id"]),
            "local_npz_relpath": str(r["local_npz_relpath"]) if pd.notna(r["local_npz_relpath"]) else "",
            "atlas_dir": str(atlas_dir),
        }
        for _, r in df.iterrows()
    ]
    ctx = mp.get_context("spawn")
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        audit_rows = list(ex.map(_audit_one_shard, tasks))
    adf = pd.DataFrame(audit_rows)

    merged = df.merge(adf, on="dataset_id", how="left")
    elig_dicts = merged.apply(_classify_eligibility, axis=1).tolist()
    edf = pd.DataFrame(elig_dicts)
    final = pd.concat([merged, edf], axis=1)

    # Save machine-readable 381-row eligibility matrix
    out_csv = data_dir / "atlas381_eligibility.csv"
    final.to_csv(out_csv, index=False)

    # Build concise summary JSON (network & canonical-family level, by domain & structural region)
    def _status_summary(col: str) -> dict[str, Any]:
        net_vc = {str(k): int(v) for k, v in final[col].value_counts().items()}
        elig_df = final[final[col] == "eligible"]
        fam_elig = int(elig_df["canonical_family_id"].nunique())
        by_dom = {
            str(dom): {
                "networks_total": int(len(g)),
                "networks_eligible": int((g[col] == "eligible").sum()),
                "families_total": int(g["canonical_family_id"].nunique()),
                "families_eligible": int(g.loc[g[col] == "eligible", "canonical_family_id"].nunique()),
            }
            for dom, g in final.groupby("canonical_domain", sort=True)
        }
        by_reg = {
            f"R{int(reg)}": {
                "networks_total": int(len(g)),
                "networks_eligible": int((g[col] == "eligible").sum()),
                "families_total": int(g["canonical_family_id"].nunique()),
                "families_eligible": int(g.loc[g[col] == "eligible", "canonical_family_id"].nunique()),
            }
            for reg, g in final.groupby("region_k9", sort=True)
        }
        return {
            "network_status_counts": net_vc,
            "networks_eligible": int(len(elig_df)),
            "canonical_families_eligible": fam_elig,
            "by_domain": by_dom,
            "by_region_k9": by_reg,
        }

    summary = {
        "n_networks": int(len(final)),
        "n_canonical_families": int(final["canonical_family_id"].nunique()),
        "n_mirror_dedup_families": int(final["mirror_dedup_family_id"].nunique()),
        "seed_geometry": SEED,
        "umap_params": {"n_neighbors": 25, "min_dist": 0.10, "metric": "euclidean", "init": "spectral", "random_state": 2026},
        "legacy_vs_new_counts": {str(k): int(v) for k, v in final["legacy_vs_new_stratum"].value_counts().items()},
        "legacy_vs_new_families": {
            str(k): int(g["canonical_family_id"].nunique())
            for k, g in final.groupby("legacy_vs_new_stratum")
        },
        "native_representation_counts": {str(k): int(v) for k, v in final["native_representation"].value_counts().items()},
        "max_block_arity_distribution": {
            "median": float(final["block_max_arity"].median()),
            "p95": float(final["block_max_arity"].quantile(0.95)),
            "max": int(final["block_max_arity"].max()),
            "n_gt_64": int((final["block_max_arity"] > 64).sum()),
            "n_gt_256": int((final["block_max_arity"] > 256).sum()),
        },
        "experiments": {
            "spreading_d10": _status_summary("elig_spreading_d10"),
            "multiplicity_d10": _status_summary("elig_multiplicity_d10"),
            "certified_d10": _status_summary("elig_certified_d10"),
            "crossovers_8h": _status_summary("elig_crossovers_8h"),
            "balanced_all_8_horizons": {
                "networks_eligible": int(final["eligible_all_8_horizons"].sum()),
                "canonical_families_eligible": int(final.loc[final["eligible_all_8_horizons"], "canonical_family_id"].nunique()),
            },
            "group_propensity": _status_summary("elig_group_propensity"),
            "observation_robustness": _status_summary("elig_observation_robustness"),
        },
        "elapsed_sec": round(time.time() - t0, 2),
    }
    with open(data_dir / "atlas381_eligibility_summary.json", "w") as f:
        json.dump(summary, f, indent=2)

    print(f"\n[Stage 1] DONE in {time.time() - t0:.1f}s! Summary:", flush=True)
    print(f"  Cohort: {summary['n_networks']} networks, {summary['n_canonical_families']} canonical families")
    print(f"  Legacy vs New: {summary['legacy_vs_new_counts']} (families: {summary['legacy_vs_new_families']})")
    print(f"  Native representation: {summary['native_representation_counts']}")
    print(f"  Max arity stats: {summary['max_block_arity_distribution']}")
    for exp_k, exp_v in summary["experiments"].items():
        if "network_status_counts" in exp_v:
            print(f"  {exp_k:25s}: {exp_v['networks_eligible']}/381 nets ({exp_v['canonical_families_eligible']}/169 fam) | {exp_v['network_status_counts']}")
        else:
            print(f"  {exp_k:25s}: {exp_v['networks_eligible']}/381 nets ({exp_v['canonical_families_eligible']}/169 fam)")


if __name__ == "__main__":
    main()
