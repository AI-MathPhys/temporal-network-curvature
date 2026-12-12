#!/usr/bin/env python3
"""Atlas-381 Programme — Stage 4: Expanded Atlas-Wide Group Propensity (Section 5).

Executes the exact degree-k homogeneous additive-versus-multiplicative within-order
likelihood comparison (chronological 60/20/20 split, >=6 training timestamps per node,
>=3 training occurrences per candidate, >=2 competing groups per order stratum,
timestamp-balanced scoring, 2,000-rep block-bootstrap CIs) across ALL 381 networks of
the frozen structural Atlas cohort:

  5.1 Predetermined statistical-support expansion (zero peeking at held-out contrasts):
      - Event budget ladder: E_max in {40k, 150k, 400k, 1M}
      - Long-stream contiguous block comparison: early, middle, late, and densest blocks
      - Candidate-group budget sweep: K_max in {500, 2000, 5000, 10000}
  5.2 Dual qualification criteria (both retained with timestamp-balanced & coarse-block CIs):
      - Primary: candidate coverage >= 0.5%, scored events >= 50, distinct timestamps >= 20
      - Strict:  candidate coverage >= 2.0%, scored events >= 100, distinct timestamps >= 50
  5.3 Mechanistic associations (strictly separating statistical likelihood preference from
      causal coupling, and stratifying native dyadic vs. native higher-order systems):
      - Associations with tie recurrence (I5), native cardinality (I8), hub dominance (I4),
        participation heterogeneity (I2, I3, I7), and burstiness (F2).

Outputs:
    data/atlas381_group_propensity.csv
    data/atlas381_group_propensity_sensitivity.csv
    data/atlas381_group_propensity_summary.json
"""
from __future__ import annotations

import argparse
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

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "atlas_toolkit"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from exp_atlas_reconcile_stage2a_characterization import (  # noqa: E402
    load_fast_contiguous_csr,
)
from exp_atlas_wide_group_propensity import (  # noqa: E402
    densest_block_bounds,
    score_dataset_group_propensity,
)
from temporal_curvature.paths import get_paths  # noqa: E402

SEED = 20261212
EVENT_BUDGETS = [40_000, 150_000, 400_000, 1_000_000]
CAND_BUDGETS = [500, 2_000, 5_000, 10_000]
BLOCK_MODES = ["densest", "early", "middle", "late"]


def _load_block_groups(
    path: Path,
    did: str,
    event_class: str,
    max_events: int,
    block_mode: str = "densest",
) -> dict[str, Any]:
    """Load contiguous undecimated event tuples for a predetermined (max_events, block_mode)."""
    size_bytes = path.stat().st_size if path.exists() else 0
    # For giant shards (>200 MB), use streaming contiguous loader
    if size_bytes > 200_000_000:
        loaded = load_fast_contiguous_csr(path, max_events=max_events)
        if loaded is None:
            return {"dataset_id": did, "status": "load_failed", "event_class": event_class, "storage_mode": "streaming"}
        t = np.asarray(loaded["time"], dtype=np.float64)
        ptr = np.asarray(loaded["ptr"], dtype=np.int64)
        flat = np.asarray(loaded["flat"], dtype=np.int64)
        groups = []
        times_l = []
        for e in range(len(t)):
            seg = flat[ptr[e] : ptr[e + 1]]
            if len(seg) == 2:
                u, v = int(seg[0]), int(seg[1])
                if u == v:
                    continue
                g = (u, v) if u < v else (v, u)
            else:
                g = tuple(sorted(set(int(x) for x in seg)))
                if len(g) < 2:
                    continue
            times_l.append(float(t[e]))
            groups.append(g)
        if len(groups) < 300:
            return {"dataset_id": did, "status": "too_few_events", "event_class": event_class, "storage_mode": "streaming", "full_events": len(t)}
        orders = np.fromiter((len(g) for g in groups), dtype=np.int64, count=len(groups))
        return {
            "dataset_id": did,
            "status": "loaded",
            "event_class": event_class,
            "storage_mode": "streaming_csr",
            "full_events": int(len(t)),
            "analysis_events": int(len(groups)),
            "sampling": f"streaming_{block_mode}_{len(groups)}",
            "times": np.asarray(times_l, dtype=np.float64),
            "groups": groups,
            "stream_mean_order": float(orders.mean()),
            "stream_max_order": int(orders.max()),
            "stream_frac_order_ge3": float((orders >= 3).mean()),
        }

    with np.load(path, allow_pickle=False) as z:
        t_raw = np.asarray(z["time"], dtype=np.float64)
        full_n = int(len(t_raw))
        if full_n < 300:
            return {"dataset_id": did, "status": "too_few_events", "event_class": event_class, "storage_mode": "small", "full_events": full_n}
        has_csr = ("event_ptr" in z.files) and (z["event_ptr"].size > 1) and ("src" not in z.files or len(z["src"]) == 0)
        is_sorted = bool(np.all(t_raw[:-1] <= t_raw[1:])) if full_n > 1 else True
        if has_csr:
            storage_mode = "csr_group"
            ep = np.asarray(z["event_ptr"], dtype=np.int64)
            en = np.asarray(z["event_nodes"], dtype=np.int64)
            valid = np.diff(ep) >= 2
        else:
            storage_mode = "dyadic_src_dst"
            src = np.asarray(z["src"], dtype=np.int64)
            dst = np.asarray(z["dst"], dtype=np.int64)
            valid = (src != dst) & (src >= 0) & (dst >= 0)

        if is_sorted:
            v_idx = np.flatnonzero(valid)
        else:
            order = np.argsort(t_raw, kind="stable")
            v_idx = order[valid[order]]

        nv = len(v_idx)
        if nv < 300:
            return {"dataset_id": did, "status": "too_few_events", "event_class": event_class, "storage_mode": storage_mode, "full_events": full_n}

        t_v = t_raw[v_idx]
        if nv <= max_events:
            lo, hi = 0, nv
        elif block_mode == "densest":
            lo, hi = densest_block_bounds(t_v, max_events)
            # Guard against zero-span densest block (e.g. initial static seed graph)
            if float(t_v[hi - 1] - t_v[lo]) <= 0.0:
                first_pos = int(np.searchsorted(t_v, t_v[0], side="right"))
                lo = max(0, min(first_pos - 500, nv - max_events))
                hi = lo + max_events
        elif block_mode == "early":
            lo = 0
            if float(t_v[max_events - 1] - t_v[0]) <= 0.0:
                first_pos = int(np.searchsorted(t_v, t_v[0], side="right"))
                lo = max(0, min(first_pos - 500, nv - max_events))
            hi = lo + max_events
        elif block_mode == "middle":
            lo = max(0, (nv - max_events) // 2)
            hi = lo + max_events
        elif block_mode == "late":
            lo = max(0, nv - max_events)
            hi = nv
        else:
            lo, hi = densest_block_bounds(t_v, max_events)

        sel = v_idx[lo:hi]
        t_sel = t_v[lo:hi]
        if len(np.unique(t_sel)) < 20:
            return {"dataset_id": did, "status": "too_few_distinct_timestamps", "event_class": event_class, "storage_mode": storage_mode, "full_events": full_n}

        if has_csr:
            times_l = []
            groups = []
            for idx in sel:
                seg = en[ep[idx] : ep[idx + 1]]
                if len(seg) == 2:
                    u, v = int(seg[0]), int(seg[1])
                    if u == v:
                        continue
                    g = (u, v) if u < v else (v, u)
                else:
                    g = tuple(sorted(set(int(x) for x in seg)))
                    if len(g) < 2:
                        continue
                times_l.append(float(t_raw[idx]))
                groups.append(g)
            times = np.asarray(times_l, dtype=np.float64)
        else:
            s_sel = src[sel]
            d_sel = dst[sel]
            a = np.minimum(s_sel, d_sel)
            b = np.maximum(s_sel, d_sel)
            groups = list(zip(a.tolist(), b.tolist()))
            times = t_sel.copy()

    n_g = len(groups)
    if n_g < 300:
        return {"dataset_id": did, "status": "too_few_events", "event_class": event_class, "storage_mode": storage_mode, "full_events": full_n}
    orders = np.fromiter((len(g) for g in groups), dtype=np.int64, count=n_g)
    return {
        "dataset_id": did,
        "status": "loaded",
        "event_class": event_class,
        "storage_mode": storage_mode,
        "full_events": full_n,
        "analysis_events": n_g,
        "sampling": "exact" if n_g == full_n else f"{block_mode}_{n_g}",
        "times": times,
        "groups": groups,
        "stream_mean_order": float(orders.mean()),
        "stream_max_order": int(orders.max()),
        "stream_frac_order_ge3": float((orders >= 3).mean()),
    }


def _annotate_dual_qual(res: dict[str, Any]) -> dict[str, Any]:
    """Attach both Primary (0.5%/50/20) and Strict (2%/100/50) qualification flags."""
    ok_scored = res.get("status") == "scored"
    cov = float(res.get("candidate_coverage", 0.0) or 0.0)
    ev_s = int(res.get("events_scored", 0) or 0)
    ts_s = int(res.get("timestamps_scored", 0) or 0)
    q_prim = bool(ok_scored and cov >= 0.005 and ev_s >= 50 and ts_s >= 20)
    q_mid = bool(ok_scored and cov >= 0.01 and ev_s >= 100 and ts_s >= 50)
    q_strict = bool(ok_scored and cov >= 0.02 and ev_s >= 100 and ts_s >= 50)
    res["qual_primary_0p5_50_20"] = q_prim
    res["qual_mid_1p0_100_50"] = q_mid
    res["qual_strict_2p0_100_50"] = q_strict
    return res


def _worker_propensity(task: dict[str, Any]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Run primary (150k/K=2000), expanded (1M/K=5000), and sensitivity sweeps for one network."""
    did = task["dataset_id"]
    path = Path(task["atlas_dir"]) / str(task["local_npz_relpath"])
    base_meta = {
        "dataset_id": did,
        "canonical_family_id": task["canonical_family_id"],
        "mirror_dedup_family_id": task["mirror_dedup_family_id"],
        "canonical_domain": task["canonical_domain"],
        "region_k9": int(task["region_k9"]),
        "region_k8": int(task["region_k8"]),
        "legacy_vs_new_stratum": task["legacy_vs_new_stratum"],
        "is_cohort_canonical_rep": bool(task["is_cohort_canonical_rep"]),
        "native_representation": task["native_representation"],
        "seed": SEED,
    }

    if not path.exists():
        row = {**base_meta, "event_budget": 150_000, "block_mode": "densest", "max_candidates": 2000, "status": "unavailable_data"}
        return _annotate_dual_qual(row), []

    ev_cls = str(task.get("event_class", "") or "")
    full_ev = int(task.get("primary_events_full", 0) or 0)
    size_bytes = int(task.get("shard_size_bytes", 0) or 0)

    sens_rows: list[dict[str, Any]] = []

    # 1. Primary predetermined baseline: E_max = 150,000, densest, K_max = 2,000
    ld150 = _load_block_groups(path, did, ev_cls, max_events=150_000, block_mode="densest")
    r150 = _annotate_dual_qual(score_dataset_group_propensity(ld150, max_candidates=2000, seed=SEED))
    primary_row = {**base_meta, "event_budget": 150_000, "block_mode": "densest", "max_candidates": 2000, **r150}
    sens_rows.append({**primary_row, "sweep_type": "baseline_150k_K2000"})

    # 2. Candidate-budget sweep K_max in {500, 5000, 10000} on the SAME 150k block (zero reload cost!)
    if ld150.get("status") == "loaded" and r150.get("status") == "scored":
        for kcap in (500, 5000, 10000):
            rk = _annotate_dual_qual(score_dataset_group_propensity(ld150, max_candidates=kcap, seed=SEED))
            sens_rows.append({**base_meta, "event_budget": 150_000, "block_mode": "densest", "max_candidates": kcap, "sweep_type": f"cand_cap_{kcap}", **rk})

    # 3. Event-budget ladder E_max in {40k, 400k, 1M} (predetermined, no peeking!)
    if full_ev > 40_000 and ld150.get("status") == "loaded":
        ld40 = _load_block_groups(path, did, ev_cls, max_events=40_000, block_mode="densest")
        r40 = _annotate_dual_qual(score_dataset_group_propensity(ld40, max_candidates=2000, seed=SEED))
        sens_rows.append({**base_meta, "event_budget": 40_000, "block_mode": "densest", "max_candidates": 2000, "sweep_type": "budget_40k", **r40})

    if full_ev > 150_000 and size_bytes <= 250_000_000:
        for e_b in (400_000, 1_000_000):
            if e_b == 1_000_000 and full_ev <= 400_000:
                continue
            lde = _load_block_groups(path, did, ev_cls, max_events=e_b, block_mode="densest")
            re_2k = _annotate_dual_qual(score_dataset_group_propensity(lde, max_candidates=2000, seed=SEED))
            sens_rows.append({**base_meta, "event_budget": e_b, "block_mode": "densest", "max_candidates": 2000, "sweep_type": f"budget_{e_b//1000}k_K2000", **re_2k})
            # Also K=5000 at expanded budget to maximize statistically defensible coverage without peeking!
            re_5k = _annotate_dual_qual(score_dataset_group_propensity(lde, max_candidates=5000, seed=SEED))
            sens_rows.append({**base_meta, "event_budget": e_b, "block_mode": "densest", "max_candidates": 5000, "sweep_type": f"budget_{e_b//1000}k_K5000", **re_5k})

    # 4. Contiguous block-position sensitivity (early, middle, late) on long streams (full_ev >= 300k)
    if full_ev >= 300_000 and size_bytes <= 200_000_000:
        for bmode in ("early", "middle", "late"):
            ldb = _load_block_groups(path, did, ev_cls, max_events=150_000, block_mode=bmode)
            rb = _annotate_dual_qual(score_dataset_group_propensity(ldb, max_candidates=2000, seed=SEED))
            sens_rows.append({**base_meta, "event_budget": 150_000, "block_mode": bmode, "max_candidates": 2000, "sweep_type": f"block_{bmode}", **rb})

    return primary_row, sens_rows


def _summarize_prop_df(df: pd.DataFrame, qual_col: str, cls_col: str = "degk_classification") -> dict[str, Any]:
    q = df[df[qual_col] == True].copy()
    n_q = int(len(q))
    n_f = int(q["canonical_family_id"].nunique()) if n_q else 0
    if n_q == 0:
        return {"n_networks": 0, "n_families": 0}
    vc = q[cls_col].value_counts().to_dict()
    # Family-weighted proportions (equal total weight per canonical family)
    w = 1.0 / q.groupby("canonical_family_id")["dataset_id"].transform("count")
    w = w / w.sum()
    fw_mult = float(np.sum(w * (q[cls_col] == "multiplicative").to_numpy(float)))
    fw_add = float(np.sum(w * (q[cls_col] == "additive").to_numpy(float)))
    fw_inc = float(np.sum(w * (q[cls_col] == "inconclusive").to_numpy(float)))
    # One predetermined rep per canonical family
    q_rep = q.sort_values(["is_cohort_canonical_rep", "dataset_id"], ascending=[False, True]).drop_duplicates("canonical_family_id")
    vc_rep = q_rep[cls_col].value_counts().to_dict()
    return {
        "n_networks": n_q,
        "n_families": n_f,
        "net_counts": {str(k): int(v) for k, v in vc.items()},
        "net_frac_mult": float(vc.get("multiplicative", 0) / n_q),
        "net_frac_add": float(vc.get("additive", 0) / n_q),
        "net_frac_inc": float(vc.get("inconclusive", 0) / n_q),
        "fam_weighted_frac_mult": fw_mult,
        "fam_weighted_frac_add": fw_add,
        "fam_weighted_frac_inc": fw_inc,
        "primary_rep_counts": {str(k): int(v) for k, v in vc_rep.items()},
        "median_degk_tb_mean": float(q["degk_tb_mean"].median()),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Atlas-381 Stage 4: Expanded Group Propensity across 381 Networks.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--workers", type=int, default=24)
    args = parser.parse_args()

    t0 = time.time()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"
    elig = pd.read_csv(data_dir / "atlas381_eligibility.csv")
    assert len(elig) == 381

    tasks = []
    for _, r in elig.iterrows():
        tasks.append({
            "dataset_id": str(r["dataset_id"]),
            "canonical_family_id": str(r["canonical_family_id"]),
            "mirror_dedup_family_id": str(r["mirror_dedup_family_id"]),
            "canonical_domain": str(r["canonical_domain"]),
            "region_k9": int(r["region_k9"]),
            "region_k8": int(r["region_k8"]),
            "legacy_vs_new_stratum": str(r["legacy_vs_new_stratum"]),
            "is_cohort_canonical_rep": bool(r["is_cohort_canonical_rep"]),
            "native_representation": str(r["native_representation"]),
            "event_class": str(r["event_class"]) if pd.notna(r["event_class"]) else "",
            "primary_events_full": int(r["primary_events_full"]) if pd.notna(r["primary_events_full"]) else 0,
            "shard_size_bytes": int(r["shard_size_bytes"]) if pd.notna(r["shard_size_bytes"]) else 0,
            "local_npz_relpath": str(r["local_npz_relpath"]) if pd.notna(r["local_npz_relpath"]) else "",
            "atlas_dir": str(atlas_dir),
        })

    print(f"[Stage 4] Running expanded degree-k group propensity across all 381 networks ({args.workers} workers)...", flush=True)
    ctx = mp.get_context("spawn")
    prim_rows: list[dict[str, Any]] = []
    sens_all: list[dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        done_c = 0
        for pr, s_list in ex.map(_worker_propensity, tasks):
            prim_rows.append(pr)
            sens_all.extend(s_list)
            done_c += 1
            if done_c % 50 == 0 or done_c == len(tasks):
                print(f"  [Stage 4] Completed {done_c}/{len(tasks)} networks ({time.time()-t0:.1f}s)", flush=True)

    gp_df = pd.DataFrame(prim_rows).sort_values("dataset_id").reset_index(drop=True)
    sens_df = pd.DataFrame(sens_all).sort_values(["sweep_type", "dataset_id"]).reset_index(drop=True)

    # Also build the predetermined "max-budget expanded" table (takes E=1M/K=5000 if available, else 400k/K=5000, else 150k/K=5000 if scored, else 150k/K=2000 — strictly chosen by stream length & predetermined cap, NEVER by held-out contrast!)
    exp_rows = []
    sens_by_did = {d: g for d, g in sens_df.groupby("dataset_id")}
    priority_order = ["budget_1000k_K5000", "budget_400k_K5000", "cand_cap_5000", "baseline_150k_K2000"]
    for did in gp_df["dataset_id"]:
        g = sens_by_did.get(did)
        chosen = None
        if g is not None:
            st_map = {str(r["sweep_type"]): r for _, r in g.iterrows()}
            for pkey in priority_order:
                if pkey in st_map:
                    chosen = st_map[pkey].to_dict()
                    break
        if chosen is not None:
            exp_rows.append(chosen)
    exp_df = pd.DataFrame(exp_rows).sort_values("dataset_id").reset_index(drop=True)
    # Merge expanded columns cleanly onto atlas381_group_propensity.csv so one master CSV has BOTH 150k baseline & 1M/K5000 predetermined expansion!
    exp_keep = [
        "dataset_id", "sweep_type", "event_budget", "max_candidates", "status",
        "candidate_coverage", "events_scored", "timestamps_scored",
        "degk_tb_mean", "degk_classification", "degk_coarse_classification",
        "qual_primary_0p5_50_20", "qual_strict_2p0_100_50",
    ]
    exp_keep = [c for c in exp_keep if c in exp_df.columns]
    exp_ren = exp_df[exp_keep].rename(columns={c: f"expanded_{c}" for c in exp_keep if c != "dataset_id"})
    gp_full = gp_df.merge(exp_ren, on="dataset_id", how="left")
    gp_full.to_csv(data_dir / "atlas381_group_propensity.csv", index=False)
    sens_df.to_csv(data_dir / "atlas381_group_propensity_sensitivity.csv", index=False)

    # 5.3 Mechanistic associations with structural & timing descriptors (separating dyadic vs higher-order)
    mech_df = gp_full.merge(
        elig[["dataset_id", "I1_macro_modulation", "I2_participation_entropy", "I3_active_core_ratio",
              "I4_hub_dominance", "I5_tie_recurrence", "I6_neighborhood_breadth", "I7_partner_heterogeneity",
              "I8_native_log_arity", "I9_native_order_entropy", "F2_iet_burstiness", "F5_lag1_autocorr", "F6_renewal_defect"]],
        on="dataset_id",
        how="left",
    )
    mech_cols = ["I5_tie_recurrence", "I8_native_log_arity", "I4_hub_dominance", "I2_participation_entropy", "I3_active_core_ratio", "I7_partner_heterogeneity", "F2_iet_burstiness"]
    mech_assoc: dict[str, Any] = {}
    for stratum in ("all", "native_dyadic", "native_higher_order"):
        sub = mech_df[mech_df["qual_primary_0p5_50_20"] == True]
        if stratum != "all":
            sub = sub[sub["native_representation"] == stratum]
        # Aggregate equally per canonical family for family-independent Spearman tests
        fam_sub = sub.groupby("canonical_family_id", as_index=False)[["degk_tb_mean"] + mech_cols].mean()
        s_dict = {"n_networks": int(len(sub)), "n_families": int(len(fam_sub)), "spearman_vs_degk_tb": {}}
        for col in mech_cols:
            s_c = fam_sub[["degk_tb_mean", col]].dropna()
            if len(s_c) >= 6 and s_c[col].std() > 1e-12:
                rho, pval = stats.spearmanr(s_c[col], s_c["degk_tb_mean"])
                s_dict["spearman_vs_degk_tb"][col] = {"rho": float(rho), "p": float(pval), "n_fam": int(len(s_c))}
        mech_assoc[stratum] = s_dict

    # Sensitivity summary by sweep_type
    sweep_summary = {}
    for sw, g in sens_df.groupby("sweep_type", sort=True):
        sweep_summary[str(sw)] = {
            "primary_0p5_50_20": _summarize_prop_df(g, "qual_primary_0p5_50_20"),
            "strict_2p0_100_50": _summarize_prop_df(g, "qual_strict_2p0_100_50"),
        }

    # Block-position agreement against densest on common qualified long streams
    base_q = sens_df[(sens_df["sweep_type"] == "baseline_150k_K2000") & (sens_df["qual_primary_0p5_50_20"] == True)].set_index("dataset_id")
    block_agree = {}
    for bmode in ("early", "middle", "late"):
        gb = sens_df[(sens_df["sweep_type"] == f"block_{bmode}") & (sens_df["qual_primary_0p5_50_20"] == True)].set_index("dataset_id")
        common = sorted(set(base_q.index) & set(gb.index))
        if len(common) >= 5:
            block_agree[bmode] = {
                "n_common_qualified": int(len(common)),
                "class_agreement_vs_densest": float((base_q.loc[common, "degk_classification"] == gb.loc[common, "degk_classification"]).mean()),
                "spearman_contrast_vs_densest": float(stats.spearmanr(base_q.loc[common, "degk_tb_mean"], gb.loc[common, "degk_tb_mean"]).statistic),
            }

    summary = {
        "elapsed_sec": round(time.time() - t0, 2),
        "baseline_150k_K2000": {
            "all_primary_0p5_50_20": _summarize_prop_df(gp_df, "qual_primary_0p5_50_20"),
            "all_strict_2p0_100_50": _summarize_prop_df(gp_df, "qual_strict_2p0_100_50"),
            "all_coarse_boot_primary": _summarize_prop_df(gp_df, "qual_primary_0p5_50_20", "degk_coarse_classification"),
            "dyadic_primary_0p5_50_20": _summarize_prop_df(gp_df[gp_df["native_representation"] == "native_dyadic"], "qual_primary_0p5_50_20"),
            "higher_order_primary_0p5_50_20": _summarize_prop_df(gp_df[gp_df["native_representation"] == "native_higher_order"], "qual_primary_0p5_50_20"),
            "dyadic_strict_2p0_100_50": _summarize_prop_df(gp_df[gp_df["native_representation"] == "native_dyadic"], "qual_strict_2p0_100_50"),
            "higher_order_strict_2p0_100_50": _summarize_prop_df(gp_df[gp_df["native_representation"] == "native_higher_order"], "qual_strict_2p0_100_50"),
        },
        "predetermined_expanded_up_to_1M_K5000": {
            "all_primary_0p5_50_20": _summarize_prop_df(exp_df, "qual_primary_0p5_50_20"),
            "all_strict_2p0_100_50": _summarize_prop_df(exp_df, "qual_strict_2p0_100_50"),
            "dyadic_primary_0p5_50_20": _summarize_prop_df(exp_df[exp_df["native_representation"] == "native_dyadic"], "qual_primary_0p5_50_20"),
            "higher_order_primary_0p5_50_20": _summarize_prop_df(exp_df[exp_df["native_representation"] == "native_higher_order"], "qual_primary_0p5_50_20"),
        },
        "block_position_agreement_vs_densest": block_agree,
        "mechanistic_associations_family_level": mech_assoc,
        "sweeps": sweep_summary,
    }
    with open(data_dir / "atlas381_group_propensity_summary.json", "w") as f:
        json.dump(summary, f, indent=2)

    print(f"\n[Stage 4] ALL DONE in {time.time()-t0:.1f}s!", flush=True)
    b_p = summary["baseline_150k_K2000"]["all_primary_0p5_50_20"]
    b_s = summary["baseline_150k_K2000"]["all_strict_2p0_100_50"]
    e_p = summary["predetermined_expanded_up_to_1M_K5000"]["all_primary_0p5_50_20"]
    e_s = summary["predetermined_expanded_up_to_1M_K5000"]["all_strict_2p0_100_50"]
    print(f"  150k/K2000 Primary (0.5%/50/20): {b_p['n_networks']} nets ({b_p['n_families']} fam) | {b_p['net_counts']} | fam-wt mult={b_p['fam_weighted_frac_mult']*100:.1f}%, add={b_p['fam_weighted_frac_add']*100:.1f}%")
    print(f"  150k/K2000 Strict  (2%/100/50) : {b_s['n_networks']} nets ({b_s['n_families']} fam) | {b_s['net_counts']} | fam-wt mult={b_s['fam_weighted_frac_mult']*100:.1f}%, add={b_s['fam_weighted_frac_add']*100:.1f}%")
    print(f"  Expanded (up to 1M/K5000) Prim : {e_p['n_networks']} nets ({e_p['n_families']} fam) | {e_p['net_counts']} | fam-wt mult={e_p['fam_weighted_frac_mult']*100:.1f}%, add={e_p['fam_weighted_frac_add']*100:.1f}%")
    print(f"  Expanded (up to 1M/K5000) Stric: {e_s['n_networks']} nets ({e_s['n_families']} fam) | {e_s['net_counts']} | fam-wt mult={e_s['fam_weighted_frac_mult']*100:.1f}%, add={e_s['fam_weighted_frac_add']*100:.1f}%")


if __name__ == "__main__":
    main()
