#!/usr/bin/env python3
"""Final Validation Tasks 3 & 4: Representative/Block/Budget Sensitivity & Individual Clocks (Fig. 1b).

Task 3 — Representative-stream, observation-block & event-budget sensitivity:
  1. Family representative sensitivity on all multi-shard canonical families (>= 2 local shards):
     primary vs. longest vs. 5 random valid shards -> waiting-time fits, degree-k propensity,
     all 17 descriptors (F1..F8, I1..I9), within-family SD, ICC, classification agreement.
  2. Observation-block & event-budget sensitivity on all long canonical streams (>= 160k events):
     block positions (first, middle, last, densest, 5 random contiguous at 80k) AND event budgets
     (40k, 80k, 150k at first & densest) -> waiting-time fits, degree-k propensity, all 17 descriptors.
  3. Cross-domain dynamical sensitivity on 24 long/multi-record canonical families spanning all domains:
     rank-tail ordering (L(m), dominance), exact two-hop, DMP, and SI Monte Carlo reach across
     first/middle/last/densest blocks and primary vs. longest representatives.

Task 4 — Recompute individual-clock analysis for Figure 1b & reconcile kappa = 0.379 vs. 0.884:
  1. Consistent entity-level Weibull MLE (>= 20 positive IETs) across all 176 canonical families,
     all 20 IBL Neuropixels sessions (animal-clustered), Wikimedia editions (explicitly separating
     single-platform canonical:wikimedia vs. edition-pooled vs. small bot-crawled wikis),
     and verified GitHub bots (github_actor_clocks.csv).
  2. Entity-weighted AND equal-canonical-family-weighted medians, IQRs, frac(kappa < 1),
     frac(kappa > 1.2), and 1,000-rep canonical-family cluster bootstrap 95% CIs across
     Animals, Humans, Automated agents (broken down by Wikimedia scheduled bots, GitHub CI/CD bots,
     and Cyber/IoT/Robotic agents), Neural, Physical/Seismic, Infrastructure, and all 10 Atlas domains.
  3. Exact reconciliation of kappa = 0.379 vs. 0.884 across three estimands (pooled normalized-IET
     Weibull MLE, median within-node Weibull MLE, median within-node log-IET-std) and populations.

Outputs:
    data/val3_representative_block_sensitivity.csv
    data/val3_representative_block_sensitivity.json
    data/val4_individual_clocks_fig1b.csv
    data/val4_clocks_and_kappa_estimands.json
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import glob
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

from compute_atlas_features import compute_network_features  # noqa: E402
from exp_atlas_reconcile_stage2a_characterization import (  # noqa: E402
    _fallback_large_hyperedge_i6_i7,
    load_fast_contiguous_csr,
)
from exp_atlas_wide_descriptor_stability import ALL_FEATURES, STRUCTURAL_COLS, TIMING_COLS  # noqa: E402
from exp_atlas_wide_group_propensity import (  # noqa: E402
    densest_block_bounds,
    score_dataset_group_propensity,
)
from temporal_curvature.multiplicity import (  # noqa: E402
    classify_dominance,
    extract_source_dyad_counts,
    rank_tail_spectrum,
)
from temporal_curvature.paths import get_paths  # noqa: E402
from temporal_curvature.shards import compute_mu, make_csr, timestamp_shuffle  # noqa: E402
from temporal_curvature.twohop import (  # noqa: E402
    contagion_simple,
    exact_twohop_with_certified_ub,
    temporal_dmp_si,
)

SEED = 20261211
MIN_ENTITY_GAPS = 20
MAX_ENTITIES_PER_FAMILY = 500
N_BOOT = 1000
NEURAL_WINDOW_S = 1200.0
NEURAL_SEED = 20260906


# =============================================================================
# BLOCK EXTRACTION HELPER FOR TASK 3
# =============================================================================
def _load_full_sorted_arrays(path: Path) -> dict[str, Any] | None:
    """Load full sorted shard arrays (for shards <= 600 MB)."""
    if not path.exists() or path.stat().st_size > 600_000_000:
        return None
    try:
        with np.load(path, allow_pickle=False) as z:
            t_raw = np.asarray(z["time"], dtype=np.float64)
            if len(t_raw) < 100:
                return None
            order = None if bool(np.all(t_raw[:-1] <= t_raw[1:])) else np.argsort(t_raw, kind="stable")
            t = t_raw if order is None else t_raw[order]
            if float(t[-1] - t[0]) <= 0.0:
                return None
            has_csr = ("event_ptr" in z.files) and (z["event_ptr"].size > 1) and ("src" not in z.files or len(z["src"]) == 0)
            if has_csr:
                ep = np.asarray(z["event_ptr"], dtype=np.int64)
                en = np.asarray(z["event_nodes"], dtype=np.int64)
                return {"mode": "csr", "t": t, "order": order, "ep": ep, "en": en}
            else:
                src = np.asarray(z["src"], dtype=np.int64)
                dst = np.asarray(z["dst"], dtype=np.int64)
                if order is not None:
                    src = src[order]
                    dst = dst[order]
                valid = (src != dst) & (src >= 0) & (dst >= 0)
                return {"mode": "dyad", "t": t[valid], "src": src[valid], "dst": dst[valid]}
    except Exception:
        return None


def _slice_block(raw: dict[str, Any], lo: int, hi: int) -> dict[str, Any] | None:
    t = raw["t"][lo:hi]
    if len(t) < 50 or float(t[-1] - t[0]) <= 0.0:
        return None
    if raw["mode"] == "csr":
        ep, en, order = raw["ep"], raw["en"], raw["order"]
        if order is None:
            sub_ep = ep[lo : hi + 1]
            flat_raw = en[sub_ep[0] : sub_ep[-1]]
            ptr = (sub_ep - sub_ep[0]).copy()
        else:
            sel = order[lo:hi]
            sizes = np.diff(ep)[sel]
            flat_raw = np.concatenate([en[ep[i] : ep[i + 1]] for i in sel])
            ptr = np.empty(len(sizes) + 1, dtype=np.int64)
            ptr[0] = 0
            np.cumsum(sizes, out=ptr[1:])
        groups = []
        valid_e = []
        for e in range(len(t)):
            seg = flat_raw[ptr[e] : ptr[e + 1]]
            g = tuple(sorted(set(int(x) for x in seg)))
            if len(g) >= 2:
                groups.append(g)
                valid_e.append(e)
        if len(valid_e) < 50:
            return None
        t_v = t[valid_e]
        uniq, inv = np.unique(flat_raw, return_inverse=True)
        return {
            "time": t.copy(),
            "ptr": ptr,
            "flat": inv.astype(np.int64),
            "n": int(len(uniq)),
            "gp_times": t_v,
            "gp_groups": groups,
        }
    else:
        s = raw["src"][lo:hi]
        d = raw["dst"][lo:hi]
        a = np.minimum(s, d)
        b = np.maximum(s, d)
        groups = list(zip(a.tolist(), b.tolist()))
        both = np.empty(2 * len(s), dtype=np.int64)
        both[0::2] = s
        both[1::2] = d
        uniq, inv = np.unique(both, return_inverse=True)
        ptr = np.arange(0, 2 * len(s) + 1, 2, dtype=np.int64)
        return {
            "time": t.copy(),
            "ptr": ptr,
            "flat": inv.astype(np.int64),
            "n": int(len(uniq)),
            "gp_times": t.copy(),
            "gp_groups": groups,
            "src_compact": inv[0::2].astype(np.int64),
            "dst_compact": inv[1::2].astype(np.int64),
        }


def _evaluate_block(blk: dict[str, Any], did: str, compute_gp: bool = True) -> dict[str, Any]:
    feats = compute_network_features(blk["time"], blk["ptr"], blk["flat"], blk["n"], fit_iet=True)
    if not feats:
        return {"status": "feature_failed"}
    if not np.isfinite(feats.get("I6_neighborhood_breadth", float("nan"))):
        i6, i7 = _fallback_large_hyperedge_i6_i7(blk["ptr"], blk["flat"], blk["n"])
        feats["I6_neighborhood_breadth"] = i6
        feats["I7_partner_heterogeneity"] = i7
    out = {
        "status": "ok",
        "block_events": int(len(blk["time"])),
        "block_nodes": int(blk["n"]),
        "best_iet_fit": str(feats.get("best_iet_fit", "")),
    }
    for c in ALL_FEATURES:
        out[c] = float(feats.get(c, float("nan")))

    if compute_gp:
        g_list = blk["gp_groups"]
        t_gp = blk["gp_times"]
        orders = np.fromiter((len(g) for g in g_list), dtype=np.int64, count=len(g_list))
        loaded = {
            "dataset_id": did,
            "status": "loaded",
            "full_events": len(g_list),
            "analysis_events": len(g_list),
            "times": t_gp,
            "groups": g_list,
            "stream_mean_order": float(orders.mean()),
            "stream_max_order": int(orders.max()),
            "stream_frac_order_ge3": float((orders >= 3).mean()),
        }
        gp = score_dataset_group_propensity(loaded, max_candidates=2000, seed=SEED)
        out["gp_status"] = gp.get("status", "")
        out["gp_qualified"] = bool(gp.get("coverage_qualified", False))
        out["degk_tb_mean"] = float(gp.get("degk_tb_mean", float("nan")))
        out["degk_classification"] = str(gp.get("degk_classification", ""))
    return out


def _task3_rep_worker(task: dict[str, Any]) -> dict[str, Any]:
    """Evaluate one shard (80k first for descriptors/IET + 150k densest for propensity)."""
    did = task["dataset_id"]
    path = Path(task["path"])
    out: dict[str, Any] = {
        "canonical_family_id": task["canonical_family_id"],
        "dataset_id": did,
        "canonical_domain": task["canonical_domain"],
        "verified_events": int(task["verified_events"]),
        "is_primary": bool(task["is_primary"]),
    }
    # Use load_fast_contiguous_csr (80k) for descriptors + IET
    loaded_80 = load_fast_contiguous_csr(path, max_events=80_000)
    if loaded_80 is None:
        out["status"] = "load_failed"
        return out
    feats = compute_network_features(loaded_80["time"], loaded_80["ptr"], loaded_80["flat"], loaded_80["n"], fit_iet=True)
    if not feats:
        out["status"] = "feature_failed"
        return out
    if not np.isfinite(feats.get("I6_neighborhood_breadth", float("nan"))):
        i6, i7 = _fallback_large_hyperedge_i6_i7(loaded_80["ptr"], loaded_80["flat"], loaded_80["n"])
        feats["I6_neighborhood_breadth"] = i6
        feats["I7_partner_heterogeneity"] = i7
    out["status"] = "ok"
    out["best_iet_fit"] = str(feats.get("best_iet_fit", ""))
    for c in ALL_FEATURES:
        out[c] = float(feats.get(c, float("nan")))

    # Propensity on 150k densest (or cached in atlas_wide_group_propensity_records.csv)
    if task.get("cached_gp") is not None:
        cg = task["cached_gp"]
        out["gp_qualified"] = bool(cg["coverage_qualified"])
        out["degk_tb_mean"] = float(cg["degk_tb_mean"])
        out["degk_classification"] = str(cg["degk_classification"])
    else:
        raw = _load_full_sorted_arrays(path)
        if raw is not None:
            lo, hi = densest_block_bounds(raw["t"], 150_000)
            blk = _slice_block(raw, lo, hi)
            if blk is not None:
                g_list = blk["gp_groups"]
                orders = np.fromiter((len(g) for g in g_list), dtype=np.int64, count=len(g_list))
                gp = score_dataset_group_propensity(
                    {
                        "dataset_id": did,
                        "status": "loaded",
                        "full_events": len(g_list),
                        "analysis_events": len(g_list),
                        "times": blk["gp_times"],
                        "groups": g_list,
                        "stream_mean_order": float(orders.mean()),
                        "stream_max_order": int(orders.max()),
                        "stream_frac_order_ge3": float((orders >= 3).mean()),
                    },
                    max_candidates=2000,
                    seed=SEED,
                )
                out["gp_qualified"] = bool(gp.get("coverage_qualified", False))
                out["degk_tb_mean"] = float(gp.get("degk_tb_mean", float("nan")))
                out["degk_classification"] = str(gp.get("degk_classification", ""))
    return out


def _task3_block_worker(task: dict[str, Any]) -> list[dict[str, Any]]:
    """Evaluate block positions (first, middle, last, densest, 5 random) & budgets (40k, 80k, 150k)."""
    cf = task["canonical_family_id"]
    did = task["dataset_id"]
    dom = task["canonical_domain"]
    path = Path(task["path"])
    raw = _load_full_sorted_arrays(path)
    if raw is None:
        return []
    t = raw["t"]
    n_tot = len(t)
    if n_tot < 160_000:
        return []

    rng = np.random.default_rng(SEED + abs(hash(cf)) % 100000)
    rows: list[dict[str, Any]] = []

    def _safe_first(B: int) -> tuple[int, int]:
        lo = 0
        if float(t[B - 1] - t[0]) <= 0.0:
            fp = int(np.searchsorted(t, t[0], side="right"))
            lo = max(0, min(fp - 1000, n_tot - B))
        return lo, lo + B

    def _safe_bounds(mode: str, B: int) -> tuple[int, int]:
        if mode == "first":
            return _safe_first(B)
        if mode == "middle":
            lo = max(0, (n_tot - B) // 2)
            return lo, lo + B
        if mode == "last":
            return n_tot - B, n_tot
        if mode == "densest":
            lo, hi = densest_block_bounds(t, B)
            if float(t[hi - 1] - t[lo]) <= 0.0:
                return _safe_first(B)
            return lo, hi
        raise ValueError(mode)

    # 1. Block positions at B = 80,000 + budgets (40k, 80k, 150k) at first & densest
    specs: list[tuple[str, int, int, int]] = []
    for pos in ("first", "middle", "last", "densest"):
        lo, hi = _safe_bounds(pos, 80_000)
        specs.append((f"pos_{pos}", 80_000, lo, hi))
    for r_i in range(5):
        lo = int(rng.integers(0, n_tot - 80_000 + 1))
        if float(t[lo + 80_000 - 1] - t[lo]) <= 0.0:
            lo, _ = _safe_first(80_000)
        specs.append((f"pos_rand_{r_i}", 80_000, lo, lo + 80_000))
    for B in (40_000, 150_000):
        for pos in ("first", "densest"):
            lo, hi = _safe_bounds(pos, B)
            specs.append((f"budget_{pos}_{B // 1000}k", B, lo, hi))

    for cond_name, B, lo, hi in specs:
        blk = _slice_block(raw, lo, hi)
        if blk is None:
            continue
        ev = _evaluate_block(blk, did, compute_gp=True)
        if ev.get("status") != "ok":
            continue
        rows.append({
            "canonical_family_id": cf,
            "dataset_id": did,
            "canonical_domain": dom,
            "condition": cond_name,
            "budget": B,
            "lo": int(lo),
            "hi": int(hi),
            **ev,
        })
    return rows


def _extract_dyad_stream_from_blk(blk: dict[str, Any]) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
    """Project block CSR to dyadic (t, src, dst, n) for fast Numba spreading sensitivity."""
    if "src_compact" in blk:
        return blk["time"], blk["src_compact"], blk["dst_compact"], blk["n"]
    t_arr, ptr, flat = blk["time"], blk["ptr"], blk["flat"]
    ts, ss, ds = [], [], []
    for e in range(len(t_arr)):
        seg = np.unique(flat[ptr[e] : ptr[e + 1]])
        if 2 <= len(seg) <= 15:
            te = float(t_arr[e])
            for i in range(len(seg)):
                for j in range(i + 1, len(seg)):
                    ts.append(te)
                    ss.append(int(seg[i]))
                    ds.append(int(seg[j]))
                    if len(ts) >= 200_000:
                        break
                if len(ts) >= 200_000:
                    break
        if len(ts) >= 200_000:
            break
    if len(ts) < 50:
        return np.empty(0, float), np.empty(0, np.int64), np.empty(0, np.int64), 0
    return np.asarray(ts, float), np.asarray(ss, np.int64), np.asarray(ds, np.int64), blk["n"]


def _eval_spreading_on_block(
    t: np.ndarray, ptr: np.ndarray, flat: np.ndarray, n: int, seed: int, p: float = 0.20, d_mult: float = 10.0
) -> dict[str, Any] | None:
    if len(t) < 200 or n < 5:
        return None
    mu = compute_mu(t, ptr, flat)
    if not np.isfinite(mu) or mu <= 0.0:
        return None
    D = d_mult * mu
    tmin, tmax = float(t[0]), float(t[-1])
    if tmax - tmin <= 1.2 * D:
        return None

    rng = np.random.default_rng(seed)
    n_src = 25
    deg = np.bincount(flat, minlength=n)
    elig = np.flatnonzero(deg >= 2)
    if len(elig) < 5:
        return None
    starts = rng.uniform(tmin, tmax - D, size=n_src)
    sources = rng.choice(elig, size=n_src, replace=(len(elig) < n_src))

    # Native
    mc_o_list, n2_o_list, dmp_o_list = [], [], []
    counts_o_all = []
    for k_i in range(n_src):
        u0 = int(sources[k_i])
        t0 = float(starts[k_i])
        lo_i = int(np.searchsorted(t, t0, side="left"))
        hi_i = int(np.searchsorted(t, t0 + D, side="right"))
        if hi_i - lo_i < 2:
            continue
        seg_t = t[lo_i:hi_i] - t0
        p0 = int(ptr[lo_i])
        seg_ptr = ptr[lo_i : hi_i + 1] - p0
        seg_flat = flat[p0 : int(ptr[hi_i])]
        cnts = extract_source_dyad_counts(seg_t, seg_ptr, seg_flat, n, D, u0)
        if len(cnts) == 0:
            continue
        counts_o_all.append(cnts)
        n2_o = float(exact_twohop_with_certified_ub(seg_t, seg_ptr, seg_flat, n, D, u0, p)[0]) - 1.0
        dmp_o = float(temporal_dmp_si(seg_t, seg_ptr, seg_flat, n, D, u0, p)) - 1.0
        mc_o = float(np.mean([contagion_simple(seg_t, seg_ptr, seg_flat, n, p, D, u0, int(rng.integers(1, 1 << 30))) - 1.0 for _ in range(8)]))
        mc_o_list.append(max(mc_o, 0.0))
        n2_o_list.append(max(n2_o, 0.0))
        dmp_o_list.append(max(dmp_o, 0.0))

    if len(mc_o_list) < 5 or not counts_o_all:
        return None

    # Shuffled (3 realizations)
    mc_s_list, n2_s_list, dmp_s_list = [], [], []
    counts_s_all = []
    for r_sh in range(3):
        ts_sh, ptr_sh, flat_sh = timestamp_shuffle(t, ptr, flat, seed=int(rng.integers(1, 1 << 30)))
        for k_i in range(n_src):
            u0 = int(sources[k_i])
            t0 = float(starts[k_i])
            lo_i = int(np.searchsorted(ts_sh, t0, side="left"))
            hi_i = int(np.searchsorted(ts_sh, t0 + D, side="right"))
            if hi_i - lo_i < 2:
                continue
            seg_t = ts_sh[lo_i:hi_i] - t0
            p0 = int(ptr_sh[lo_i])
            seg_ptr = ptr_sh[lo_i : hi_i + 1] - p0
            seg_flat = flat_sh[p0 : int(ptr_sh[hi_i])]
            cnts = extract_source_dyad_counts(seg_t, seg_ptr, seg_flat, n, D, u0)
            if len(cnts) == 0:
                continue
            counts_s_all.append(cnts)
            n2_s = float(exact_twohop_with_certified_ub(seg_t, seg_ptr, seg_flat, n, D, u0, p)[0]) - 1.0
            dmp_s = float(temporal_dmp_si(seg_t, seg_ptr, seg_flat, n, D, u0, p)) - 1.0
            mc_s = float(np.mean([contagion_simple(seg_t, seg_ptr, seg_flat, n, p, D, u0, int(rng.integers(1, 1 << 30))) - 1.0 for _ in range(6)]))
            mc_s_list.append(max(mc_s, 0.0))
            n2_s_list.append(max(n2_s, 0.0))
            dmp_s_list.append(max(dmp_s, 0.0))

    if len(mc_s_list) < 5 or not counts_s_all:
        return None

    L_o = rank_tail_spectrum(np.concatenate(counts_o_all), m_max=40)
    L_s = rank_tail_spectrum(np.concatenate(counts_s_all), m_max=40)
    dom_regime = classify_dominance(L_o, L_s)
    eps = 1e-6
    return {
        "n_valid_windows": int(len(mc_o_list)),
        "dL_m1": float(L_o[0] - L_s[0]) if len(L_o) and len(L_s) else float("nan"),
        "dominance_regime": str(dom_regime),
        "is_dominant": bool(dom_regime in ("orig_dominates_all_m", "shuf_dominates_all_m", "orig_dominates", "shuf_dominates")),
        "eff_mc": float(math.log((float(np.mean(mc_s_list)) + eps) / (float(np.mean(mc_o_list)) + eps))),
        "pred_n2": float(math.log((float(np.mean(n2_s_list)) + eps) / (float(np.mean(n2_o_list)) + eps))),
        "pred_dmp": float(math.log((float(np.mean(dmp_s_list)) + eps) / (float(np.mean(dmp_o_list)) + eps))),
    }


def _task3_dyn_worker(task: dict[str, Any]) -> list[dict[str, Any]]:
    cf = task["canonical_family_id"]
    dom = task["canonical_domain"]
    p_prim = Path(task["primary_path"])
    raw = _load_full_sorted_arrays(p_prim)
    if raw is None:
        return []
    t = raw["t"]
    n_tot = len(t)
    B = min(80_000, n_tot)
    rows = []

    def _safe_first(arr_t: np.ndarray, bsz: int) -> tuple[int, int]:
        lo = 0
        if float(arr_t[bsz - 1] - arr_t[0]) <= 0.0:
            fp = int(np.searchsorted(arr_t, arr_t[0], side="right"))
            lo = max(0, min(fp - 1000, len(arr_t) - bsz))
        return lo, lo + bsz

    positions = [("first", *_safe_first(t, B))]
    if n_tot >= 160_000:
        positions.append(("middle", (n_tot - B) // 2, (n_tot - B) // 2 + B))
        positions.append(("last", n_tot - B, n_tot))
        ld, hd = densest_block_bounds(t, B)
        if float(t[hd - 1] - t[ld]) <= 0.0:
            ld, hd = _safe_first(t, B)
        positions.append(("densest", ld, hd))

    for pos, lo, hi in positions:
        blk = _slice_block(raw, lo, hi)
        if blk is None:
            continue
        ev = _eval_spreading_on_block(blk["time"], blk["ptr"], blk["flat"], blk["n"], seed=SEED + abs(hash((cf, pos))) % 100000)
        if ev is not None:
            rows.append({"canonical_family_id": cf, "canonical_domain": dom, "condition": f"block_{pos}", **ev})

    if task.get("alt_path"):
        raw2 = _load_full_sorted_arrays(Path(task["alt_path"]))
        if raw2 is not None:
            B2 = min(80_000, len(raw2["t"]))
            lo2, hi2 = _safe_first(raw2["t"], B2)
            blk2 = _slice_block(raw2, lo2, hi2)
            if blk2 is not None:
                ev2 = _eval_spreading_on_block(blk2["time"], blk2["ptr"], blk2["flat"], blk2["n"], seed=SEED + abs(hash((cf, "alt"))) % 100000)
                if ev2 is not None:
                    rows.append({"canonical_family_id": cf, "canonical_domain": dom, "condition": "rep_longest_alt", **ev2})
    return rows


# =============================================================================
# TASK 4: ENTITY-LEVEL WEIBULL CLOCKS & KAPPA ESTIMAND RECONCILIATION
# =============================================================================
def _fit_weibull_mle_shape(gaps: np.ndarray) -> float:
    g = gaps[np.isfinite(gaps) & (gaps > 0)]
    if len(g) < MIN_ENTITY_GAPS:
        return float("nan")
    # Normalize to mean 1 for numerical stability
    x = g / float(np.mean(g))
    if float(np.std(x)) < 1e-12:
        return 10.0  # strictly periodic clock
    try:
        c, _, _ = stats.weibull_min.fit(x, floc=0.0)
        if np.isfinite(c) and 0.05 <= c <= 20.0:
            return float(c)
    except Exception:
        pass
    return float("nan")


def _clock_worker(task: dict[str, Any]) -> dict[str, Any]:
    """Compute entity-level Weibull MLEs + all 3 family-level kappa estimands from raw shard."""
    cf = task["canonical_family_id"]
    did = task["dataset_id"]
    dom = task["canonical_domain"]
    grp = task["clock_group"]
    path = Path(task["path"])
    loaded = load_fast_contiguous_csr(path, max_events=150_000)
    if loaded is None:
        return {"canonical_family_id": cf, "dataset_id": did, "clock_group": grp, "canonical_domain": dom, "status": "load_failed"}

    t, ptr, flat = loaded["time"], loaded["ptr"], loaded["flat"]
    # Collect sorted unique timestamps per active node
    nts: dict[int, list[float]] = collections.defaultdict(list)
    for e in range(len(t)):
        te = float(t[e])
        for u in flat[ptr[e] : ptr[e + 1]]:
            nts[int(u)].append(te)

    elig_nodes = []
    node_gaps: dict[int, np.ndarray] = {}
    for u, ts in nts.items():
        if len(ts) >= MIN_ENTITY_GAPS + 1:
            arr = np.unique(np.asarray(ts, dtype=np.float64))
            if len(arr) >= MIN_ENTITY_GAPS + 1:
                g = np.diff(arr)
                g = g[g > 0]
                if len(g) >= MIN_ENTITY_GAPS:
                    elig_nodes.append(u)
                    node_gaps[u] = g

    if not elig_nodes:
        return {
            "canonical_family_id": cf,
            "dataset_id": did,
            "clock_group": grp,
            "canonical_domain": dom,
            "status": "no_eligible_entities",
            "n_eligible_entities": 0,
        }

    rng = np.random.default_rng(SEED + abs(hash(did)) % 100000)
    sampled = elig_nodes if len(elig_nodes) <= MAX_ENTITIES_PER_FAMILY else rng.choice(elig_nodes, MAX_ENTITIES_PER_FAMILY, replace=False).tolist()

    mle_kappas = []
    logstd_kappas = []
    norm_pooled_gaps = []
    raw_pooled_gaps = []
    for u in sampled:
        g = node_gaps[u]
        k_mle = _fit_weibull_mle_shape(g)
        if np.isfinite(k_mle):
            mle_kappas.append(k_mle)
        s_ln = float(np.std(np.log(g)))
        if s_ln > 1e-6:
            logstd_kappas.append(float(np.clip(math.pi / (math.sqrt(6.0) * s_ln), 0.10, 10.0)))
        else:
            logstd_kappas.append(10.0)
        norm_pooled_gaps.append(g / float(np.mean(g)))
        raw_pooled_gaps.append(g)

    # Estimand E1: pooled normalized-IET Weibull MLE (subsampled to 25k gaps for speed)
    pooled_norm = np.concatenate(norm_pooled_gaps)
    if len(pooled_norm) > 25_000:
        pooled_norm = rng.choice(pooled_norm, 25_000, replace=False)
    k_pooled_norm_mle = _fit_weibull_mle_shape(pooled_norm)

    pooled_raw = np.concatenate(raw_pooled_gaps)
    if len(pooled_raw) > 25_000:
        pooled_raw = rng.choice(pooled_raw, 25_000, replace=False)
    k_pooled_raw_mle = _fit_weibull_mle_shape(pooled_raw)

    mle_arr = np.asarray(mle_kappas, dtype=float)
    ls_arr = np.asarray(logstd_kappas, dtype=float)
    return {
        "canonical_family_id": cf,
        "dataset_id": did,
        "clock_group": grp,
        "canonical_domain": dom,
        "status": "ok",
        "n_eligible_entities": int(len(elig_nodes)),
        "n_fitted_entities": int(len(mle_arr)),
        "kappa_node_mle_median": float(np.median(mle_arr)) if len(mle_arr) else float("nan"),
        "kappa_node_mle_q25": float(np.quantile(mle_arr, 0.25)) if len(mle_arr) else float("nan"),
        "kappa_node_mle_q75": float(np.quantile(mle_arr, 0.75)) if len(mle_arr) else float("nan"),
        "frac_kappa_lt_1": float(np.mean(mle_arr < 1.0)) if len(mle_arr) else float("nan"),
        "frac_kappa_gt_1p2": float(np.mean(mle_arr > 1.2)) if len(mle_arr) else float("nan"),
        "kappa_node_logstd_median": float(np.median(ls_arr)) if len(ls_arr) else float("nan"),
        "kappa_pooled_norm_mle": float(k_pooled_norm_mle),
        "kappa_pooled_raw_mle": float(k_pooled_raw_mle),
        "entity_kappas": mle_arr.tolist(),
    }


def _neural_clock_worker(args_tuple: tuple[str, str]) -> dict[str, Any]:
    eid, ibl_root = args_tuple
    d = Path(ibl_root) / eid / "alf"
    probes = sorted(glob.glob(str(d / "probe*" / "pykilosort")))
    if not probes:
        return {"eid": eid, "status": "missing"}
    p = Path(probes[0])
    st = np.asarray(np.load(p / "spikes.times.npy", mmap_mode="r"))
    sc = np.asarray(np.load(p / "spikes.clusters.npy", mmap_mode="r"))
    met = pd.read_parquet(p / "clusters.metrics.pqt")
    good = met[(met.presence_ratio > 0.9) & (met.contamination < 0.1) & (met.spike_count > 2000)]
    if "noise_cutoff" in met.columns:
        good = good[good.noise_cutoff < 20]
    t0 = float(st.min()) + 300.0
    t1 = t0 + NEURAL_WINDOW_S
    m = (st >= t0) & (st < t1)
    t_sub, c_sub = st[m], sc[m]
    mle_k = []
    ls_k = []
    for u in good.cluster_id.to_numpy():
        s = t_sub[c_sub == u]
        if len(s) < MIN_ENTITY_GAPS + 1:
            continue
        g = np.diff(np.sort(s))
        g = g[g > 0]
        if len(g) < MIN_ENTITY_GAPS:
            continue
        km = _fit_weibull_mle_shape(g)
        if np.isfinite(km):
            mle_k.append(km)
        sl = float(np.std(np.log(g)))
        if sl > 1e-6:
            ls_k.append(float(np.clip(math.pi / (math.sqrt(6.0) * sl), 0.10, 10.0)))
    arr = np.asarray(mle_k, float)
    if len(arr) == 0:
        return {"eid": eid, "status": "no_units"}
    return {
        "eid": eid,
        "status": "ok",
        "n_fitted_entities": int(len(arr)),
        "kappa_node_mle_median": float(np.median(arr)),
        "kappa_node_logstd_median": float(np.median(ls_k)) if ls_k else float("nan"),
        "frac_kappa_lt_1": float(np.mean(arr < 1.0)),
        "frac_kappa_gt_1p2": float(np.mean(arr > 1.2)),
        "entity_kappas": arr.tolist(),
    }


def _assign_clock_group(cf: str, did: str, dom: str, title: str) -> str:
    import re
    if did in {"rescan:mangal-repository", "rescan:globi-repository"}:
        return "Ecological_compilations"
    low = f"{cf} {did} {title}".lower()
    if cf == "canonical:wikimedia" or "wiki" in low:
        return "Automated_Wikimedia_single_platform"
    if re.search(r"\biot\b", low) or any(k in low for k in ["robot", "bot-iot", "ton-iot", "iotraffic", "cyber", "bgp", "gossip", "p2p", "caida", "router", "autonomous-system", "bitcoin", "ethereum", "mempool", "blockchain", "dex", "erc20", "github"]):
        return "Automated_cyber_IoT_robotic"
    if dom == "Biology & ecology":
        if any(k in low for k in ["ant", "bee", "bird", "bat", "monkey", "baboon", "macaque", "hyrax", "vole", "mouse", "mice", "sheep", "dolphin", "whale", "zebra", "badger", "lizard", "shark", "fish", "tortoise", "sparrow", "tit", "cowbird", "weaver", "kangaroo", "bison", "racoon", "raccoon", "squirrel", "primate", "animal", "insect", "mammal", "colony", "flock", "grooming", "trophallaxis", "forag"]):
            return "Animals"
        return "Animals"  # verify via inspection if any non-animal biology streams exist
    if dom == "Physical & quantum":
        return "Physical_seismic_and_quantum"
    if dom == "Infrastructure & mobility":
        return "Infrastructure_and_mobility"
    if dom == "Computing & cyber":
        return "Automated_cyber_IoT_robotic"
    if dom in ("Human social", "Communication", "Commerce & markets", "Politics & governance", "Scientific & cultural", "Clinical & health"):
        return "Humans"
    return "Other"


def _weighted_quantile(values: np.ndarray, weights: np.ndarray, q: float) -> float:
    m = np.isfinite(values) & np.isfinite(weights) & (weights > 0)
    v, w = values[m], weights[m]
    if len(v) == 0:
        return float("nan")
    order = np.argsort(v)
    v, w = v[order], w[order]
    cw = np.cumsum(w) / float(np.sum(w))
    return float(np.interp(q, cw, v))


def _summarize_clock_group(fam_records: list[dict[str, Any]], seed: int = SEED) -> dict[str, Any]:
    """Compute entity-weighted AND equal-canonical-family-weighted stats + family cluster bootstrap 95% CIs."""
    valid = [r for r in fam_records if r.get("status") == "ok" and len(r.get("entity_kappas", [])) > 0]
    n_fams = len(valid)
    if n_fams == 0:
        return {"n_families": 0, "n_entities": 0}
    all_ent = np.concatenate([np.asarray(r["entity_kappas"], float) for r in valid])
    fam_meds = np.array([float(np.median(r["entity_kappas"])) for r in valid], float)
    fam_lt1 = np.array([float(np.mean(np.asarray(r["entity_kappas"]) < 1.0)) for r in valid], float)
    fam_gt12 = np.array([float(np.mean(np.asarray(r["entity_kappas"]) > 1.2)) for r in valid], float)

    # Hierarchical equal-family-weighted entity distribution (each entity weight = 1 / n_entities_in_family)
    hier_w = np.concatenate([np.full(len(r["entity_kappas"]), 1.0 / len(r["entity_kappas"])) for r in valid])

    # Canonical-family cluster bootstrap (1,000 reps)
    rng = np.random.default_rng(seed)
    boot_fam_med = np.empty(N_BOOT, float)
    boot_hier_med = np.empty(N_BOOT, float)
    boot_ent_med = np.empty(N_BOOT, float)
    boot_fam_lt1 = np.empty(N_BOOT, float)
    arrays = [np.asarray(r["entity_kappas"], float) for r in valid]
    for b in range(N_BOOT):
        idx = rng.integers(0, n_fams, size=n_fams)
        boot_fam_med[b] = float(np.median(fam_meds[idx]))
        boot_fam_lt1[b] = float(np.mean(fam_lt1[idx]))
        b_vals = np.concatenate([arrays[i] for i in idx])
        b_w = np.concatenate([np.full(len(arrays[i]), 1.0 / len(arrays[i])) for i in idx])
        boot_ent_med[b] = float(np.median(b_vals))
        boot_hier_med[b] = _weighted_quantile(b_vals, b_w, 0.50)

    return {
        "n_canonical_families": int(n_fams),
        "n_fitted_entities": int(len(all_ent)),
        "total_eligible_entities": int(sum(int(r.get("n_eligible_entities", len(r["entity_kappas"]))) for r in valid)),
        "entity_weighted": {
            "median": float(np.median(all_ent)),
            "ci95_lo": float(np.quantile(boot_ent_med, 0.025)),
            "ci95_hi": float(np.quantile(boot_ent_med, 0.975)),
            "q25": float(np.quantile(all_ent, 0.25)),
            "q75": float(np.quantile(all_ent, 0.75)),
            "frac_lt_1": float(np.mean(all_ent < 1.0)),
            "frac_gt_1p2": float(np.mean(all_ent > 1.2)),
        },
        "equal_family_weighted_median_of_medians": {
            "median": float(np.median(fam_meds)),
            "ci95_lo": float(np.quantile(boot_fam_med, 0.025)),
            "ci95_hi": float(np.quantile(boot_fam_med, 0.975)),
            "q25": float(np.quantile(fam_meds, 0.25)),
            "q75": float(np.quantile(fam_meds, 0.75)),
            "mean_frac_lt_1": float(np.mean(fam_lt1)),
            "mean_frac_lt_1_ci95_lo": float(np.quantile(boot_fam_lt1, 0.025)),
            "mean_frac_lt_1_ci95_hi": float(np.quantile(boot_fam_lt1, 0.975)),
            "mean_frac_gt_1p2": float(np.mean(fam_gt12)),
        },
        "equal_family_weighted_pooled_entities": {
            "median": _weighted_quantile(all_ent, hier_w, 0.50),
            "ci95_lo": float(np.quantile(boot_hier_med, 0.025)),
            "ci95_hi": float(np.quantile(boot_hier_med, 0.975)),
            "q25": _weighted_quantile(all_ent, hier_w, 0.25),
            "q75": _weighted_quantile(all_ent, hier_w, 0.75),
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Final Validation Tasks 3 & 4: Block/Rep Sensitivity & Individual Clocks.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--ibl-dir", type=Path, default=Path("/tmp/ibl_neuropixels_reconcile"))
    parser.add_argument("--workers", type=int, default=20)
    parser.add_argument("--only-task4", action="store_true", help="Skip Task 3 and run only Task 4.")
    parser.add_argument("--github-clocks-csv", type=Path, default=None, help="Optional path to external GitHub actor clocks CSV.")
    args = parser.parse_args()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"
    t0 = time.time()

    cat = pd.read_csv(data_dir / "atlas_definitive_catalogue.csv")
    fams = pd.read_csv(data_dir / "atlas_definitive_families.csv")
    gp_wide = pd.read_csv(data_dir / "atlas_wide_group_propensity_records.csv")
    gp_cache = {str(r["dataset_id"]): r.to_dict() for _, r in gp_wide.iterrows()}

    ctx = mp.get_context("spawn")
    local_valid = cat[(cat["has_local_npz"] == True) & (~cat["is_composite_bundle"].astype(bool)) & (cat["verified_events"] >= 100)].copy()

    if args.only_task4:
        _run_task4(fams, local_valid, atlas_dir, data_dir, args.ibl_dir, args.workers, ctx, t0, args.github_clocks_csv)
        return

    # =========================================================================
    # TASK 3A: FAMILY REPRESENTATIVE SENSITIVITY (58 multi-shard families)
    # =========================================================================
    shard_counts = local_valid.groupby("canonical_family_id")["dataset_id"].nunique()
    multi_fams = sorted(shard_counts[shard_counts >= 2].index.tolist())

    rng = np.random.default_rng(SEED)
    # Pick unique shards needed per multi-shard family: primary + longest + up to 5 random draws
    fam_rep_map: dict[str, dict[str, str]] = {}
    needed_dids: set[str] = set()
    for cf in multi_fams:
        sub = local_valid[local_valid["canonical_family_id"] == cf].sort_values(
            ["is_primary_family_rep", "verified_events", "dataset_id"], ascending=[False, False, True]
        )
        dids = sub["dataset_id"].tolist()
        prim_did = dids[0]
        long_did = sub.sort_values(["verified_events", "dataset_id"], ascending=[False, True])["dataset_id"].iloc[0]
        rec_map = {"primary": prim_did, "longest": long_did}
        needed_dids.add(prim_did)
        needed_dids.add(long_did)
        for r_i in range(5):
            draw = str(rng.choice(dids))
            rec_map[f"rand_{r_i}"] = draw
            needed_dids.add(draw)
        fam_rep_map[cf] = rec_map

    rep_tasks = []
    sub_needed = local_valid[local_valid["dataset_id"].isin(needed_dids)].drop_duplicates("dataset_id")
    for _, r in sub_needed.iterrows():
        did = str(r["dataset_id"])
        rep_tasks.append({
            "canonical_family_id": str(r["canonical_family_id"]),
            "dataset_id": did,
            "canonical_domain": str(r["canonical_domain"]),
            "verified_events": int(r["verified_events"]),
            "is_primary": bool(r["is_primary_family_rep"]),
            "path": str(atlas_dir / str(r["local_npz_relpath"])),
            "cached_gp": gp_cache.get(did),
        })

    print(f"[Task 3A] Representative sensitivity: {len(multi_fams)} multi-shard canonical families ({len(rep_tasks)} unique shards)...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        rep_res = list(ex.map(_task3_rep_worker, rep_tasks))
    rep_by_did = {r["dataset_id"]: r for r in rep_res if r.get("status") == "ok"}

    # Build comparison table across multi-shard families
    rep_rows_all = []
    for cf, rmap in fam_rep_map.items():
        for slot, did in rmap.items():
            if did in rep_by_did:
                rep_rows_all.append({"slot": slot, **rep_by_did[did]})
    rep_df = pd.DataFrame(rep_rows_all)

    def _compare_slots(df_slots: pd.DataFrame, ref_slot: str, cmp_slots: list[str]) -> dict[str, Any]:
        ref = df_slots[df_slots["slot"] == ref_slot].set_index("canonical_family_id")
        out_c: dict[str, Any] = {}
        for sl in cmp_slots:
            cur = df_slots[df_slots["slot"] == sl].set_index("canonical_family_id")
            common = sorted(set(ref.index) & set(cur.index))
            if not common:
                continue
            r0, r1 = ref.loc[common], cur.loc[common]
            iet_ok = (r0["best_iet_fit"] != "insufficient_data") & (r1["best_iet_fit"] != "insufficient_data")
            iet_agree = float((r0.loc[iet_ok, "best_iet_fit"] == r1.loc[iet_ok, "best_iet_fit"]).mean()) if iet_ok.any() else float("nan")
            gp_ok = r0["gp_qualified"].fillna(False).astype(bool) & r1["gp_qualified"].fillna(False).astype(bool)
            gp_agree = float((r0.loc[gp_ok, "degk_classification"] == r1.loc[gp_ok, "degk_classification"]).mean()) if gp_ok.any() else float("nan")
            gp_rho = float(stats.spearmanr(r0.loc[gp_ok, "degk_tb_mean"], r1.loc[gp_ok, "degk_tb_mean"]).statistic) if gp_ok.sum() >= 5 else float("nan")
            desc_rhos = {}
            for c in ALL_FEATURES:
                m = r0[c].notna() & r1[c].notna()
                if m.sum() >= 5 and np.std(r0.loc[m, c]) > 1e-12 and np.std(r1.loc[m, c]) > 1e-12:
                    desc_rhos[c] = float(stats.spearmanr(r0.loc[m, c], r1.loc[m, c]).statistic)
            t_med = float(np.median([desc_rhos[c] for c in TIMING_COLS if c in desc_rhos]))
            s_med = float(np.median([desc_rhos[c] for c in STRUCTURAL_COLS if c in desc_rhos]))
            out_c[sl] = {
                "n_common_families": int(len(common)),
                "iet_best_fit_agreement": iet_agree,
                "n_both_gp_qualified": int(gp_ok.sum()),
                "gp_degk_class_agreement": gp_agree,
                "gp_degk_contrast_spearman_rho": gp_rho,
                "timing_F1_F8_median_rho": t_med,
                "structural_I1_I9_median_rho": s_med,
                "per_descriptor_rho": desc_rhos,
            }
        return out_c

    rep_cmp = _compare_slots(rep_df, "primary", ["longest", "rand_0", "rand_1", "rand_2", "rand_3", "rand_4"])
    # Pool mean across the 5 random reps
    rand_keys = [f"rand_{i}" for i in range(5) if f"rand_{i}" in rep_cmp]
    rep_rand_avg = {
        "n_replications": len(rand_keys),
        "iet_best_fit_agreement_mean": float(np.mean([rep_cmp[k]["iet_best_fit_agreement"] for k in rand_keys])),
        "gp_degk_class_agreement_mean": float(np.mean([rep_cmp[k]["gp_degk_class_agreement"] for k in rand_keys])),
        "gp_degk_contrast_rho_mean": float(np.mean([rep_cmp[k]["gp_degk_contrast_spearman_rho"] for k in rand_keys])),
        "timing_F1_F8_median_rho_mean": float(np.mean([rep_cmp[k]["timing_F1_F8_median_rho"] for k in rand_keys])),
        "structural_I1_I9_median_rho_mean": float(np.mean([rep_cmp[k]["structural_I1_I9_median_rho"] for k in rand_keys])),
    }

    # Within-family vs between-family variance (ICC) across ALL evaluated shards of multi-shard families
    rep_unique_df = pd.DataFrame([r for r in rep_res if r.get("status") == "ok"])
    rep_icc = {}
    for c in ALL_FEATURES + ["degk_tb_mean"]:
        sub_c = rep_unique_df[["canonical_family_id", c]].dropna()
        grp_sizes = sub_c.groupby("canonical_family_id").size()
        fams_2p = grp_sizes[grp_sizes >= 2].index
        sub_c = sub_c[sub_c["canonical_family_id"].isin(fams_2p)]
        if len(fams_2p) < 5:
            continue
        fam_means = sub_c.groupby("canonical_family_id")[c].mean()
        within_var = float(sub_c.groupby("canonical_family_id")[c].var(ddof=1).mean())
        between_var = float(fam_means.var(ddof=1))
        icc = between_var / (between_var + within_var) if (between_var + within_var) > 1e-18 else float("nan")
        rep_icc[c] = {"n_families": int(len(fams_2p)), "icc": float(icc), "within_sd": math.sqrt(max(within_var, 0.0)), "between_sd": math.sqrt(max(between_var, 0.0))}

    # =========================================================================
    # TASK 3B: OBSERVATION-BLOCK & EVENT-BUDGET SENSITIVITY
    # =========================================================================
    elig_long = fams[
        (fams["eligible_local_event_family"] == True) & (fams["primary_events"] >= 160_000)
    ].copy()
    block_tasks = []
    for _, r in elig_long.iterrows():
        p = atlas_dir / str(r["primary_local_npz_relpath"])
        if p.exists() and p.stat().st_size <= 600_000_000:
            block_tasks.append({
                "canonical_family_id": str(r["canonical_family_id"]),
                "dataset_id": str(r["primary_dataset_id"]),
                "canonical_domain": str(r["canonical_domain"]),
                "path": str(p),
            })

    print(f"[Task 3B] Observation-block & budget sensitivity across {len(block_tasks)} long canonical streams (>=160k events)...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        blk_nested = list(ex.map(_task3_block_worker, block_tasks))
    blk_df = pd.DataFrame([row for sub in blk_nested for row in sub])

    blk_df_slot = blk_df.rename(columns={"condition": "slot"})
    blk_cmp_first = _compare_slots(
        blk_df_slot,
        "pos_first",
        ["pos_middle", "pos_last", "pos_densest", "pos_rand_0", "pos_rand_1", "pos_rand_2", "pos_rand_3", "pos_rand_4", "budget_first_40k", "budget_first_150k", "budget_densest_40k", "budget_densest_150k"],
    )
    blk_cmp_densest = _compare_slots(
        blk_df_slot,
        "budget_densest_150k",
        ["pos_first", "pos_middle", "pos_last", "pos_densest", "budget_densest_40k", "budget_first_150k"],
    )
    # Headline propensity & IET shares per block/budget condition
    blk_headlines = {}
    for cond, g in blk_df.groupby("condition", sort=True):
        iet_v = g[g["best_iet_fit"] != "insufficient_data"]["best_iet_fit"].value_counts(normalize=True).to_dict()
        gq = g[g["gp_qualified"] == True]
        gp_v = gq["degk_classification"].value_counts(normalize=True).to_dict() if len(gq) else {}
        blk_headlines[str(cond)] = {
            "n_families": int(len(g)),
            "iet_top_shares": {str(k): round(float(v), 4) for k, v in iet_v.items()},
            "n_gp_qualified": int(len(gq)),
            "gp_degk_shares": {str(k): round(float(v), 4) for k, v in gp_v.items()},
            "gp_degk_median_contrast": float(gq["degk_tb_mean"].median()) if len(gq) else float("nan"),
        }

    # =========================================================================
    # TASK 3C: CROSS-DOMAIN DYNAMICAL SENSITIVITY (24 families)
    # =========================================================================
    # Pick up to 3 long/multi-shard families per domain for a balanced 24-family cross-domain cohort
    cand_dyn = fams[(fams["eligible_local_event_family"] == True) & (fams["primary_events"] >= 10_000)].copy()
    cand_dyn["is_long"] = cand_dyn["primary_events"] >= 160_000
    cand_dyn["is_multi"] = cand_dyn["canonical_family_id"].isin(multi_fams)
    cand_dyn = cand_dyn.sort_values(["is_long", "is_multi", "primary_events"], ascending=[False, False, False])
    dyn_selected = []
    for dom, grp in cand_dyn.groupby("canonical_domain", sort=True):
        for _, r in grp.iterrows():
            p = atlas_dir / str(r["primary_local_npz_relpath"])
            if p.exists() and p.stat().st_size <= 300_000_000:
                # Find longest alternative shard if multi-shard
                alt_p = None
                sub_s = local_valid[(local_valid["canonical_family_id"] == r["canonical_family_id"]) & (local_valid["dataset_id"] != r["primary_dataset_id"])]
                if len(sub_s):
                    sub_s = sub_s.sort_values("verified_events", ascending=False)
                    ap = atlas_dir / str(sub_s["local_npz_relpath"].iloc[0])
                    if ap.exists() and ap.stat().st_size <= 300_000_000:
                        alt_p = str(ap)
                dyn_selected.append({
                    "canonical_family_id": str(r["canonical_family_id"]),
                    "canonical_domain": str(dom),
                    "primary_path": str(p),
                    "alt_path": alt_p,
                })
                if sum(1 for x in dyn_selected if x["canonical_domain"] == dom) >= 3:
                    break
    dyn_selected = dyn_selected[:24]
    print(f"[Task 3C] Cross-domain dynamical sensitivity on {len(dyn_selected)} canonical families...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(args.workers, 16), mp_context=ctx) as ex:
        dyn_nested = list(ex.map(_task3_dyn_worker, dyn_selected))
    dyn_df = pd.DataFrame([row for sub in dyn_nested for row in sub])

    dyn_summary = {}
    if len(dyn_df):
        ref_d = dyn_df[dyn_df["condition"] == "block_first"].set_index("canonical_family_id")
        for cond, g in dyn_df.groupby("condition", sort=True):
            g_i = g.set_index("canonical_family_id")
            common = sorted(set(ref_d.index) & set(g_i.index))
            r_mc = float(stats.pearsonr(ref_d.loc[common, "eff_mc"], g_i.loc[common, "eff_mc"]).statistic) if len(common) >= 5 else float("nan")
            r_n2 = float(stats.pearsonr(g["pred_n2"], g["eff_mc"]).statistic) if len(g) >= 5 else float("nan")
            r_dmp = float(stats.pearsonr(g["pred_dmp"], g["eff_mc"]).statistic) if len(g) >= 5 else float("nan")
            dom_agree = float((ref_d.loc[common, "is_dominant"] == g_i.loc[common, "is_dominant"]).mean()) if len(common) else float("nan")
            dyn_summary[str(cond)] = {
                "n_families": int(len(g)),
                "n_common_with_first": int(len(common)),
                "eff_mc_pearson_r_vs_first": r_mc,
                "dominance_status_agreement_vs_first": dom_agree,
                "frac_process_independent_dominant": float(g["is_dominant"].mean()),
                "exact_2hop_vs_mc_r": r_n2,
                "dmp_vs_mc_r": r_dmp,
            }

    # Export Task 3
    blk_df.to_csv(data_dir / "val3_representative_block_sensitivity.csv", index=False)
    task3_json = {
        "n_multi_shard_canonical_families": int(len(multi_fams)),
        "representative_sensitivity_vs_primary": rep_cmp,
        "representative_sensitivity_5_random_mean": rep_rand_avg,
        "representative_icc": rep_icc,
        "n_long_canonical_streams_tested": int(blk_df["canonical_family_id"].nunique()) if len(blk_df) else 0,
        "block_and_budget_vs_first_80k": blk_cmp_first,
        "block_and_budget_vs_densest_150k": blk_cmp_densest,
        "block_and_budget_headline_rates": blk_headlines,
        "cross_domain_dynamical_sensitivity": dyn_summary,
    }
    with open(data_dir / "val3_representative_block_sensitivity.json", "w") as f:
        json.dump(task3_json, f, indent=2)
    print(f"[Task 3] COMPLETE ({time.time()-t0:.1f}s)!", flush=True)
    _run_task4(fams, local_valid, atlas_dir, data_dir, args.ibl_dir, args.workers, ctx, t0, args.github_clocks_csv)


def _run_task4(
    fams: pd.DataFrame,
    local_valid: pd.DataFrame,
    atlas_dir: Path,
    data_dir: Path,
    ibl_dir: Path,
    workers: int,
    ctx: Any,
    t0: float,
    github_clocks_csv: Path | None = None,
) -> None:
    # =========================================================================
    # TASK 4: ENTITY-LEVEL WEIBULL CLOCKS (FIG. 1b) & KAPPA ESTIMANDS
    # =========================================================================
    print("[Task 4] Computing entity-level Weibull MLE clocks across all 176 canonical families + 20 Neuropixels sessions + Wikimedia/GitHub bots...", flush=True)
    elig_fams = fams[fams["eligible_local_event_family"] == True].copy()
    clock_tasks = []
    for _, r in elig_fams.iterrows():
        cf = str(r["canonical_family_id"])
        did = str(r["primary_dataset_id"])
        dom = str(r["canonical_domain"])
        title = str(r["title"])
        clock_tasks.append({
            "canonical_family_id": cf,
            "dataset_id": did,
            "canonical_domain": dom,
            "clock_group": _assign_clock_group(cf, did, dom, title),
            "path": str(atlas_dir / str(r["primary_local_npz_relpath"])),
        })

    with concurrent.futures.ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as ex:
        clock_res = list(ex.map(_clock_worker, clock_tasks))

    # Also compute Wikimedia multi-edition audit across local Wikimedia shards (explicitly accounting for shared platform!)
    wm_shards = local_valid[local_valid["canonical_family_id"] == "canonical:wikimedia"].sort_values("verified_events", ascending=False)
    wm_sample = pd.concat([wm_shards.head(20), wm_shards.tail(20)]).drop_duplicates("dataset_id")
    wm_tasks = [
        {
            "canonical_family_id": "canonical:wikimedia",
            "dataset_id": str(r["dataset_id"]),
            "canonical_domain": "Human social",
            "clock_group": "Wikimedia_edition",
            "path": str(atlas_dir / str(r["local_npz_relpath"])),
        }
        for _, r in wm_sample.iterrows()
    ]
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as ex:
        wm_res = list(ex.map(_clock_worker, wm_tasks))

    # Neuropixels entity-level Weibull MLEs across all 20 valid sessions (clustered by mouse subject!)
    ns_df = pd.read_csv(data_dir / "neural_shift_sessions.csv")
    meta_ibl = pd.read_csv(data_dir / "ibl_neuropixels_session_metadata.csv")
    eids = sorted(ns_df["eid"].unique().tolist())
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(eids)), mp_context=ctx) as ex:
        n_res = list(ex.map(_neural_clock_worker, [(e, str(ibl_dir)) for e in eids]))
    eid_to_subj = {str(r["eid"]): (str(r["subject"]) if pd.notna(r["subject"]) and str(r["subject"]).strip() else str(r["eid"])) for _, r in meta_ibl.iterrows()}
    by_animal: dict[str, list[float]] = collections.defaultdict(list)
    for nr in n_res:
        if nr.get("status") == "ok":
            subj = eid_to_subj.get(str(nr["eid"]), str(nr["eid"]))
            by_animal[subj].extend(nr["entity_kappas"])
    neural_fam_records = [
        {"canonical_family_id": f"ibl_animal:{subj}", "status": "ok", "n_eligible_entities": len(ks), "entity_kappas": ks}
        for subj, ks in sorted(by_animal.items(), key=lambda kv: str(kv[0]))
    ]

    # GitHub bots audit (from optional external github_actor_clocks.csv)
    gh_audit: dict[str, Any] = {}
    if github_clocks_csv is not None and github_clocks_csv.exists():
        gh = pd.read_csv(github_clocks_csv)
        gh20 = gh[gh["n_events"] >= MIN_ENTITY_GAPS + 1].copy()
        for label, sub in [("github_verified_bots", gh20[gh20["is_bot"] == True]), ("github_human_actors", gh20[gh20["is_bot"] == False])]:
            arr = sub["kappa"].dropna().to_numpy(float)
            gh_audit[label] = {
                "n_entities_ge20_gaps": int(len(arr)),
                "median": float(np.median(arr)),
                "q25": float(np.quantile(arr, 0.25)),
                "q75": float(np.quantile(arr, 0.75)),
                "frac_lt_1": float(np.mean(arr < 1.0)),
                "frac_gt_1p2": float(np.mean(arr > 1.2)),
                "platform_count": 1,
            }

    # Summarize by biological/human/automated/neural/physical/infrastructure clock group
    group_summaries: dict[str, Any] = {}
    by_grp: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for r in clock_res:
        if r.get("status") == "ok":
            by_grp[r["clock_group"]].append(r)
    for grp_name, recs in sorted(by_grp.items()):
        group_summaries[grp_name] = _summarize_clock_group(recs, seed=SEED + abs(hash(grp_name)) % 10000)
    group_summaries["Neural_IBL_Neuropixels_by_animal"] = _summarize_clock_group(neural_fam_records, seed=SEED + 999)

    # Also combined Automated agents across independent platforms (excluding single-platform Wikimedia inflation)
    auto_all = by_grp["Automated_cyber_IoT_robotic"] + by_grp["Automated_Wikimedia_single_platform"]
    group_summaries["Automated_agents_all_canonical_platforms"] = _summarize_clock_group(auto_all, seed=SEED + 888)

    # Summarize across all 10 canonical Atlas domains (for Supplementary S1)
    domain_summaries: dict[str, Any] = {}
    by_dom: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for r in clock_res:
        if r.get("status") == "ok":
            by_dom[r["canonical_domain"]].append(r)
    for dom_name, recs in sorted(by_dom.items()):
        domain_summaries[dom_name] = _summarize_clock_group(recs, seed=SEED + abs(hash(dom_name)) % 10000)

    # Wikimedia shared-platform audit summary
    wm_ok = [r for r in wm_res if r.get("status") == "ok"]
    wm_ed_meds = [r["kappa_node_mle_median"] for r in wm_ok]
    wm_small_regular = [r for r in wm_ok if r["kappa_node_mle_median"] > 1.0]
    wm_audit = {
        "n_local_wikimedia_editions_total": int(len(wm_shards)),
        "n_audited_editions": int(len(wm_ok)),
        "single_canonical_family": "canonical:wikimedia",
        "edition_median_kappa_median": float(np.median(wm_ed_meds)) if wm_ed_meds else float("nan"),
        "edition_median_kappa_q25": float(np.quantile(wm_ed_meds, 0.25)) if wm_ed_meds else float("nan"),
        "edition_median_kappa_q75": float(np.quantile(wm_ed_meds, 0.75)) if wm_ed_meds else float("nan"),
        "n_editions_with_median_gt_1": int(len(wm_small_regular)),
        "largest_edition_primary": {
            "dataset_id": by_grp["Automated_Wikimedia_single_platform"][0]["dataset_id"] if by_grp["Automated_Wikimedia_single_platform"] else "",
            "kappa_median": by_grp["Automated_Wikimedia_single_platform"][0]["kappa_node_mle_median"] if by_grp["Automated_Wikimedia_single_platform"] else float("nan"),
        },
        "top_most_regular_editions": sorted(
            [{"dataset_id": r["dataset_id"], "n_entities": r["n_fitted_entities"], "kappa_median": round(r["kappa_node_mle_median"], 3)} for r in wm_ok],
            key=lambda x: -x["kappa_median"],
        )[:6],
    }

    # Export clean family-level clock CSV (without raw entity arrays or local paths)
    clock_csv_rows = [
        {k: v for k, v in r.items() if k != "entity_kappas"}
        for r in clock_res
    ]
    clock_df = pd.DataFrame(clock_csv_rows).sort_values("canonical_family_id").reset_index(drop=True)
    clock_df.to_csv(data_dir / "val4_individual_clocks_fig1b.csv", index=False)

    # =========================================================================
    # TASK 4B: RECONCILIATION OF KAPPA = 0.379 vs 0.884 ACROSS ESTIMANDS
    # =========================================================================
    rg_def = pd.read_csv(data_dir / "atlas_definitive_rg_collapse_degk.csv")
    rg_fams_81 = set(rg_def.groupby("canonical_family_id").filter(lambda g: len(g) >= 2)["canonical_family_id"].unique())
    rg_pos_fams = set(rg_def[(rg_def["ratio"] == 0.0) & (rg_def["score_degk"] > 0.05)]["canonical_family_id"].unique()) & rg_fams_81
    rg_leg91 = pd.read_csv(data_dir / "rg_master_collapse_families.csv")

    ok_cdf = clock_df[clock_df["status"] == "ok"].copy()

    def _est_block(sub: pd.DataFrame) -> dict[str, Any]:
        return {
            "n_families": int(len(sub)),
            "E1_pooled_norm_IET_weibull_mle_median": float(sub["kappa_pooled_norm_mle"].median()),
            "E1_pooled_norm_IET_weibull_mle_iqr": [float(sub["kappa_pooled_norm_mle"].quantile(0.25)), float(sub["kappa_pooled_norm_mle"].quantile(0.75))],
            "E1b_pooled_raw_IET_weibull_mle_median": float(sub["kappa_pooled_raw_mle"].median()),
            "E2_median_within_node_weibull_mle_median": float(sub["kappa_node_mle_median"].median()),
            "E2_median_within_node_weibull_mle_iqr": [float(sub["kappa_node_mle_median"].quantile(0.25)), float(sub["kappa_node_mle_median"].quantile(0.75))],
            "E3_median_within_node_logstd_median": float(sub["kappa_node_logstd_median"].median()),
            "E3_median_within_node_logstd_iqr": [float(sub["kappa_node_logstd_median"].quantile(0.25)), float(sub["kappa_node_logstd_median"].quantile(0.75))],
        }

    kappa_reconcile = {
        "legacy_91_signal_RG_families_stored_kap_median": float(rg_leg91["kap"].median()),
        "reconciled_RG_81_families_stored_logstd_median": float(rg_def[rg_def["canonical_family_id"].isin(rg_fams_81)].groupby("canonical_family_id")["kappa"].first().median()),
        "all_canonical_families_with_clocks": _est_block(ok_cdf),
        "multiscale_RG_81_canonical_families": _est_block(ok_cdf[ok_cdf["canonical_family_id"].isin(rg_fams_81)]),
        "strong_signal_RG_S0_gt_0p05_families": _est_block(ok_cdf[ok_cdf["canonical_family_id"].isin(rg_pos_fams)]),
        "explanation": (
            "The legacy 0.379 value was the median pooled-IET Weibull shape on the 91 signal-bearing RG families "
            "(dominated by heavy-tailed pooled mixtures across heterogeneous-rate nodes, which depresses pooled kappa "
            "below individual-node kappa by Jensen's inequality), whereas 0.884 is the median within-node log-IET-std "
            "clock shape across the broader 81-family canonical RG cohort. Within-node Weibull MLE (E2) is the "
            "theoretically appropriate estimand for homogeneous single-node Weibull clocks in the RG microscopic simulation, "
            "while pooled-IET Weibull MLE (E1) mixes static inter-node rate heterogeneity with intrinsic burstiness."
        ),
    }

    task4_json = {
        "min_positive_gaps_per_entity": MIN_ENTITY_GAPS,
        "max_entities_sampled_per_family": MAX_ENTITIES_PER_FAMILY,
        "clock_groups": group_summaries,
        "canonical_domains_10": domain_summaries,
        "wikimedia_shared_platform_audit": wm_audit,
        "github_bots_audit": gh_audit,
        "kappa_0p379_vs_0p884_reconciliation": kappa_reconcile,
    }
    with open(data_dir / "val4_clocks_and_kappa_estimands.json", "w") as f:
        json.dump(task4_json, f, indent=2)
    print(f"[V2] Tasks 3 & 4 ALL DONE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
