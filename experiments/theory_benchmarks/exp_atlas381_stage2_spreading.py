#!/usr/bin/env python3
"""Atlas-381 Programme — Stage 2: Full-Cohort Collective Spreading, Certified Bounds & Scaling.

Implements Sections 3 & 9 of the Atlas-381 Dynamical Experimental Programme across ALL
scientifically eligible networks of the frozen 381-network structural Atlas cohort
(348 eligible networks spanning 149 canonical families at D=10*mu, p=0.20):

  1. Strict-time (tie-safe, zero hyperedge cardinality truncation) evaluation of ALL 8
     spreading methods on IDENTICAL sampled (window, source) pairs and IDENTICAL
     timestamp-shuffled references:
       - Monte Carlo SI (adaptive stopping to relative SE <= 0.015, R_mc in [20, 60])
       - Exact 1-hop (1 + G_1)
       - Exact 2-hop (1 + G_1 + G_2^{net,exact}, parameter-free)
       - Tree 2-hop (1 + G_1 + G_2^{tree}, quantifying path redundancy)
       - Uncapped finite-N continuation (r2_cap=None) & G3-tree closure
       - Frozen Cap-4 continuation (r2_cap=4.0, strictly unfitted/unretuned)
       - Strict-time Temporal DMP (Koher et al. PRX 2019)
       - Certified exact lower & Boole-monotone upper bounds (N_2^{exact} <= E[N_SI] <= N_UB)
  2. Uniform exact node-count units (including initial infected source +1) and uniform
     sign convention Delta_sp = log(N_shuf / N_orig) (>0 native suppression, <0 native
     acceleration), with all 6 mandatory numerical consistency checks logged per row.
  3. Explicit separation of native dyadic vs. native higher-order pairwise-clique vs.
     native higher-order non-pairwise group-event models (group-unit & 2-active quorum),
     plus strict-time vs. legacy tie-chaining comparison on tied streams.
  4. Sensitivity grid across p in {0.05, 0.20, 0.50} (at D=10*mu) and D/mu in {1, 10, 100}
     (at p=0.20), quantifying certified sign coverage by horizon, p, and network structure.
  5. Computational scaling & convergence benchmark (Section 9) across event budgets
     E_max in {40k, 150k, 400k, 1M} and sampling convergence over windows, sources,
     shuffles, and MC draws.

Outputs:
    data/atlas381_spreading.csv
    data/atlas381_certified_bounds.csv
    data/atlas381_runtime_convergence.csv
    data/atlas381_spreading_summary.json
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import multiprocessing as mp
import sys
import time
import tracemalloc
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import stats

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "atlas_toolkit"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas_contiguous import (  # noqa: E402
    load_fast_contiguous_csr,
)
from temporal_curvature.paths import get_paths  # noqa: E402
from temporal_curvature.shards import compute_mu, timestamp_shuffle  # noqa: E402
from temporal_curvature.strict_time import (  # noqa: E402
    contagion_group_unit_strict,
    contagion_simple_strict,
    exact_twohop_and_bounds_strict,
    temporal_dmp_si_strict,
)
from temporal_curvature.twohop import (  # noqa: E402
    contagion_simple as contagion_simple_legacy,
    finite_n_closure,
    n_master_exact_g3,
)

SEED = 20261212
DEFAULT_MAX_EVENTS = 150_000
MAX_PAIR_OPS = 50_000_000
PER_NETWORK_WALL_LIMIT_SEC = 120.0
N_BOOT = 1_000

# (D/mu, p, is_primary) evaluation grid for Stage 2
GRID_CONDITIONS = [
    (10.0, 0.20, True),
    (10.0, 0.05, False),
    (10.0, 0.50, False),
    (1.0, 0.20, False),
    (100.0, 0.20, False),
]


def _select_matched_windows(
    t_orig: np.ndarray,
    shuf_times: list[np.ndarray],
    deadline: float,
    n_win: int,
    seed: int,
    min_ev: int = 12,
) -> np.ndarray:
    """Select window start timestamps valid in BOTH native and ALL shuffled realizations."""
    n_ev = len(t_orig)
    t_end = float(t_orig[-1])
    if n_ev < min_ev or t_end - float(t_orig[0]) < deadline:
        return np.empty(0, dtype=np.float64)
    step = max(1, n_ev // 3000)
    cand_t0: list[float] = []
    for i in range(0, n_ev, step):
        t0 = float(t_orig[i])
        if t0 + deadline > t_end:
            break
        hi_o = int(np.searchsorted(t_orig, t0 + deadline, side="right"))
        if hi_o - i < min_ev:
            continue
        ok_all = True
        for ts in shuf_times:
            lo_s = int(np.searchsorted(ts, t0, side="left"))
            hi_s = int(np.searchsorted(ts, t0 + deadline, side="right"))
            if hi_s - lo_s < max(6, min_ev // 2):
                ok_all = False
                break
        if ok_all:
            cand_t0.append(t0)
    if len(cand_t0) < 4:
        return np.empty(0, dtype=np.float64)
    rng = np.random.default_rng(seed)
    idx = np.sort(rng.choice(len(cand_t0), size=min(n_win, len(cand_t0)), replace=False))
    return np.asarray([cand_t0[j] for j in idx], dtype=np.float64)


def _eval_single_condition(
    time_arr: np.ndarray,
    ptr_arr: np.ndarray,
    flat_arr: np.ndarray,
    n: int,
    mu: float,
    shufs: list[tuple[np.ndarray, np.ndarray, np.ndarray]],
    d_mult: float,
    p: float,
    n_win: int = 20,
    n_src: int = 6,
    mc_init: int = 20,
    mc_max: int = 60,
    rel_se_target: float = 0.015,
    seed: int = SEED,
    run_higher_order_nonpairwise: bool = False,
    run_legacy_tie_check: bool = False,
    wall_deadline: float | None = None,
    track_memory: bool = False,
    checkpoint=None,
    pair_limit: int = MAX_PAIR_OPS,
) -> dict[str, Any]:
    """Evaluate all 8 spreading methods on identical matched windows/sources for one (D/mu, p)."""
    deadline = d_mult * mu
    shuf_times = [s[0] for s in shufs]
    t0_list = _select_matched_windows(time_arr, shuf_times, deadline, n_win=n_win, seed=seed + int(d_mult * 100 + p * 1000))
    if len(t0_list) < 4:
        return {"status": "statistically_ineligible", "reason": f"fewer_than_4_matched_windows_d{int(d_mult)}"}

    if track_memory:
        tracemalloc.start()

    # Pre-extract window segments & deterministic source list for orig and each shuffle
    streams: list[tuple[str, int, np.ndarray, np.ndarray, np.ndarray]] = [("orig", 0, time_arr, ptr_arr, flat_arr)]
    for r_i, (st, sp, sf) in enumerate(shufs):
        streams.append(("shuf", r_i, st, sp, sf))

    # Build identical (window_idx, source_idx) task lists
    # Ensure exact matched window validity across orig and every shuffle
    valid_win_indices: list[int] = []
    segs_by_stream: dict[tuple[str, int], dict[int, tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]]] = {}
    for kind, r_i, tt, pp, ff in streams:
        segs_by_stream[(kind, r_i)] = {}

    for w_idx, t0 in enumerate(t0_list):
        win_ok = True
        tmp_segs = {}
        for kind, r_i, tt, pp, ff in streams:
            lo = int(np.searchsorted(tt, t0, side="left"))
            hi = int(np.searchsorted(tt, t0 + deadline, side="right"))
            if hi - lo < 4:
                win_ok = False
                break
            seg_t = tt[lo:hi] - t0
            seg_ptr = pp[lo : hi + 1] - pp[lo]
            seg_flat = ff[pp[lo] : pp[hi]]
            # Initial active nodes in [0, min(mu, 0.25*deadline)] (at least first event)
            init_cut = min(mu, max(0.25 * deadline, 1e-9))
            first = min(max(1, int(np.searchsorted(seg_t, init_cut, side="right"))), len(seg_ptr) - 1)
            active = np.unique(seg_flat[: seg_ptr[first]])
            if len(active) == 0:
                win_ok = False
                break
            tmp_segs[(kind, r_i)] = (seg_t, seg_ptr, seg_flat, active)
        if win_ok:
            valid_win_indices.append(w_idx)
            for key_s, val_s in tmp_segs.items():
                segs_by_stream[key_s][w_idx] = val_s

    if len(valid_win_indices) < 4:
        if track_memory:
            tracemalloc.stop()
        return {"status": "statistically_ineligible", "reason": f"fewer_than_4_active_windows_d{int(d_mult)}"}

    res_by_kind: dict[str, dict[str, Any]] = {}
    t_exact_tot = 0.0
    t_dmp_tot = 0.0
    t_mc_tot = 0.0

    for kind in ("orig", "shuf"):
        reps = [0] if kind == "orig" else list(range(len(shufs)))
        m1_l, g1_l, g2t_l, g2ex_l, g3t_l = [], [], [], [], []
        n2_l, nub_l, nubf_l, nuba_l = [], [], [], []
        dmp_l = []
        # Store per-pair MC draw lists so adaptive stopping can append draws identically
        pair_meta: list[tuple[np.ndarray, np.ndarray, np.ndarray, int, int]] = []
        mc_pair_sums: list[float] = []
        mc_pair_counts: list[int] = []
        grp0_l: list[float] = []
        grp1_l: list[float] = []
        leg_l: list[float] = []

        # Allocate initial MC draws per pair so total MC budget is balanced between orig and pooled shufs
        mc_per_pair_init = mc_init if kind == "orig" else max(8, int(math.ceil(mc_init / max(1, len(reps)))))

        for r_i in reps:
            for w_pos, w_idx in enumerate(valid_win_indices):
                if wall_deadline is not None and time.perf_counter() > wall_deadline:
                    if track_memory:
                        tracemalloc.stop()
                    return {"status": "computationally_unresolved", "reason": "wall_clock_timeout"}
                seg_t, seg_ptr, seg_flat, active = segs_by_stream[(kind, r_i)][w_idx]
                for c_idx in range(n_src):
                    s_seed = seed + 10007 * r_i + 1009 * w_pos + c_idx
                    source = int(np.random.default_rng(s_seed).choice(active))

                    if checkpoint is not None:
                        key = (kind, r_i, w_pos, c_idx)
                        rec = checkpoint.pair(key, seg_t, seg_ptr, seg_flat, n, deadline, source,
                                              s_seed, p, pair_limit, mc_per_pair_init,
                                              run_higher_order_nonpairwise, run_legacy_tie_check)
                        m1,g1,g2t,g2ex,g3t,n2,nub,nubf,nuba = rec["exact"]
                        m1_l.append(m1); g1_l.append(g1); g2t_l.append(g2t)
                        g2ex_l.append(g2ex); g3t_l.append(g3t)
                        n2_l.append(n2); nub_l.append(nub); nubf_l.append(nubf); nuba_l.append(nuba)
                        dmp_l.append(rec["dmp"])
                        pair_meta.append((seg_t, seg_ptr, seg_flat, source, s_seed))
                        mc_pair_sums.append(rec["mc"])
                        mc_pair_counts.append(mc_per_pair_init)
                        if run_higher_order_nonpairwise:
                            grp0_l.append(rec["group"][0]); grp1_l.append(rec["group"][1])
                        if run_legacy_tie_check:
                            leg_l.append(rec["legacy"])
                        t_exact_tot += rec["cost"]["exact"]
                        t_dmp_tot += rec["cost"]["dmp"]
                        t_mc_tot += rec["cost"]["mc"]
                        continue
                    # 1. Exact 1-hop, 2-hop, tree, 3-hop & certified upper bounds (fused strict-time!)
                    t0_c = time.perf_counter()
                    m1, g1, g2t, g2ex, g3t, n2, nub, nubf, nuba = exact_twohop_and_bounds_strict(
                        seg_t, seg_ptr, seg_flat, n, deadline, source, p, pair_limit
                    )
                    t_exact_tot += time.perf_counter() - t0_c
                    if not np.isfinite(n2) or not np.isfinite(nub):
                        if track_memory:
                            tracemalloc.stop()
                        return {"status": "computationally_unresolved", "reason": "exact_twohop_pair_ops_budget_exceeded"}

                    # 2. Strict-time Temporal DMP
                    t0_d = time.perf_counter()
                    dmp_r = temporal_dmp_si_strict(seg_t, seg_ptr, seg_flat, n, deadline, source, p, pair_limit)
                    t_dmp_tot += time.perf_counter() - t0_d
                    if not np.isfinite(dmp_r):
                        if track_memory:
                            tracemalloc.stop()
                        return {"status": "computationally_unresolved", "reason": "dmp_pair_ops_budget_exceeded"}

                    # 3. Strict-time Monte Carlo SI (initial batch)
                    t0_m = time.perf_counter()
                    s_mc = 0.0
                    for draw_i in range(mc_per_pair_init):
                        s_mc += float(
                            contagion_simple_strict(seg_t, seg_ptr, seg_flat, n, p, deadline, source, s_seed + 99991 * draw_i)
                        )
                    t_mc_tot += time.perf_counter() - t0_m

                    m1_l.append(m1); g1_l.append(g1); g2t_l.append(g2t)
                    g2ex_l.append(g2ex); g3t_l.append(g3t)
                    n2_l.append(n2); nub_l.append(nub); nubf_l.append(nubf); nuba_l.append(nuba)
                    dmp_l.append(dmp_r)
                    pair_meta.append((seg_t, seg_ptr, seg_flat, source, s_seed))
                    mc_pair_sums.append(s_mc)
                    mc_pair_counts.append(mc_per_pair_init)

                    # Optional separate non-pairwise higher-order group-event models
                    if run_higher_order_nonpairwise:
                        g0_s = 0.0
                        g1_s = 0.0
                        n_ho_draws = 10 if kind == "orig" else 4
                        for draw_i in range(n_ho_draws):
                            g0_s += float(contagion_group_unit_strict(seg_t, seg_ptr, seg_flat, n, p, deadline, source, s_seed + 77711 * draw_i, 0))
                            g1_s += float(contagion_group_unit_strict(seg_t, seg_ptr, seg_flat, n, p, deadline, source, s_seed + 88813 * draw_i, 1))
                        grp0_l.append(g0_s / n_ho_draws)
                        grp1_l.append(g1_s / n_ho_draws)

                    # Optional legacy event-order tie-chaining comparison
                    if run_legacy_tie_check:
                        lg_s = 0.0
                        n_lg_draws = 10 if kind == "orig" else 4
                        for draw_i in range(n_lg_draws):
                            lg_s += float(contagion_simple_legacy(seg_t, seg_ptr, seg_flat, n, p, deadline, source, s_seed + 66601 * draw_i))
                        leg_l.append(lg_s / n_lg_draws)

        # Adaptive MC stopping: check MC relative SE across pairs; add draws up to mc_max if needed
        mc_means = np.asarray([s / c for s, c in zip(mc_pair_sums, mc_pair_counts)], dtype=np.float64)
        mean_mc = float(np.mean(mc_means))
        se_mc = float(np.std(mc_means, ddof=1) / math.sqrt(len(mc_means))) if len(mc_means) > 1 else 0.0
        # Also check pure Monte Carlo draw-noise SE vs N2/UB boundary proximity
        n2_m_tmp = float(np.mean(n2_l))
        nub_m_tmp = float(np.mean(nub_l))
        cur_draws = mc_per_pair_init
        max_draws_kind = mc_max if kind == "orig" else max(20, int(math.ceil(mc_max / max(1, len(reps)))))
        while cur_draws < max_draws_kind and (
            (se_mc / max(mean_mc, 1.0) > rel_se_target)
            or (mean_mc < n2_m_tmp - 1e-6)
            or (mean_mc > nub_m_tmp + 1e-6)
        ):
            if wall_deadline is not None and time.perf_counter() > wall_deadline:
                if checkpoint is not None:
                    raise TimeoutError("wall_clock_timeout_adaptive_mc")
                break
            add_d = min(20, max_draws_kind - cur_draws)
            t0_m = time.perf_counter()
            for pi, (seg_t, seg_ptr, seg_flat, source, s_seed) in enumerate(pair_meta):
                if checkpoint is not None:
                    extra, elapsed = checkpoint.extra(kind, pi, cur_draws, add_d, seg_t, seg_ptr,
                                                      seg_flat, n, p, deadline, source, s_seed)
                    mc_pair_sums[pi] += extra
                    mc_pair_counts[pi] += add_d
                    t_mc_tot += elapsed
                    continue
                s_extra = 0.0
                for off in range(add_d):
                    d_i = cur_draws + off
                    s_extra += float(contagion_simple_strict(seg_t, seg_ptr, seg_flat, n, p, deadline, source, s_seed + 99991 * d_i))
                mc_pair_sums[pi] += s_extra
                mc_pair_counts[pi] += add_d
            if checkpoint is None:
                t_mc_tot += time.perf_counter() - t0_m
            cur_draws += add_d
            mc_means = np.asarray([s / c for s, c in zip(mc_pair_sums, mc_pair_counts)], dtype=np.float64)
            mean_mc = float(np.mean(mc_means))
            se_mc = float(np.std(mc_means, ddof=1) / math.sqrt(len(mc_means))) if len(mc_means) > 1 else 0.0

        m1_m = float(np.mean(m1_l))
        g1_m = float(np.mean(g1_l))
        g2t_m = float(np.mean(g2t_l))
        g2ex_m = float(np.mean(g2ex_l))
        g3t_m = float(np.mean(g3t_l))
        n2_m = float(np.mean(n2_l))
        nub_m = float(np.mean(nub_l))
        nubf_m = float(np.mean(nubf_l))
        nuba_m = float(np.mean(nuba_l))
        dmp_m = float(np.mean(dmp_l))

        res_by_kind[kind] = {
            "n_windows": int(len(valid_win_indices)),
            "n_pairs_per_rep": int(len(valid_win_indices) * n_src),
            "n_reps": int(len(reps)),
            "mc_draws_per_pair": int(cur_draws),
            "mc_total_cascades": int(sum(mc_pair_counts)),
            "m1": m1_m,
            "g1": g1_m,
            "g2_tree": g2t_m,
            "g2_exact": g2ex_m,
            "g3_tree": g3t_m,
            "N1_exact": 1.0 + g1_m,
            "N2_exact": n2_m,
            "N2_tree": 1.0 + g1_m + g2t_m,
            "N2_unsat": 1.0 + m1_m + g2t_m,
            "N_uncap": finite_n_closure(g1_m, g2ex_m, n, r2_cap=None),
            "N_cap4": finite_n_closure(g1_m, g2ex_m, n, r2_cap=4.0),
            "N_g3": n_master_exact_g3(g1_m, g2ex_m, g3t_m, n),
            "N_dmp": dmp_m,
            "N_mc": mean_mc,
            "N_mc_se": se_mc,
            "N_ub_tight": nub_m,
            "N_ub_f": nubf_m,
            "N_ub_a": nuba_m,
            "N_mc_grp_unit": float(np.mean(grp0_l)) if grp0_l else float("nan"),
            "N_mc_grp_quorum": float(np.mean(grp1_l)) if grp1_l else float("nan"),
            "N_mc_legacy": float(np.mean(leg_l)) if leg_l else float("nan"),
        }

    peak_mem_kb = float("nan")
    if track_memory:
        _, peak_b = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        peak_mem_kb = float(peak_b) / 1024.0

    ro = res_by_kind["orig"]
    rs = res_by_kind["shuf"]

    def _dlog(k: str) -> float:
        vo, vs = ro[k], rs[k]
        if not (np.isfinite(vo) and np.isfinite(vs) and vo > 0 and vs > 0):
            return float("nan")
        return math.log(vs / vo)

    delta_mc = _dlog("N_mc")
    delta_mc_se = math.sqrt((ro["N_mc_se"] / max(ro["N_mc"], 1.0)) ** 2 + (rs["N_mc_se"] / max(rs["N_mc"], 1.0)) ** 2)
    delta_1hop = _dlog("N1_exact")
    delta_2hop = _dlog("N2_exact")
    delta_tree = _dlog("N2_tree")
    delta_unsat = _dlog("N2_unsat")
    delta_uncap = _dlog("N_uncap")
    delta_cap4 = _dlog("N_cap4")
    delta_g3 = _dlog("N_g3")
    delta_dmp = _dlog("N_dmp")

    # Exact 2-hop branching-saturation identity: delta_2hop = S_cone - B_tree
    K_o = ro["N2_exact"] / max(ro["N2_unsat"], 1e-12)
    K_s = rs["N2_exact"] / max(rs["N2_unsat"], 1e-12)
    B_tree = math.log(ro["N2_unsat"] / rs["N2_unsat"])
    S_cone = math.log(K_s / K_o)

    # Certified sign prediction (uniform sign convention: +1 native suppression, -1 native acceleration)
    if ro["N_ub_tight"] < rs["N2_exact"]:
        cert_sign = 1
    elif rs["N_ub_tight"] < ro["N2_exact"]:
        cert_sign = -1
    else:
        cert_sign = 0

    mc_diff = rs["N_mc"] - ro["N_mc"]
    mc_diff_se = math.sqrt(ro["N_mc_se"] ** 2 + rs["N_mc_se"] ** 2)
    mc_sign = 1 if mc_diff > 0 else (-1 if mc_diff < 0 else 0)
    if cert_sign == 0:
        cert_outcome = "uncertified"
    elif cert_sign == mc_sign:
        cert_outcome = "correct_suppression" if cert_sign == 1 else "correct_acceleration"
    else:
        cert_outcome = "apparent_violation"

    # All 6 mandatory numerical consistency checks (Section 3.2)
    chk_win = bool(ro["n_windows"] == rs["n_windows"] and ro["n_pairs_per_rep"] == rs["n_pairs_per_rep"])
    chk_src = bool(
        min(
            ro["N1_exact"], ro["N2_exact"], ro["N_mc"], ro["N_dmp"], ro["N_ub_tight"],
            rs["N1_exact"], rs["N2_exact"], rs["N_mc"], rs["N_dmp"], rs["N_ub_tight"],
        ) >= 1.0 - 1e-12
    )
    chk_n1_n2 = bool(ro["N1_exact"] <= ro["N2_exact"] + 1e-9 and rs["N1_exact"] <= rs["N2_exact"] + 1e-9)
    # Account for MC sampling uncertainty (4*SE) on sandwich checks
    tol_o = 4.0 * ro["N_mc_se"] + 1e-6
    tol_s = 4.0 * rs["N_mc_se"] + 1e-6
    chk_n2_mc = bool(ro["N2_exact"] <= ro["N_mc"] + tol_o and rs["N2_exact"] <= rs["N_mc"] + tol_s)
    chk_mc_ub = bool(ro["N_mc"] <= ro["N_ub_tight"] + tol_o and rs["N_mc"] <= rs["N_ub_tight"] + tol_s)
    chk_n2_ub = bool(ro["N2_exact"] <= ro["N_ub_tight"] + 1e-12 and rs["N2_exact"] <= rs["N_ub_tight"] + 1e-12)
    chk_bs_id = bool(abs((S_cone - B_tree) - delta_2hop) < 1e-11)

    return {
        "status": "evaluated",
        "reason": "ok",
        "D_over_mu": float(d_mult),
        "p": float(p),
        "n_windows_matched": int(ro["n_windows"]),
        "n_pairs_per_rep": int(ro["n_pairs_per_rep"]),
        "n_shuf_reps": int(rs["n_reps"]),
        "mc_draws_orig_per_pair": int(ro["mc_draws_per_pair"]),
        "mc_draws_shuf_per_pair": int(rs["mc_draws_per_pair"]),
        "mc_total_cascades": int(ro["mc_total_cascades"] + rs["mc_total_cascades"]),
        # Raw node counts (incl. initial infected source +1)
        "m1_orig": ro["m1"], "m1_shuf": rs["m1"],
        "g1_orig": ro["g1"], "g1_shuf": rs["g1"],
        "g2_tree_orig": ro["g2_tree"], "g2_tree_shuf": rs["g2_tree"],
        "g2_exact_orig": ro["g2_exact"], "g2_exact_shuf": rs["g2_exact"],
        "g3_tree_orig": ro["g3_tree"], "g3_tree_shuf": rs["g3_tree"],
        "N1_exact_orig": ro["N1_exact"], "N1_exact_shuf": rs["N1_exact"],
        "N2_exact_orig": ro["N2_exact"], "N2_exact_shuf": rs["N2_exact"],
        "N2_tree_orig": ro["N2_tree"], "N2_tree_shuf": rs["N2_tree"],
        "N2_unsat_orig": ro["N2_unsat"], "N2_unsat_shuf": rs["N2_unsat"],
        "N_uncap_orig": ro["N_uncap"], "N_uncap_shuf": rs["N_uncap"],
        "N_cap4_orig": ro["N_cap4"], "N_cap4_shuf": rs["N_cap4"],
        "N_g3_orig": ro["N_g3"], "N_g3_shuf": rs["N_g3"],
        "N_dmp_orig": ro["N_dmp"], "N_dmp_shuf": rs["N_dmp"],
        "N_mc_orig": ro["N_mc"], "N_mc_shuf": rs["N_mc"],
        "N_mc_se_orig": ro["N_mc_se"], "N_mc_se_shuf": rs["N_mc_se"],
        "N_ub_tight_orig": ro["N_ub_tight"], "N_ub_tight_shuf": rs["N_ub_tight"],
        "N_ub_f_orig": ro["N_ub_f"], "N_ub_f_shuf": rs["N_ub_f"],
        "N_ub_a_orig": ro["N_ub_a"], "N_ub_a_shuf": rs["N_ub_a"],
        "U_orig": ro["N_ub_tight"] - ro["N2_exact"],
        "U_shuf": rs["N_ub_tight"] - rs["N2_exact"],
        # Uniform log-ratio contrasts Delta_sp = log(N_shuf / N_orig)
        "delta_mc": delta_mc,
        "delta_mc_se": delta_mc_se,
        "delta_1hop": delta_1hop,
        "delta_2hop": delta_2hop,
        "delta_tree": delta_tree,
        "delta_unsat": delta_unsat,
        "delta_uncap": delta_uncap,
        "delta_cap4": delta_cap4,
        "delta_g3": delta_g3,
        "delta_dmp": delta_dmp,
        "B_tree": B_tree,
        "S_cone": S_cone,
        # Separate higher-order non-pairwise & legacy tie sensitivity
        "N_mc_grp_unit_orig": ro["N_mc_grp_unit"],
        "N_mc_grp_unit_shuf": rs["N_mc_grp_unit"],
        "delta_mc_grp_unit": _dlog("N_mc_grp_unit"),
        "N_mc_grp_quorum_orig": ro["N_mc_grp_quorum"],
        "N_mc_grp_quorum_shuf": rs["N_mc_grp_quorum"],
        "delta_mc_grp_quorum": _dlog("N_mc_grp_quorum"),
        "N_mc_legacy_orig": ro["N_mc_legacy"],
        "N_mc_legacy_shuf": rs["N_mc_legacy"],
        "delta_mc_legacy": _dlog("N_mc_legacy"),
        # Certification
        "certified_sign": int(cert_sign),
        "mc_sign": int(mc_sign),
        "mc_zscore": float(mc_diff / max(mc_diff_se, 1e-12)),
        "cert_outcome": cert_outcome,
        # 6 numerical consistency checks
        "check_same_windows": chk_win,
        "check_source_incl": chk_src,
        "check_n1_le_n2": chk_n1_n2,
        "check_n2_le_mc": chk_n2_mc,
        "check_mc_le_ub": chk_mc_ub,
        "check_n2_le_ub": chk_n2_ub,
        "check_bs_identity": chk_bs_id,
        "all_checks_pass": bool(chk_win and chk_src and chk_n1_n2 and chk_n2_mc and chk_mc_ub and chk_n2_ub and chk_bs_id),
        # Cost diagnostics
        "time_exact_ms": 1e3 * t_exact_tot,
        "time_dmp_ms": 1e3 * t_dmp_tot,
        "time_mc_ms": 1e3 * t_mc_tot,
        "peak_mem_kb": peak_mem_kb,
    }


def _worker_network_spreading(task: dict[str, Any]) -> list[dict[str, Any]]:
    """Run all Stage 2 spreading conditions for one network in the 381 cohort."""
    did = task["dataset_id"]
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
        "representation_mode": (
            "higher_order_pairwise_clique"
            if task["native_representation"] == "native_higher_order"
            else "native_dyadic"
        ),
        "event_budget": DEFAULT_MAX_EVENTS,
        "seed": SEED,
    }

    if task["elig_spreading_d10"] != "eligible":
        return [{
            **base_meta,
            "D_over_mu": 10.0,
            "p": 0.20,
            "is_primary": True,
            "status": task["elig_spreading_d10"],
            "reason": task["reason_spreading_d10"],
        }]

    path = Path(task["atlas_dir"]) / str(task["local_npz_relpath"])
    loaded = load_fast_contiguous_csr(path, max_events=DEFAULT_MAX_EVENTS)
    if loaded is None:
        return [{
            **base_meta,
            "D_over_mu": 10.0,
            "p": 0.20,
            "is_primary": True,
            "status": "computationally_unresolved",
            "reason": "loader_returned_none",
        }]

    t_arr = np.asarray(loaded["time"], dtype=np.float64)
    ptr_arr = np.asarray(loaded["ptr"], dtype=np.int64)
    flat_arr = np.asarray(loaded["flat"], dtype=np.int64)
    n = int(loaded["n"])
    mu = float(compute_mu(t_arr, ptr_arr, flat_arr))
    if not (np.isfinite(mu) and mu > 0):
        return [{
            **base_meta,
            "D_over_mu": 10.0,
            "p": 0.20,
            "is_primary": True,
            "status": "incompatible_event_representation",
            "reason": "nonpositive_or_nan_mu",
        }]

    base_meta["block_nodes"] = n
    base_meta["block_events"] = int(len(t_arr))
    base_meta["block_mu"] = mu

    # Pre-generate 3 independent timestamp-shuffled realizations shared identically across all conditions & methods!
    shufs = [timestamp_shuffle(t_arr, ptr_arr, flat_arr, seed=SEED + 7 + 101 * r_i) for r_i in range(3)]
    is_ho = task["native_representation"] == "native_higher_order"
    has_ties = float(task.get("block_frac_tied_events", 0.0) or 0.0) > 0.05

    rows: list[dict[str, Any]] = []
    wall_start = time.perf_counter()
    for d_mult, p, is_prim in GRID_CONDITIONS:
        if "condition" in task and (d_mult, p) != task["condition"]:
            continue
        # Check span eligibility for secondary horizons (D=1, D=100)
        if not is_prim and float(t_arr[-1] - t_arr[0]) < d_mult * mu * 1.02:
            rows.append({
                **base_meta,
                "D_over_mu": float(d_mult),
                "p": float(p),
                "is_primary": False,
                "status": "statistically_ineligible",
                "reason": f"span_lt_{int(d_mult)}mu",
            })
            continue
        rem_budget = task.get("primary_seconds",PER_NETWORK_WALL_LIMIT_SEC) if is_prim else task.get("secondary_seconds",45.0)
        w_dead = time.perf_counter() + rem_budget
        # Slightly fewer shuffles/draws on secondary sensitivity grid to keep wall time fast while primary has full precision
        shufs_use = shufs if is_prim else shufs[:2]
        mc_init = 20 if is_prim else 12
        mc_max = 60 if is_prim else 32
        r = _eval_single_condition(
            t_arr, ptr_arr, flat_arr, n, mu, shufs_use,
            d_mult=d_mult, p=p,
            n_win=20, n_src=6,
            mc_init=mc_init, mc_max=mc_max,
            rel_se_target=0.015 if is_prim else 0.025,
            seed=SEED,
            run_higher_order_nonpairwise=(is_prim and is_ho),
            run_legacy_tie_check=(is_prim and has_ties),
            wall_deadline=w_dead, checkpoint=task.get('checkpoint'), pair_limit=task.get('pair_limit', MAX_PAIR_OPS),
            track_memory=is_prim,
        )
        rows.append({**base_meta, "D_over_mu": float(d_mult), "p": float(p), "is_primary": is_prim, **r})
    return rows


def _worker_scaling_convergence(task: dict[str, Any]) -> list[dict[str, Any]]:
    """Section 9 benchmark: event budgets {40k, 150k, 400k, 1M} & sampling convergence."""
    did = task["dataset_id"]
    path = Path(task["atlas_dir"]) / str(task["local_npz_relpath"])
    rows: list[dict[str, Any]] = []

    # Part A: Event budget ladder E_max in {40k, 150k, 400k, 1M}
    for e_max in (40_000, 150_000, 400_000, 1_000_000):
        t0_load = time.perf_counter()
        loaded = load_fast_contiguous_csr(path, max_events=e_max)
        load_ms = 1e3 * (time.perf_counter() - t0_load)
        if loaded is None:
            rows.append({
                "dataset_id": did,
                "canonical_family_id": task["canonical_family_id"],
                "canonical_domain": task["canonical_domain"],
                "benchmark_type": "event_budget",
                "event_budget": e_max,
                "n_windows": 20, "n_sources": 6, "n_shuffles": 3, "mc_init": 20,
                "status": "computationally_unresolved",
                "load_ms": load_ms,
            })
            continue
        t_arr = np.asarray(loaded["time"], dtype=np.float64)
        ptr_arr = np.asarray(loaded["ptr"], dtype=np.int64)
        flat_arr = np.asarray(loaded["flat"], dtype=np.int64)
        n = int(loaded["n"])
        mu = float(compute_mu(t_arr, ptr_arr, flat_arr))
        if not (np.isfinite(mu) and mu > 0):
            continue
        shufs = [timestamp_shuffle(t_arr, ptr_arr, flat_arr, seed=SEED + 7 + 101 * r_i) for r_i in range(3)]
        res = _eval_single_condition(
            t_arr, ptr_arr, flat_arr, n, mu, shufs,
            d_mult=10.0, p=0.20, n_win=20, n_src=6, mc_init=20, mc_max=60,
            seed=SEED, wall_deadline=time.perf_counter() + 120.0, track_memory=True,
        )
        rows.append({
            "dataset_id": did,
            "canonical_family_id": task["canonical_family_id"],
            "canonical_domain": task["canonical_domain"],
            "benchmark_type": "event_budget",
            "event_budget": e_max,
            "actual_events": int(len(t_arr)),
            "actual_nodes": n,
            "n_windows": 20, "n_sources": 6, "n_shuffles": 3, "mc_init": 20,
            "load_ms": load_ms,
            **{k: res.get(k) for k in ("status", "delta_mc", "delta_mc_se", "delta_2hop", "delta_cap4", "delta_dmp", "certified_sign", "time_exact_ms", "time_dmp_ms", "time_mc_ms", "peak_mem_kb", "mc_total_cascades")},
        })

    # Part B: Sampling convergence at E_max = 150,000
    loaded = load_fast_contiguous_csr(path, max_events=150_000)
    if loaded is not None:
        t_arr = np.asarray(loaded["time"], dtype=np.float64)
        ptr_arr = np.asarray(loaded["ptr"], dtype=np.int64)
        flat_arr = np.asarray(loaded["flat"], dtype=np.int64)
        n = int(loaded["n"])
        mu = float(compute_mu(t_arr, ptr_arr, flat_arr))
        if np.isfinite(mu) and mu > 0:
            shufs5 = [timestamp_shuffle(t_arr, ptr_arr, flat_arr, seed=SEED + 7 + 101 * r_i) for r_i in range(5)]
            conv_configs = [
                ("windows_sweep", 10, 6, 3, 20, 20),
                ("windows_sweep", 20, 6, 3, 20, 20),
                ("windows_sweep", 40, 6, 3, 20, 20),
                ("sources_sweep", 20, 3, 3, 20, 20),
                ("sources_sweep", 20, 12, 3, 20, 20),
                ("shuffles_sweep", 20, 6, 1, 20, 20),
                ("shuffles_sweep", 20, 6, 5, 20, 20),
                ("mc_draws_sweep", 20, 6, 3, 5, 5),
                ("mc_draws_sweep", 20, 6, 3, 60, 60),
                ("adaptive_mc", 20, 6, 3, 20, 60),
            ]
            for btype, nw, ns, nsh, mci, mcm in conv_configs:
                res = _eval_single_condition(
                    t_arr, ptr_arr, flat_arr, n, mu, shufs5[:nsh],
                    d_mult=10.0, p=0.20, n_win=nw, n_src=ns, mc_init=mci, mc_max=mcm,
                    seed=SEED, wall_deadline=time.perf_counter() + 60.0, track_memory=False,
                )
                rows.append({
                    "dataset_id": did,
                    "canonical_family_id": task["canonical_family_id"],
                    "canonical_domain": task["canonical_domain"],
                    "benchmark_type": btype,
                    "event_budget": 150_000,
                    "actual_events": int(len(t_arr)),
                    "actual_nodes": n,
                    "n_windows": nw, "n_sources": ns, "n_shuffles": nsh, "mc_init": mci,
                    "load_ms": float("nan"),
                    **{k: res.get(k) for k in ("status", "delta_mc", "delta_mc_se", "delta_2hop", "delta_cap4", "delta_dmp", "certified_sign", "time_exact_ms", "time_dmp_ms", "time_mc_ms", "peak_mem_kb", "mc_total_cascades")},
                })
    return rows


def _weighted_metrics(df: pd.DataFrame, pred_col: str, obs_col: str = "delta_mc", fam_col: str = "canonical_family_id") -> dict[str, Any]:
    """Compute Section 3.3 metrics with canonical-family bootstrap 95% CIs & macro domain avg."""
    sub = df[[pred_col, obs_col, fam_col, "canonical_domain"]].dropna().copy()
    if len(sub) < 5:
        return {"n_networks": int(len(sub))}
    x = sub[pred_col].to_numpy(float)
    y = sub[obs_col].to_numpy(float)
    # Equal total weight per canonical family
    fam_counts = sub.groupby(fam_col)[obs_col].transform("count").to_numpy(float)
    w = 1.0 / fam_counts
    w = w / np.sum(w)

    def _calc(xv: np.ndarray, yv: np.ndarray, wv: np.ndarray | None = None) -> dict[str, float]:
        if wv is None:
            r_p = float(stats.pearsonr(xv, yv).statistic) if np.std(xv) > 1e-12 and np.std(yv) > 1e-12 else float("nan")
            rho_s = float(stats.spearmanr(xv, yv).statistic) if np.std(xv) > 1e-12 and np.std(yv) > 1e-12 else float("nan")
            err = xv - yv
            mae = float(np.mean(np.abs(err)))
            rmse = float(np.sqrt(np.mean(err * err)))
            bias = float(np.mean(err))
        else:
            mx = float(np.sum(wv * xv)); my = float(np.sum(wv * yv))
            dx = xv - mx; dy = yv - my
            vx = float(np.sum(wv * dx * dx)); vy = float(np.sum(wv * dy * dy))
            r_p = float(np.sum(wv * dx * dy) / math.sqrt(vx * vy)) if vx > 1e-12 and vy > 1e-12 else float("nan")
            # Weighted Spearman via ranks
            rx = stats.rankdata(xv); ry = stats.rankdata(yv)
            mrx = float(np.sum(wv * rx)); mry = float(np.sum(wv * ry))
            drx = rx - mrx; dry = ry - mry
            vrx = float(np.sum(wv * drx * drx)); vry = float(np.sum(wv * dry * dry))
            rho_s = float(np.sum(wv * drx * dry) / math.sqrt(vrx * vry)) if vrx > 1e-12 and vry > 1e-12 else float("nan")
            err = xv - yv
            mae = float(np.sum(wv * np.abs(err)))
            rmse = float(math.sqrt(np.sum(wv * err * err)))
            bias = float(np.sum(wv * err))
        # Sign accuracy & balanced accuracy on non-trivial shifts |y| > 0.02
        nt = np.abs(yv) > 0.02
        if nt.sum() >= 2:
            yp = yv[nt] > 0
            xp = xv[nt] > 0
            if wv is None:
                s_acc = float(np.mean(yp == xp))
                tpr = float(np.mean(xp[yp])) if yp.sum() > 0 else float("nan")
                tnr = float(np.mean(~xp[~yp])) if (~yp).sum() > 0 else float("nan")
            else:
                wn = wv[nt] / np.sum(wv[nt])
                s_acc = float(np.sum(wn * (yp == xp)))
                tpr = float(np.sum(wn[yp] * xp[yp]) / np.sum(wn[yp])) if yp.sum() > 0 else float("nan")
                tnr = float(np.sum(wn[~yp] * (~xp[~yp])) / np.sum(wn[~yp])) if (~yp).sum() > 0 else float("nan")
            b_acc = 0.5 * (tpr + tnr) if (np.isfinite(tpr) and np.isfinite(tnr)) else float("nan")
        else:
            s_acc = b_acc = tpr = tnr = float("nan")
        return {
            "pearson_r": r_p,
            "spearman_rho": rho_s,
            "mae": mae,
            "rmse": rmse,
            "signed_bias": bias,
            "sign_acc": s_acc,
            "balanced_acc": b_acc,
            "supp_recall": tpr,
            "accel_recall": tnr,
        }

    m_net = _calc(x, y, None)
    m_famw = _calc(x, y, w)

    # Separate MAE/r on acceleration (y < -0.02) vs suppression (y > +0.02)
    acc_m = y < -0.02
    sup_m = y > 0.02
    mae_acc = float(np.mean(np.abs(x[acc_m] - y[acc_m]))) if acc_m.sum() >= 2 else float("nan")
    mae_sup = float(np.mean(np.abs(x[sup_m] - y[sup_m]))) if sup_m.sum() >= 2 else float("nan")
    bias_acc = float(np.mean(x[acc_m] - y[acc_m])) if acc_m.sum() >= 2 else float("nan")
    bias_sup = float(np.mean(x[sup_m] - y[sup_m])) if sup_m.sum() >= 2 else float("nan")

    # Macro-averaged across scientific domains (domains with >= 3 networks)
    dom_rs, dom_maes = [], []
    for _, g in sub.groupby("canonical_domain"):
        if len(g) >= 3 and g[obs_col].std() > 1e-12 and g[pred_col].std() > 1e-12:
            dom_rs.append(float(stats.pearsonr(g[pred_col], g[obs_col]).statistic))
            dom_maes.append(float(np.mean(np.abs(g[pred_col] - g[obs_col]))))

    # Canonical-family cluster bootstrap 95% CIs on family-weighted r, rho, MAE, balanced_acc
    fam_ids = sub[fam_col].unique()
    idx_by_fam = [np.flatnonzero(sub[fam_col].to_numpy() == fid) for fid in fam_ids]
    n_f = len(fam_ids)
    rng = np.random.default_rng(SEED + 55)
    b_r = np.empty(N_BOOT, float)
    b_mae = np.empty(N_BOOT, float)
    b_ba = np.empty(N_BOOT, float)
    for b in range(N_BOOT):
        picked = rng.integers(0, n_f, size=n_f)
        rows_b = np.concatenate([idx_by_fam[fi] for fi in picked])
        wb = np.concatenate([np.full(len(idx_by_fam[fi]), 1.0 / (n_f * len(idx_by_fam[fi]))) for fi in picked])
        cb = _calc(x[rows_b], y[rows_b], wb)
        b_r[b] = cb["pearson_r"]
        b_mae[b] = cb["mae"]
        b_ba[b] = cb["balanced_acc"]

    return {
        "n_networks": int(len(sub)),
        "n_canonical_families": int(n_f),
        "network_level": m_net,
        "family_weighted": m_famw,
        "family_boot_ci95": {
            "pearson_r": [float(np.nanquantile(b_r, 0.025)), float(np.nanquantile(b_r, 0.975))],
            "mae": [float(np.nanquantile(b_mae, 0.025)), float(np.nanquantile(b_mae, 0.975))],
            "balanced_acc": [float(np.nanquantile(b_ba, 0.025)), float(np.nanquantile(b_ba, 0.975))],
        },
        "regime_split": {
            "n_accel_lt_m002": int(acc_m.sum()),
            "n_supp_gt_p002": int(sup_m.sum()),
            "mae_accel": mae_acc,
            "mae_supp": mae_sup,
            "bias_accel": bias_acc,
            "bias_supp": bias_sup,
        },
        "domain_macro_avg": {
            "n_domains_ge3": int(len(dom_rs)),
            "pearson_r_macro": float(np.mean(dom_rs)) if dom_rs else float("nan"),
            "mae_macro": float(np.mean(dom_maes)) if dom_maes else float("nan"),
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Atlas-381 Stage 2: Full-Cohort Spreading, Certified Bounds & Scaling.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--workers", type=int, default=32)
    args = parser.parse_args()

    t0 = time.time()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"
    elig = pd.read_csv(data_dir / "atlas381_eligibility.csv")
    assert len(elig) == 381

    # Warm up Numba JIT in main process before spawning workers
    _t = np.array([0.0, 1.0, 2.0], dtype=np.float64)
    _p = np.array([0, 2, 4, 6], dtype=np.int64)
    _f = np.array([0, 1, 1, 2, 1, 2], dtype=np.int64)
    exact_twohop_and_bounds_strict(_t, _p, _f, 3, 5.0, 0, 0.2, MAX_PAIR_OPS)
    temporal_dmp_si_strict(_t, _p, _f, 3, 5.0, 0, 0.2, MAX_PAIR_OPS)
    contagion_simple_strict(_t, _p, _f, 3, 0.2, 5.0, 0, 1)
    contagion_group_unit_strict(_t, _p, _f, 3, 0.2, 5.0, 0, 1, 0)
    contagion_simple_legacy(_t, _p, _f, 3, 0.2, 5.0, 0, 1)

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
            "elig_spreading_d10": str(r["elig_spreading_d10"]),
            "reason_spreading_d10": str(r["reason_spreading_d10"]),
            "block_frac_tied_events": float(r["block_frac_tied_events"]) if pd.notna(r["block_frac_tied_events"]) else 0.0,
            "local_npz_relpath": str(r["local_npz_relpath"]) if pd.notna(r["local_npz_relpath"]) else "",
            "atlas_dir": str(atlas_dir),
        })

    print(f"[Stage 2] Launching full-cohort spreading across all 381 networks ({args.workers} workers)...", flush=True)
    ctx = mp.get_context("spawn")
    all_rows: list[dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = {ex.submit(_worker_network_spreading, tk): tk for tk in tasks}
        done_cnt = 0
        for fut in concurrent.futures.as_completed(futs):
            tk = futs[fut]
            done_cnt += 1
            try:
                res_list = fut.result(timeout=300)
                all_rows.extend(res_list)
            except Exception as exc:
                all_rows.append({
                    "dataset_id": tk["dataset_id"],
                    "canonical_family_id": tk["canonical_family_id"],
                    "mirror_dedup_family_id": tk["mirror_dedup_family_id"],
                    "canonical_domain": tk["canonical_domain"],
                    "region_k9": tk["region_k9"],
                    "region_k8": tk["region_k8"],
                    "legacy_vs_new_stratum": tk["legacy_vs_new_stratum"],
                    "is_cohort_canonical_rep": tk["is_cohort_canonical_rep"],
                    "native_representation": tk["native_representation"],
                    "representation_mode": "higher_order_pairwise_clique" if tk["native_representation"] == "native_higher_order" else "native_dyadic",
                    "event_budget": DEFAULT_MAX_EVENTS,
                    "seed": SEED,
                    "D_over_mu": 10.0,
                    "p": 0.20,
                    "is_primary": True,
                    "status": "computationally_unresolved",
                    "reason": f"worker_exception:{type(exc).__name__}",
                })
            if done_cnt % 50 == 0 or done_cnt == len(tasks):
                print(f"  [Stage 2] Completed {done_cnt}/{len(tasks)} networks ({time.time()-t0:.1f}s)", flush=True)

    sp_df = pd.DataFrame(all_rows).sort_values(["is_primary", "D_over_mu", "p", "dataset_id"], ascending=[False, True, True, True]).reset_index(drop=True)
    sp_df.to_csv(data_dir / "atlas381_spreading.csv", index=False)

    # Certified bounds dedicated table (all evaluated rows across the (D/mu, p) grid, joined with structural descriptors)
    cb_cols = [
        "dataset_id", "canonical_family_id", "canonical_domain", "region_k9", "region_k8",
        "legacy_vs_new_stratum", "is_cohort_canonical_rep", "native_representation", "representation_mode",
        "D_over_mu", "p", "is_primary", "status", "reason", "block_nodes", "block_events",
        "N2_exact_orig", "N_ub_tight_orig", "N_ub_f_orig", "N_ub_a_orig", "U_orig", "N_mc_orig", "N_mc_se_orig",
        "N2_exact_shuf", "N_ub_tight_shuf", "N_ub_f_shuf", "N_ub_a_shuf", "U_shuf", "N_mc_shuf", "N_mc_se_shuf",
        "delta_mc", "delta_2hop", "certified_sign", "mc_sign", "mc_zscore", "cert_outcome",
        "check_n2_le_mc", "check_mc_le_ub", "check_n2_le_ub", "all_checks_pass",
    ]
    cb_cols_present = [c for c in cb_cols if c in sp_df.columns]
    cb_df = sp_df[cb_cols_present].copy()
    cb_df["U_over_N2_orig"] = cb_df["U_orig"] / cb_df["N2_exact_orig"].clip(lower=1e-9)
    cb_df["U_over_N2_shuf"] = cb_df["U_shuf"] / cb_df["N2_exact_shuf"].clip(lower=1e-9)
    cb_df.to_csv(data_dir / "atlas381_certified_bounds.csv", index=False)

    # Update atlas381_eligibility.csv with actual post-execution spreading status!
    prim_rows = sp_df[sp_df["is_primary"] == True].set_index("dataset_id")
    elig["status_spreading_d10"] = elig["dataset_id"].map(prim_rows["status"]).fillna(elig["elig_spreading_d10"])
    elig["reason_spreading_d10_exec"] = elig["dataset_id"].map(prim_rows["reason"]).fillna(elig["reason_spreading_d10"])
    elig.to_csv(data_dir / "atlas381_eligibility.csv", index=False)

    # ------------------------------------------------------------------
    # Section 9: Computational Scaling & Convergence Benchmark (18 large cross-domain networks)
    # ------------------------------------------------------------------
    large_cand = elig[
        (elig["status_spreading_d10"] == "evaluated")
        & (elig["primary_events_full"] >= 400_000)
        & (elig["block_max_arity"] <= 64)
        & (elig["shard_size_bytes"] <= 200_000_000)
    ].sort_values(["primary_events_full", "dataset_id"], ascending=[False, True])
    # Select up to 2 per domain across different canonical families (18 total)
    picked_scale: list[dict[str, Any]] = []
    seen_fams: set[str] = set()
    for dom, grp in large_cand.groupby("canonical_domain", sort=True):
        cnt_d = 0
        for _, r in grp.iterrows():
            cf = str(r["canonical_family_id"])
            if cf in seen_fams:
                continue
            seen_fams.add(cf)
            picked_scale.append({
                "dataset_id": str(r["dataset_id"]),
                "canonical_family_id": cf,
                "canonical_domain": str(dom),
                "local_npz_relpath": str(r["local_npz_relpath"]),
                "atlas_dir": str(atlas_dir),
            })
            cnt_d += 1
            if cnt_d >= 3:
                break
    picked_scale = picked_scale[:18]
    print(f"[Stage 2 / Sec 9] Running scaling & convergence benchmark on {len(picked_scale)} large cross-domain networks...", flush=True)
    conv_rows: list[dict[str, Any]] = []
    if picked_scale:
        with concurrent.futures.ProcessPoolExecutor(max_workers=min(args.workers, len(picked_scale)), mp_context=ctx) as ex:
            for rlist in ex.map(_worker_scaling_convergence, picked_scale):
                conv_rows.extend(rlist)
    conv_df = pd.DataFrame(conv_rows)
    conv_df.to_csv(data_dir / "atlas381_runtime_convergence.csv", index=False)

    # ------------------------------------------------------------------
    # Comprehensive Summary JSON
    # ------------------------------------------------------------------
    prim_ev = sp_df[(sp_df["is_primary"] == True) & (sp_df["status"] == "evaluated")].copy()
    models_eval = [
        ("Exact_1hop", "delta_1hop"),
        ("Exact_2hop", "delta_2hop"),
        ("Tree_2hop", "delta_tree"),
        ("Unsat_2hop", "delta_unsat"),
        ("Uncapped_cont", "delta_uncap"),
        ("G3_cont", "delta_g3"),
        ("Cap4_cont_frozen", "delta_cap4"),
        ("DMP_strict", "delta_dmp"),
    ]
    perf_all = {mname: _weighted_metrics(prim_ev, col) for mname, col in models_eval}
    perf_dyadic = {
        mname: _weighted_metrics(prim_ev[prim_ev["representation_mode"] == "native_dyadic"], col)
        for mname, col in models_eval
    }
    perf_ho_clique = {
        mname: _weighted_metrics(prim_ev[prim_ev["representation_mode"] == "higher_order_pairwise_clique"], col)
        for mname, col in models_eval
    }

    # Separate higher-order non-pairwise comparison (never pooled!)
    ho_sub = prim_ev[prim_ev["representation_mode"] == "higher_order_pairwise_clique"].dropna(subset=["delta_mc_grp_unit", "delta_mc_grp_quorum"])
    ho_nonpairwise = {
        "n_networks": int(len(ho_sub)),
        "n_canonical_families": int(ho_sub["canonical_family_id"].nunique()),
        "r_2hop_vs_pairwise_clique_mc": float(stats.pearsonr(ho_sub["delta_2hop"], ho_sub["delta_mc"]).statistic) if len(ho_sub) >= 3 else float("nan"),
        "r_2hop_vs_group_unit_mc": float(stats.pearsonr(ho_sub["delta_2hop"], ho_sub["delta_mc_grp_unit"]).statistic) if len(ho_sub) >= 3 else float("nan"),
        "r_2hop_vs_group_quorum_mc": float(stats.pearsonr(ho_sub["delta_2hop"], ho_sub["delta_mc_grp_quorum"]).statistic) if len(ho_sub) >= 3 else float("nan"),
        "mae_clique_vs_group_unit": float(np.mean(np.abs(ho_sub["delta_mc"] - ho_sub["delta_mc_grp_unit"]))) if len(ho_sub) else float("nan"),
    }

    # Tie-chaining comparison on tied networks
    tie_sub = prim_ev.dropna(subset=["delta_mc_legacy"])
    tie_cmp = {
        "n_tied_networks": int(len(tie_sub)),
        "r_strict_vs_legacy_mc": float(stats.pearsonr(tie_sub["delta_mc"], tie_sub["delta_mc_legacy"]).statistic) if len(tie_sub) >= 3 else float("nan"),
        "mae_strict_vs_legacy_mc": float(np.mean(np.abs(tie_sub["delta_mc"] - tie_sub["delta_mc_legacy"]))) if len(tie_sub) else float("nan"),
        "max_abs_diff_strict_vs_legacy": float(np.max(np.abs(tie_sub["delta_mc"] - tie_sub["delta_mc_legacy"]))) if len(tie_sub) else float("nan"),
    }

    # Certification summary across all (D/mu, p) grid cells
    cert_by_cond = {}
    for (dm, pv), g in cb_df[cb_df["status"] == "evaluated"].groupby(["D_over_mu", "p"]):
        vc = g["cert_outcome"].value_counts().to_dict()
        n_tot = int(len(g))
        n_cert = int((g["certified_sign"] != 0).sum())
        n_ok = int(vc.get("correct_suppression", 0) + vc.get("correct_acceleration", 0))
        cert_by_cond[f"D{int(dm)}_p{pv:.2f}"] = {
            "n_evaluated": n_tot,
            "n_families": int(g["canonical_family_id"].nunique()),
            "n_certified": n_cert,
            "coverage_frac": float(n_cert / max(1, n_tot)),
            "correct_suppression": int(vc.get("correct_suppression", 0)),
            "correct_acceleration": int(vc.get("correct_acceleration", 0)),
            "uncertified": int(vc.get("uncertified", 0)),
            "apparent_violation": int(vc.get("apparent_violation", 0)),
            "soundness_frac": float(n_ok / n_cert) if n_cert else float("nan"),
            "all_checks_pass_count": int(g["all_checks_pass"].astype(bool).sum()),
        }

    summary = {
        "elapsed_sec": round(time.time() - t0, 2),
        "primary_status_counts": {str(k): int(v) for k, v in sp_df[sp_df["is_primary"] == True]["status"].value_counts().items()},
        "primary_evaluated_networks": int(len(prim_ev)),
        "primary_evaluated_families": int(prim_ev["canonical_family_id"].nunique()),
        "primary_all_6_checks_pass": int(prim_ev["all_checks_pass"].astype(bool).sum()),
        "primary_sandwich_check_n2_le_mc_pass": int(prim_ev["check_n2_le_mc"].astype(bool).sum()),
        "primary_sandwich_check_mc_le_ub_pass": int(prim_ev["check_mc_le_ub"].astype(bool).sum()),
        "runtime_primary_ms_median": {
            "exact_twohop_and_bounds": float(prim_ev["time_exact_ms"].median()),
            "dmp_strict": float(prim_ev["time_dmp_ms"].median()),
            "mc_adaptive": float(prim_ev["time_mc_ms"].median()),
            "speedup_exact_vs_dmp": float(prim_ev["time_dmp_ms"].sum() / max(prim_ev["time_exact_ms"].sum(), 1e-9)),
            "speedup_exact_vs_mc": float(prim_ev["time_mc_ms"].sum() / max(prim_ev["time_exact_ms"].sum(), 1e-9)),
            "peak_mem_kb_median": float(prim_ev["peak_mem_kb"].median()),
        },
        "performance_primary_all": perf_all,
        "performance_primary_native_dyadic": perf_dyadic,
        "performance_primary_higher_order_pairwise_clique": perf_ho_clique,
        "higher_order_nonpairwise_separate": ho_nonpairwise,
        "strict_time_vs_legacy_tie_check": tie_cmp,
        "certified_bounds_by_condition": cert_by_cond,
    }
    with open(data_dir / "atlas381_spreading_summary.json", "w") as f:
        json.dump(summary, f, indent=2)

    print(f"\n[Stage 2] ALL DONE in {time.time()-t0:.1f}s!", flush=True)
    print(f"  Primary (D=10mu, p=0.20): {summary['primary_evaluated_networks']}/381 nets ({summary['primary_evaluated_families']}/169 fam) | status={summary['primary_status_counts']}")
    print(f"  All 6 numerical checks passed: {summary['primary_all_6_checks_pass']}/{summary['primary_evaluated_networks']}")
    for mname, col in models_eval:
        p_all = perf_all[mname]
        fw = p_all["family_weighted"]
        ci = p_all["family_boot_ci95"]["pearson_r"]
        print(f"  {mname:18s} | net r={p_all['network_level']['pearson_r']:+.3f} MAE={p_all['network_level']['mae']:.3f} | fam-wt r={fw['pearson_r']:+.3f} [{ci[0]:+.3f},{ci[1]:+.3f}] BalAcc={fw['balanced_acc']*100:.1f}%")
    print("  Certified bounds:", json.dumps(cert_by_cond, indent=2))


if __name__ == "__main__":
    main()
