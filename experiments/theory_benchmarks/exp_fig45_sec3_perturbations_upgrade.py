#!/usr/bin/env python3
"""Section 3: Strict-Time Retrospective Perturbation Upgrade (47 Contrasts, 12 Source Groups).

Upgrades the entire 47-contrast retrospective perturbation benchmark under strict-time
causality (tie-safe batching) and uniform node-count units, comparing:
  - Naive linear contact rate (1 + M1)
  - Exact 1-hop (1 + G1)
  - Exact 2-hop lower bound (N_2^exact)
  - Zero-parameter Certified Sandwich Midpoint (geometric sqrt(N_2 * N_UB) & arithmetic)
  - Frozen Cap-4 continuation (historical heuristic)
  - Strict-time Temporal DMP
  - High-precision strict-time Monte Carlo SI ground truth (with replicate SE)

Comprehensive audits performed:
  1. Zero-parameter Sandwich Midpoint vs. Temporal DMP accuracy, calibration & runtime.
  2. Certified perturbation-direction coverage and zero-violation verification.
  3. Predictive power of certified interval width ln(N_UB / N_2) for realized prediction error.
  4. Sham/control false-positive rate (certified & magnitude selectivity).
  5. Common physical horizons under large rate shifts: baseline D_0 = 10*mu_A,
     symmetric geometric-mean D_sym = 10*sqrt(mu_A * mu_B), and intrinsic D_own = 10*mu_phase.
  6. Alternative within-phase reference constraints: Global, Node-Lifetime, and Edge-Lifetime
     timestamp permutations.
  7. Leave-One-System-Out (LOSO) and system-clustered bootstrap across the 12 independent
     source groups.
  8. Explicit separation of Tier I (simulated SI cascade replays on empirical streams) from
     Tier II (independently measured physical/biological collective outcomes).

Outputs
-------
  data/fig45_perturbations_strict_upgrade.csv
  data/fig45_perturbations_strict_upgrade.json
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import multiprocessing as mp
import os
import sys
import time as pytime
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import stats

sys.path.insert(0, str(Path(__file__).resolve().parent))
from temporal_curvature.paths import get_paths
from temporal_curvature.shards import compute_mu
from temporal_curvature.strict_time import (
    contagion_simple_strict,
    exact_twohop_and_bounds_strict,
    temporal_dmp_si_strict,
)
import perturbation_utils as rpb

_P = get_paths()
DATA_DIR = _P.data_dir


# Map each of the 47 contrasts to its 12 independent source groups (canonical systems)
def canonical_source_group(contrast_id: str) -> str:
    if contrast_id.startswith("songbird_"):
        return "wild_songbird_feeder"
    if contrast_id.startswith("macaque_"):
        return "rhesus_macaque_fission"
    if contrast_id.startswith("great_tit_"):
        return "wild_greattit_removal"
    if contrast_id.startswith("sheep_"):
        return "domestic_sheep_parasite"
    if contrast_id.startswith("honeybee_"):
        return "honeybee_forager_removal"
    if contrast_id.startswith("fish_"):
        return "fish_lateral_line_ablation"
    if contrast_id.startswith("mouse_"):
        return "rewilded_mouse_infection"
    if contrast_id.startswith("robot_swarm_"):
        return "byzantine_robot_blockchain"
    if contrast_id.startswith("ton_iot_"):
        return "unsw_ton_iot"
    if contrast_id.startswith("daypsci_"):
        return "daypsci_plc_fault"
    if contrast_id.startswith("wind_"):
        return "hill_of_towie_wind_farm"
    if contrast_id.startswith("higgs_"):
        return "higgs_twitter_shock"
    if contrast_id.startswith("stablecoins_"):
        return "erc20_stablecoins_shock"
    if contrast_id.startswith("enron_"):
        return "enron_sec_inquiry"
    return contrast_id


def n_cap4_frozen(g1: float, g2_net: float, n: int) -> float:
    r2 = min(g2_net / max(g1, 1e-6), 4.0)
    tree = g1 + g2_net * (1.0 + r2)
    denom = max(float(n - 1), 1.0)
    return 1.0 + denom * (1.0 - math.exp(-tree / denom))


def make_reference_csr(csr: dict, ref_mode: str, seed: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, float]:
    """Generate a timestamp-permuted reference stream preserving specified lifetime constraints.

    ref_mode in {'global', 'node_lifetime', 'edge_lifetime'}:
      - 'global': uniform global permutation of all event timestamps.
      - 'node_lifetime': permute timestamps within active-span bins respecting every
        participating node's [t_first(u), t_last(u)] interval via greedy feasible swaps.
      - 'edge_lifetime': permute timestamps among events whose exact group (edge) lifetimes
        [t_first(g), t_last(g)] contain the swapped timestamp.
    Returns (t_ref, ptr_ref, flat_ref, frac_moved).
    """
    time = csr["time"]
    ptr = csr["ptr"]
    flat = csr["flat"]
    n_ev = len(time)
    rng = np.random.default_rng(seed)

    if ref_mode == "global":
        perm = rng.permutation(n_ev)
        t_new = time[perm]
        frac_moved = float(np.mean(t_new != time))
    else:
        # Compute per-event feasible window [lo_e, hi_e]
        if ref_mode == "node_lifetime":
            n = csr["n"]
            n_first = np.full(n, np.inf, dtype=np.float64)
            n_last = np.full(n, -np.inf, dtype=np.float64)
            for e in range(n_ev):
                te = time[e]
                for k in range(ptr[e], ptr[e + 1]):
                    u = flat[k]
                    if te < n_first[u]:
                        n_first[u] = te
                    if te > n_last[u]:
                        n_last[u] = te
            lo_e = np.empty(n_ev, dtype=np.float64)
            hi_e = np.empty(n_ev, dtype=np.float64)
            for e in range(n_ev):
                a, b = ptr[e], ptr[e + 1]
                lo = -np.inf
                hi = np.inf
                for k in range(a, b):
                    u = flat[k]
                    if n_first[u] > lo:
                        lo = n_first[u]
                    if n_last[u] < hi:
                        hi = n_last[u]
                lo_e[e] = lo
                hi_e[e] = hi
        else:  # edge_lifetime
            e_first: dict[tuple[int, ...], float] = {}
            e_last: dict[tuple[int, ...], float] = {}
            keys = []
            for e in range(n_ev):
                g = tuple(int(x) for x in flat[ptr[e]:ptr[e + 1]])
                keys.append(g)
                te = float(time[e])
                if g not in e_first:
                    e_first[g] = te
                    e_last[g] = te
                else:
                    if te < e_first[g]:
                        e_first[g] = te
                    if te > e_last[g]:
                        e_last[g] = te
            lo_e = np.array([e_first[g] for g in keys], dtype=np.float64)
            hi_e = np.array([e_last[g] for g in keys], dtype=np.float64)

        # Pairwise valid timestamp swaps preserving exact global timestamp multiset AND lifetimes
        t_new = time.copy()
        n_swaps = min(n_ev * 3, 250_000)
        idx1 = rng.integers(0, n_ev, size=n_swaps)
        idx2 = rng.integers(0, n_ev, size=n_swaps)
        for i1, i2 in zip(idx1.tolist(), idx2.tolist()):
            if i1 == i2:
                continue
            t1, t2 = t_new[i1], t_new[i2]
            if t1 == t2:
                continue
            if lo_e[i1] <= t2 <= hi_e[i1] and lo_e[i2] <= t1 <= hi_e[i2]:
                t_new[i1] = t2
                t_new[i2] = t1
        frac_moved = float(np.mean(t_new != time))

    ord_s = np.argsort(t_new, kind="stable")
    t_ref = t_new[ord_s]
    sizes = np.diff(ptr)[ord_s]
    ptr_ref = np.r_[0, np.cumsum(sizes)].astype(np.int64)
    flat_ref = np.concatenate([flat[ptr[i]:ptr[i + 1]] for i in ord_s])
    return t_ref, ptr_ref, flat_ref, frac_moved


def eval_stream_strict(
    csr: dict,
    deadline: float,
    p: float = 0.20,
    seed: int = 20260911,
    n_windows: int = 24,
    n_sources_per_win: int = 6,
    mc_reps: int = 12,
    compute_alt_refs: bool = False,
) -> dict[str, Any] | None:
    """Evaluate strict-time exact 2-hop, certified bounds, midpoint, DMP, Cap-4, and MC SI."""
    time, ptr, flat, n = csr["time"], csr["ptr"], csr["flat"], csr["n"]
    if len(time) < 120 or n < 8 or time[-1] <= deadline * 1.02:
        return None

    rng = np.random.default_rng(seed)
    step = max(1, len(time) // 3000)
    diffs = np.diff(time)
    big_gaps = time[:-1][diffs >= 5e5]
    cand = []
    for i in range(0, len(time), step):
        t0 = time[i]
        if t0 + deadline > time[-1]:
            break
        gi = np.searchsorted(big_gaps, t0)
        if gi < len(big_gaps) and big_gaps[gi] <= t0 + deadline:
            continue
        if np.searchsorted(time, t0 + deadline) - i >= 10:
            cand.append(i)
    if len(cand) < 4:
        return None
    chosen = rng.choice(np.asarray(cand), min(n_windows, len(cand)), replace=False)

    # Precompute streams to evaluate
    streams: dict[str, tuple[np.ndarray, np.ndarray, np.ndarray, float]] = {
        "orig": (time, ptr, flat, 0.0),
    }
    if compute_alt_refs:
        for r_idx, rmode in enumerate(["global", "node_lifetime", "edge_lifetime"]):
            streams[f"ref_{rmode}"] = make_reference_csr(csr, rmode, seed + 101 + r_idx * 17)

    # Pre-select identical (window, source) pairs from the native stream so native & references are matched!
    win_sources: list[tuple[float, list[int]]] = []
    for s_idx, i0 in enumerate(chosen):
        t0 = float(time[i0])
        lo = int(np.searchsorted(time, t0))
        hi = int(np.searchsorted(time, t0 + deadline * 1.02))
        if hi - lo < 6:
            continue
        seg_t0 = time[lo:hi] - t0
        seg_p0 = ptr[lo:hi + 1] - ptr[lo]
        seg_f0 = flat[ptr[lo]:ptr[hi]]
        first = min(max(1, int(np.searchsorted(seg_t0, max(0.1 * deadline, 1e-9)))), len(seg_p0) - 1)
        active = np.unique(seg_f0[:seg_p0[first]])
        if len(active) == 0:
            continue
        src_rng = np.random.default_rng(seed + 1000 * s_idx)
        srcs = [int(src_rng.choice(active)) for _ in range(n_sources_per_win)]
        win_sources.append((t0, srcs))

    if not win_sources:
        return None

    out: dict[str, Any] = {"n": int(n), "events": int(len(time)), "deadline": float(deadline)}
    for sname, (tt, pp, ff, frac_m) in streams.items():
        m1_l, g1_l, n2_l, ub_l, mid_g_l, mid_a_l, cap4_l, dmp_l, mc_l, mc_var_l = (
            [], [], [], [], [], [], [], [], [], []
        )
        t_2h_tot = 0.0
        t_dmp_tot = 0.0
        t_mc_tot = 0.0
        for w_i, (t0, srcs) in enumerate(win_sources):
            lo = int(np.searchsorted(tt, t0))
            hi = int(np.searchsorted(tt, t0 + deadline * 1.02))
            if hi - lo < 2:
                # Empty segment -> reach is trivially 1.0 (source only)
                for _ in srcs:
                    m1_l.append(0.0); g1_l.append(0.0); n2_l.append(1.0); ub_l.append(1.0)
                    mid_g_l.append(1.0); mid_a_l.append(1.0); cap4_l.append(1.0)
                    dmp_l.append(1.0); mc_l.append(1.0); mc_var_l.append(0.0)
                continue
            seg_t = tt[lo:hi] - t0
            seg_ptr = pp[lo:hi + 1] - pp[lo]
            seg_flat = ff[pp[lo]:pp[hi]]
            for c_i, source in enumerate(srcs):
                t_a = pytime.perf_counter()
                res2 = exact_twohop_and_bounds_strict(seg_t, seg_ptr, seg_flat, n, deadline, source, p)
                t_2h_tot += pytime.perf_counter() - t_a
                if not np.isfinite(res2[5]):
                    continue
                m1, g1, _g2t, g2n, _g3, n2_ex, n_ub, _ubf, _uba = res2

                t_b = pytime.perf_counter()
                dmp_v = temporal_dmp_si_strict(seg_t, seg_ptr, seg_flat, n, deadline, source, p)
                t_dmp_tot += pytime.perf_counter() - t_b
                if not np.isfinite(dmp_v):
                    dmp_v = n_ub

                t_c = pytime.perf_counter()
                reps = np.empty(mc_reps, dtype=np.float64)
                base_s = seed + 10000 * w_i + 100 * c_i
                for r_i in range(mc_reps):
                    reps[r_i] = float(contagion_simple_strict(seg_t, seg_ptr, seg_flat, n, p, deadline, source, base_s + r_i))
                t_mc_tot += pytime.perf_counter() - t_c

                m1_l.append(m1)
                g1_l.append(g1)
                n2_l.append(n2_ex)
                ub_l.append(n_ub)
                mid_g_l.append(math.sqrt(max(n2_ex, 1.0) * max(n_ub, 1.0)))
                mid_a_l.append(0.5 * (n2_ex + n_ub))
                cap4_l.append(n_cap4_frozen(g1, g2n, n))
                dmp_l.append(float(dmp_v))
                mc_l.append(float(reps.mean()))
                mc_var_l.append(float(reps.var(ddof=1) / mc_reps) if mc_reps > 1 else 0.0)

        if not n2_l:
            return None
        n_eval = len(n2_l)
        n2_m = float(np.mean(n2_l))
        ub_m = float(np.mean(ub_l))
        mc_m = float(np.mean(mc_l))
        mc_se = math.sqrt(float(np.sum(mc_var_l))) / n_eval
        out[sname] = {
            "n_eval": n_eval,
            "frac_moved": float(frac_m),
            "N_lin": 1.0 + float(np.mean(m1_l)),
            "N_1hop": 1.0 + float(np.mean(g1_l)),
            "N_2hop": n2_m,
            "N_UB": ub_m,
            "N_mid_geom": math.sqrt(max(n2_m, 1.0) * max(ub_m, 1.0)),
            "N_mid_arith": 0.5 * (n2_m + ub_m),
            "N_cap4": float(np.mean(cap4_l)),
            "N_dmp": float(np.mean(dmp_l)),
            "N_mc": mc_m,
            "N_mc_se": float(mc_se),
            "interval_width_ln": math.log(max(ub_m, 1.0) / max(n2_m, 1.0)),
            "sandwich_ok": bool((n2_m <= mc_m + 3.0 * mc_se + 1e-6) and (mc_m - 3.0 * mc_se - 1e-6 <= ub_m)),
            "time_2hop_ms": 1000.0 * t_2h_tot,
            "time_dmp_ms": 1000.0 * t_dmp_tot,
            "time_mc_ms": 1000.0 * t_mc_tot,
        }
    return out


def _run_contrast_worker(c: dict) -> dict[str, Any] | None:
    csr_a, csr_b = c["csr_a"], c["csr_b"]
    mu_a = compute_mu(csr_a["time"], csr_a["ptr"], csr_a["flat"])
    mu_b = compute_mu(csr_b["time"], csr_b["ptr"], csr_b["flat"])
    if not (np.isfinite(mu_a) and mu_a > 0 and np.isfinite(mu_b) and mu_b > 0):
        return None

    span_a = rpb.compute_within_segment_span(csr_a["time"])
    span_b = rpb.compute_within_segment_span(csr_b["time"])
    max_d_both = 0.30 * min(span_a, span_b)

    # 1. Baseline-calibrated common physical horizon D_0 = min(10 * mu_a, 0.30 * min(span_a, span_b))
    D_phys = min(10.0 * mu_a, max_d_both)
    ev_a_phys = eval_stream_strict(csr_a, D_phys, seed=20260911, compute_alt_refs=False)
    ev_b_phys = eval_stream_strict(csr_b, D_phys, seed=20260911, compute_alt_refs=False)

    # 2. Symmetric geometric-mean common physical horizon D_sym = min(10 * sqrt(mu_a * mu_b), 0.30 * min(span_a, span_b))
    D_sym = min(10.0 * math.sqrt(mu_a * mu_b), max_d_both)
    ev_a_sym = eval_stream_strict(csr_a, D_sym, seed=20260917, compute_alt_refs=False)
    ev_b_sym = eval_stream_strict(csr_b, D_sym, seed=20260917, compute_alt_refs=False)

    # 3. Intrinsic within-phase horizon D_own = 10 * mu_phase with all 3 reference models (Global, Node-Lifetime, Edge-Lifetime)
    Da_own = min(10.0 * mu_a, 0.30 * span_a)
    Db_own = min(10.0 * mu_b, 0.30 * span_b)
    ev_a_own = eval_stream_strict(csr_a, Da_own, seed=20260921, compute_alt_refs=True)
    ev_b_own = eval_stream_strict(csr_b, Db_own, seed=20260921, compute_alt_refs=True)

    if any(x is None for x in (ev_a_phys, ev_b_phys, ev_a_sym, ev_b_sym, ev_a_own, ev_b_own)):
        return None

    rate_a = len(csr_a["time"]) / max(float(csr_a["time"][-1]), 1e-9)
    rate_b = len(csr_b["time"]) / max(float(csr_b["time"][-1]), 1e-9)

    def extract_shift(ea: dict, eb: dict, pfx: str) -> dict[str, Any]:
        oa, ob = ea["orig"], eb["orig"]
        d_mc = math.log(ob["N_mc"] / oa["N_mc"])
        # Certified pre->post direction:
        # +1 if N_2(B) > N_UB(A) (certified increase), -1 if N_2(A) > N_UB(B) (certified decrease), else 0
        if ob["N_2hop"] > oa["N_UB"]:
            cert_dir = 1
        elif oa["N_2hop"] > ob["N_UB"]:
            cert_dir = -1
        else:
            cert_dir = 0
        cert_ok = (cert_dir != 0) and (
            (cert_dir == 1 and ob["N_mc"] + 3.0 * ob["N_mc_se"] >= oa["N_mc"] - 3.0 * oa["N_mc_se"] and d_mc > 0)
            or (cert_dir == -1 and oa["N_mc"] + 3.0 * oa["N_mc_se"] >= ob["N_mc"] - 3.0 * ob["N_mc_se"] and d_mc < 0)
        )
        # Rigorous interval for Delta ln N = ln(N_B / N_A) is [ln(N2_B / UB_A), ln(UB_B / N2_A)]
        d_lo = math.log(ob["N_2hop"] / oa["N_UB"])
        d_hi = math.log(ob["N_UB"] / oa["N_2hop"])
        half_w = 0.5 * (d_hi - d_lo)
        d_mid = 0.5 * (d_lo + d_hi)  # exact geometric sandwich midpoint ratio!
        return {
            f"{pfx}_obs_mc": d_mc,
            f"{pfx}_pred_lin": math.log(ob["N_lin"] / oa["N_lin"]),
            f"{pfx}_pred_1hop": math.log(ob["N_1hop"] / oa["N_1hop"]),
            f"{pfx}_pred_2hop": math.log(ob["N_2hop"] / oa["N_2hop"]),
            f"{pfx}_pred_mid_geom": d_mid,
            f"{pfx}_pred_mid_arith": math.log(ob["N_mid_arith"] / oa["N_mid_arith"]),
            f"{pfx}_pred_cap4": math.log(ob["N_cap4"] / oa["N_cap4"]),
            f"{pfx}_pred_dmp": math.log(ob["N_dmp"] / oa["N_dmp"]),
            f"{pfx}_cert_lo": d_lo,
            f"{pfx}_cert_hi": d_hi,
            f"{pfx}_half_width": half_w,
            f"{pfx}_cert_dir": int(cert_dir),
            f"{pfx}_cert_agrees_mc": bool(cert_ok) if cert_dir != 0 else np.nan,
            f"{pfx}_sandwich_ok_a": bool(oa["sandwich_ok"]),
            f"{pfx}_sandwich_ok_b": bool(ob["sandwich_ok"]),
            f"{pfx}_N_mc_a": oa["N_mc"],
            f"{pfx}_N_mc_b": ob["N_mc"],
            f"{pfx}_time_2hop_ms": oa["time_2hop_ms"] + ob["time_2hop_ms"],
            f"{pfx}_time_dmp_ms": oa["time_dmp_ms"] + ob["time_dmp_ms"],
            f"{pfx}_time_mc_ms": oa["time_mc_ms"] + ob["time_mc_ms"],
        }

    row: dict[str, Any] = {
        "contrast_id": c["contrast_id"],
        "source_group": canonical_source_group(c["contrast_id"]),
        "system": c["system"],
        "category": c["category"],
        "role": c["role"],
        "phase_a": c["phase_a"],
        "phase_b": c["phase_b"],
        "nodes": int(csr_a["n"]),
        "events_a": int(len(csr_a["time"])),
        "events_b": int(len(csr_b["time"])),
        "log_rate_ratio": math.log(rate_b / rate_a),
        "mu_a": float(mu_a),
        "mu_b": float(mu_b),
        "D_phys": float(D_phys),
        "D_sym": float(D_sym),
    }
    row.update(extract_shift(ev_a_phys, ev_b_phys, "phys"))
    row.update(extract_shift(ev_a_sym, ev_b_sym, "sym"))

    # Within-phase burstiness regime shifts across all 3 reference constraints (Global, Node-Lifetime, Edge-Lifetime)
    for rmode in ["global", "node_lifetime", "edge_lifetime"]:
        rk = f"ref_{rmode}"
        oa, ra = ev_a_own["orig"], ev_a_own[rk]
        ob, rb = ev_b_own["orig"], ev_b_own[rk]
        obs_a = math.log(ra["N_mc"] / oa["N_mc"])
        obs_b = math.log(rb["N_mc"] / ob["N_mc"])
        mid_a = math.log(ra["N_mid_geom"] / oa["N_mid_geom"])
        mid_b = math.log(rb["N_mid_geom"] / ob["N_mid_geom"])
        dmp_a = math.log(ra["N_dmp"] / oa["N_dmp"])
        dmp_b = math.log(rb["N_dmp"] / ob["N_dmp"])
        n2_a = math.log(ra["N_2hop"] / oa["N_2hop"])
        n2_b = math.log(rb["N_2hop"] / ob["N_2hop"])
        row[f"burst_{rmode}_obs_d"] = obs_b - obs_a
        row[f"burst_{rmode}_mid_d"] = mid_b - mid_a
        row[f"burst_{rmode}_dmp_d"] = dmp_b - dmp_a
        row[f"burst_{rmode}_2hop_d"] = n2_b - n2_a
        row[f"burst_{rmode}_obs_a"] = obs_a
        row[f"burst_{rmode}_obs_b"] = obs_b
        row[f"burst_{rmode}_frac_moved"] = 0.5 * (ra["frac_moved"] + rb["frac_moved"])
        # Within-phase certified burstiness sign (Phase A and Phase B)
        for ph_lbl, orig_d, ref_d in [("a", oa, ra), ("b", ob, rb)]:
            if ref_d["N_2hop"] > orig_d["N_UB"]:
                c_b = 1
            elif orig_d["N_2hop"] > ref_d["N_UB"]:
                c_b = -1
            else:
                c_b = 0
            row[f"burst_{rmode}_cert_{ph_lbl}"] = c_b
            obs_s = 1 if ref_d["N_mc"] > orig_d["N_mc"] else -1
            row[f"burst_{rmode}_cert_ok_{ph_lbl}"] = bool(c_b == obs_s) if c_b != 0 else np.nan
    return row


def metric_block(y_true: np.ndarray, y_pred: np.ndarray, groups: np.ndarray, n_boot: int = 2000, seed: int = 42) -> dict[str, Any]:
    """Compute contrast-level, equal-group-weighted, LOSO, and group-clustered bootstrap metrics."""
    mask = np.isfinite(y_true) & np.isfinite(y_pred)
    yt = y_true[mask]
    yp = y_pred[mask]
    gr = groups[mask]
    err = yp - yt
    r_p, p_p = stats.pearsonr(yp, yt)
    rho_s, p_s = stats.spearmanr(yp, yt)
    mae = float(np.mean(np.abs(err)))
    rmse = float(np.sqrt(np.mean(err ** 2)))
    bias = float(np.mean(err))
    slope, intercept = np.polyfit(yp, yt, 1)
    act = np.abs(yt) > 0.05
    sign_acc = float(np.mean(np.sign(yp[act]) == np.sign(yt[act]))) if np.any(act) else float("nan")

    # Equal-system (12 source groups) macro-averaged metrics & group-level means
    uniq_g = np.unique(gr)
    g_yt = np.array([yt[gr == g].mean() for g in uniq_g])
    g_yp = np.array([yp[gr == g].mean() for g in uniq_g])
    g_r = float(stats.pearsonr(g_yp, g_yt)[0]) if len(uniq_g) >= 3 else float("nan")
    g_rho = float(stats.spearmanr(g_yp, g_yt)[0]) if len(uniq_g) >= 3 else float("nan")
    g_mae = float(np.mean([np.mean(np.abs(err[gr == g])) for g in uniq_g]))

    # Leave-One-System-Out (LOSO) range for r and MAE
    loso_r = []
    loso_mae = []
    for g in uniq_g:
        keep = gr != g
        if keep.sum() >= 5:
            loso_r.append(float(stats.pearsonr(yp[keep], yt[keep])[0]))
            loso_mae.append(float(np.mean(np.abs(err[keep]))))

    # System-clustered bootstrap 95% CIs
    rng = np.random.default_rng(seed)
    boot_r, boot_mae = [], []
    by_g = [np.flatnonzero(gr == g) for g in uniq_g]
    ng = len(uniq_g)
    for _ in range(n_boot):
        draw = rng.integers(0, ng, size=ng)
        idx = np.concatenate([by_g[d] for d in draw])
        if np.std(yp[idx]) > 1e-12 and np.std(yt[idx]) > 1e-12:
            boot_r.append(float(stats.pearsonr(yp[idx], yt[idx])[0]))
            boot_mae.append(float(np.mean(np.abs(err[idx]))))

    return {
        "n_contrasts": int(len(yt)),
        "n_groups": int(ng),
        "pearson_r": float(r_p),
        "pearson_p": float(p_p),
        "pearson_r_ci95": [float(np.percentile(boot_r, 2.5)), float(np.percentile(boot_r, 97.5))],
        "spearman_rho": float(rho_s),
        "spearman_p": float(p_s),
        "mae": mae,
        "mae_ci95": [float(np.percentile(boot_mae, 2.5)), float(np.percentile(boot_mae, 97.5))],
        "rmse": rmse,
        "bias": bias,
        "ols_slope": float(slope),
        "ols_intercept": float(intercept),
        "sign_acc_gt005": sign_acc,
        "n_active_gt005": int(np.sum(act)),
        "group_level_pearson_r": g_r,
        "group_level_spearman_rho": g_rho,
        "group_macro_mae": g_mae,
        "loso_r_min": float(min(loso_r)),
        "loso_r_max": float(max(loso_r)),
        "loso_mae_max": float(max(loso_mae)),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Section 3: Strict-time upgrade of 47 retrospective perturbation contrasts.")
    parser.add_argument("--workers", type=int, default=16)
    args = parser.parse_args()

    t0 = pytime.perf_counter()
    if os.environ.get("TNC_HAZARD_DIR"):
        rpb.HAZARD_REPO = Path(os.environ["TNC_HAZARD_DIR"]).expanduser().resolve()
    contrasts = rpb.build_all_contrasts()
    print(f"[Sec3] Constructed {len(contrasts)} retrospective perturbation contrasts.", flush=True)

    # Warm up Numba JIT before spawning workers
    dt = np.array([0.0, 1.0, 2.0], dtype=np.float64)
    dp = np.array([0, 2, 4, 6], dtype=np.int64)
    df_ = np.array([0, 1, 1, 2, 0, 2], dtype=np.int64)
    exact_twohop_and_bounds_strict(dt, dp, df_, 4, 2.5, 0, 0.2)
    temporal_dmp_si_strict(dt, dp, df_, 4, 2.5, 0, 0.2)
    contagion_simple_strict(dt, dp, df_, 4, 0.2, 2.5, 0, 42)

    ctx = mp.get_context("spawn")
    rows: list[dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        for r in ex.map(_run_contrast_worker, contrasts):
            if r is not None:
                rows.append(r)

    df = pd.DataFrame(rows)
    out_csv = DATA_DIR / "fig45_perturbations_strict_upgrade.csv"
    df.to_csv(out_csv, index=False)

    groups = df["source_group"].to_numpy()
    summary: dict[str, Any] = {
        "tier_separation_note": (
            "Tier I comprises simulated strict-time SI cascade replays on empirical pre/post "
            "perturbed streams (N contrasts below). Tier II comprises independently measured "
            "biological/physical collective outcomes calibrated on baseline without post-intervention refitting."
        ),
        "n_contrasts": int(len(df)),
        "n_source_groups": int(df["source_group"].nunique()),
        "source_group_counts": df["source_group"].value_counts().to_dict(),
        "role_counts": df["role"].value_counts().to_dict(),
        "elapsed_s": float(pytime.perf_counter() - t0),
    }

    # 1. Pre->Post shift models under D_phys (baseline 10*mu_A) and D_sym (common 10*sqrt(mu_A*mu_B))
    for pfx in ["phys", "sym"]:
        yt = df[f"{pfx}_obs_mc"].to_numpy(dtype=np.float64)
        models = {}
        for mname, col in [
            ("linear_contact_rate", f"{pfx}_pred_lin"),
            ("exact_1hop", f"{pfx}_pred_1hop"),
            ("exact_2hop", f"{pfx}_pred_2hop"),
            ("sandwich_midpoint_geom", f"{pfx}_pred_mid_geom"),
            ("sandwich_midpoint_arith", f"{pfx}_pred_mid_arith"),
            ("frozen_cap4", f"{pfx}_pred_cap4"),
            ("strict_dmp", f"{pfx}_pred_dmp"),
        ]:
            models[mname] = metric_block(yt, df[col].to_numpy(dtype=np.float64), groups)

        # Certified directions & sandwich audit
        cert_mask = df[f"{pfx}_cert_dir"].to_numpy() != 0
        n_cert = int(np.sum(cert_mask))
        n_cert_ok = int(np.nansum(df.loc[cert_mask, f"{pfx}_cert_agrees_mc"]))
        sand_ok_a = int(df[f"{pfx}_sandwich_ok_a"].sum())
        sand_ok_b = int(df[f"{pfx}_sandwich_ok_b"].sum())

        # Sham vs treatment false positive & selectivity audit
        sham_df = df[df["role"] == "sham"]
        trt_df = df[df["role"] != "sham"]
        sham_cert_fp = int((sham_df[f"{pfx}_cert_dir"] != 0).sum())
        # Check if any sham certified shift was actually false vs MC or just genuine temporal drift
        sham_cert_wrong = int(
            ((sham_df[f"{pfx}_cert_dir"] != 0) & (~sham_df[f"{pfx}_cert_agrees_mc"].fillna(False))).sum()
        )
        # Interval width vs realized error diagnostic
        hw = df[f"{pfx}_half_width"].to_numpy(dtype=np.float64)
        abs_err_mid = np.abs(df[f"{pfx}_pred_mid_geom"].to_numpy(dtype=np.float64) - yt)
        abs_err_2h = np.abs(df[f"{pfx}_pred_2hop"].to_numpy(dtype=np.float64) - yt)
        rho_w_mid, p_w_mid = stats.spearmanr(hw, abs_err_mid)
        rho_w_2h, p_w_2h = stats.spearmanr(hw, abs_err_2h)
        in_interval = np.mean(
            (yt >= df[f"{pfx}_cert_lo"].to_numpy() - 1e-4)
            & (yt <= df[f"{pfx}_cert_hi"].to_numpy() + 1e-4)
        )

        # Runtime comparison (strict 2-hop/bounds vs strict DMP vs MC)
        t_2h = float(df[f"{pfx}_time_2hop_ms"].sum())
        t_dmp = float(df[f"{pfx}_time_dmp_ms"].sum())
        t_mc = float(df[f"{pfx}_time_mc_ms"].sum())

        # Large rate-shift subset (|log_rate_ratio| > 0.5)
        big_rate = df[np.abs(df["log_rate_ratio"]) > 0.5]
        big_rate_audit = {}
        if len(big_rate) >= 4:
            yt_br = big_rate[f"{pfx}_obs_mc"].to_numpy()
            for mn, col in [("sandwich_midpoint_geom", f"{pfx}_pred_mid_geom"), ("strict_dmp", f"{pfx}_pred_dmp"), ("linear_contact_rate", f"{pfx}_pred_lin")]:
                yp_br = big_rate[col].to_numpy()
                big_rate_audit[mn] = {
                    "n": int(len(big_rate)),
                    "pearson_r": float(stats.pearsonr(yp_br, yt_br)[0]),
                    "mae": float(np.mean(np.abs(yp_br - yt_br))),
                }

        summary[f"horizon_{pfx}"] = {
            "models": models,
            "certification": {
                "n_certified": n_cert,
                "frac_certified": float(n_cert / len(df)),
                "n_certified_agree_mc": n_cert_ok,
                "certified_accuracy": float(n_cert_ok / n_cert) if n_cert > 0 else float("nan"),
                "sandwich_valid_endpoints": int(sand_ok_a + sand_ok_b),
                "sandwich_total_endpoints": int(2 * len(df)),
                "delta_in_certified_interval_frac": float(in_interval),
            },
            "interval_width_vs_error": {
                "median_half_width": float(np.median(hw)),
                "spearman_width_vs_abs_err_mid": float(rho_w_mid),
                "p_width_vs_abs_err_mid": float(p_w_mid),
                "spearman_width_vs_abs_err_2hop": float(rho_w_2h),
                "p_width_vs_abs_err_2hop": float(p_w_2h),
                "median_ratio_err_to_halfwidth": float(np.median(abs_err_mid / np.maximum(hw, 1e-6))),
            },
            "sham_audit": {
                "n_sham": int(len(sham_df)),
                "n_nonsham": int(len(trt_df)),
                "sham_median_abs_obs_mc": float(np.median(np.abs(sham_df[f"{pfx}_obs_mc"]))),
                "nonsham_median_abs_obs_mc": float(np.median(np.abs(trt_df[f"{pfx}_obs_mc"]))),
                "sham_median_abs_pred_mid": float(np.median(np.abs(sham_df[f"{pfx}_pred_mid_geom"]))),
                "nonsham_median_abs_pred_mid": float(np.median(np.abs(trt_df[f"{pfx}_pred_mid_geom"]))),
                "sham_certified_nonzero_count": sham_cert_fp,
                "sham_certified_wrong_sign_count": sham_cert_wrong,
            },
            "large_rate_shift_subset": big_rate_audit,
            "runtime_ms": {
                "twohop_and_bounds_total_ms": t_2h,
                "dmp_total_ms": t_dmp,
                "mc_total_ms": t_mc,
                "speedup_bounds_vs_dmp": float(t_dmp / max(t_2h, 1e-9)),
                "speedup_bounds_vs_mc": float(t_mc / max(t_2h, 1e-9)),
            },
        }

    # 2. Alternative within-phase reference constraints (Global, Node-Lifetime, Edge-Lifetime)
    alt_refs: dict[str, Any] = {}
    for rmode in ["global", "node_lifetime", "edge_lifetime"]:
        yt_b = df[f"burst_{rmode}_obs_d"].to_numpy(dtype=np.float64)
        cert_a = df[f"burst_{rmode}_cert_a"].to_numpy()
        cert_b = df[f"burst_{rmode}_cert_b"].to_numpy()
        ok_a = df[f"burst_{rmode}_cert_ok_a"].to_numpy()
        ok_b = df[f"burst_{rmode}_cert_ok_b"].to_numpy()
        n_c = int(np.sum(cert_a != 0) + np.sum(cert_b != 0))
        n_ok = int(np.nansum(ok_a) + np.nansum(ok_b))
        alt_refs[rmode] = {
            "median_frac_moved": float(np.median(df[f"burst_{rmode}_frac_moved"])),
            "sandwich_midpoint_geom": metric_block(yt_b, df[f"burst_{rmode}_mid_d"].to_numpy(), groups),
            "strict_dmp": metric_block(yt_b, df[f"burst_{rmode}_dmp_d"].to_numpy(), groups),
            "exact_2hop": metric_block(yt_b, df[f"burst_{rmode}_2hop_d"].to_numpy(), groups),
            "within_phase_certified_count": n_c,
            "within_phase_total_phases": int(2 * len(df)),
            "within_phase_certified_agree_mc": n_ok,
        }
    summary["alternative_reference_constraints"] = alt_refs

    out_json = DATA_DIR / "fig45_perturbations_strict_upgrade.json"
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    # Print clean executive report
    print(f"\n=== SECTION 3: STRICT-TIME PERTURBATION UPGRADE (N={len(df)} contrasts, {df['source_group'].nunique()} source groups, {summary['elapsed_s']:.1f}s) ===", flush=True)
    for pfx in ["phys", "sym"]:
        h = summary[f"horizon_{pfx}"]
        print(f"\n--- Horizon: {pfx} ---")
        for mname in ["linear_contact_rate", "exact_1hop", "exact_2hop", "sandwich_midpoint_geom", "frozen_cap4", "strict_dmp"]:
            m = h["models"][mname]
            print(f"  {mname:24s}: r={m['pearson_r']:+.4f} [{m['pearson_r_ci95'][0]:+.3f},{m['pearson_r_ci95'][1]:+.3f}], "
                  f"rho={m['spearman_rho']:+.4f}, MAE={m['mae']:.4f}, slope={m['ols_slope']:.3f}, "
                  f"sign={m['sign_acc_gt005']*100:.1f}%, group_r={m['group_level_pearson_r']:+.4f}, LOSO_r=[{m['loso_r_min']:+.3f},{m['loso_r_max']:+.3f}]")
        c = h["certification"]
        w = h["interval_width_vs_error"]
        s = h["sham_audit"]
        rt = h["runtime_ms"]
        print(f"  Certification: {c['n_certified']}/{len(df)} ({100*c['frac_certified']:.1f}%) certified, "
              f"agree={c['n_certified_agree_mc']}/{c['n_certified']}, sandwich_ok={c['sandwich_valid_endpoints']}/{c['sandwich_total_endpoints']}, "
              f"in_interval={100*c['delta_in_certified_interval_frac']:.1f}%")
        print(f"  Width vs Error: rho(width, |err_mid|)={w['spearman_width_vs_abs_err_mid']:+.3f} (p={w['p_width_vs_abs_err_mid']:.2e}), "
              f"rho(width, |err_2hop|)={w['spearman_width_vs_abs_err_2hop']:+.3f} (p={w['p_width_vs_abs_err_2hop']:.2e})")
        print(f"  Sham audit (n={s['n_sham']}): med|obs| sham={s['sham_median_abs_obs_mc']:.3f} vs nonsham={s['nonsham_median_abs_obs_mc']:.3f}, "
              f"sham_cert_wrong={s['sham_certified_wrong_sign_count']}/{s['sham_certified_nonzero_count']}")
        print(f"  Runtime: bounds={rt['twohop_and_bounds_total_ms']:.0f}ms vs DMP={rt['dmp_total_ms']:.0f}ms ({rt['speedup_bounds_vs_dmp']:.2f}x), MC={rt['mc_total_ms']:.0f}ms ({rt['speedup_bounds_vs_mc']:.2f}x)")
    print("\n--- Alternative Reference Constraints (Within-Phase Burstiness Shift) ---")
    for rmode, ar in alt_refs.items():
        m = ar["sandwich_midpoint_geom"]
        d = ar["strict_dmp"]
        print(f"  {rmode:14s} (moved={100*ar['median_frac_moved']:.1f}%): Mid r={m['pearson_r']:+.4f} MAE={m['mae']:.4f} | "
              f"DMP r={d['pearson_r']:+.4f} MAE={d['mae']:.4f} | cert={ar['within_phase_certified_agree_mc']}/{ar['within_phase_certified_count']} ({ar['within_phase_total_phases']} phases)")


if __name__ == "__main__":
    main()
