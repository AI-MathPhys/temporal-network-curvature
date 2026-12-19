#!/usr/bin/env python3
"""Atlas-381 Programme — Stage 3: Multiplicity Spectra, Universal Ordering & Response Curvature.

Implements Section 2 of the Atlas-381 Dynamical Experimental Programme across ALL
scientifically eligible networks of the frozen 381-network structural Atlas cohort
and the complete 8-horizon ladder D/mu in {1, 2, 5, 10, 20, 50, 100, 200}:

  2.1 Universal ordering:
      - Computes exact native & timestamp-shuffled rank-tail spectra L_orig(m), L_shuf(m)
      - Classifies every (network, D/mu) into native dominance, shuffled dominance,
        crossing, or equality (retaining crossing & inconclusive in the denominator)
      - Runs joint window-and-shuffle bootstrap (W<=20 windows x R=5 shuffles x B=400 reps)
        with studentized simultaneous 95% bands across active ranks m=1..15 to separate
        empirical dominance from statistically supported dominance.
  2.2 Complete response-curvature suite:
      - Single-hit r=1 & multi-hit r in {2, 3, 4} over the 8-point grid
        p in {0.01, 0.02, 0.05, 0.10, 0.20, 0.35, 0.50, 0.70}
      - Capacity-limited min(c, K) for K in {1, 2, 3, 5, 10} + extremal K_max, K_min
      - Logarithmic log(1 + c), Square-root sqrt(c)
      - Linear negative control Psi(c) = c (exact Delta eta = 0)
      - Convex curvature-reversal controls: quadratic c(c-1)/2 & 2-hit indicator 1{c>=2}
      - Verifies exact Abel rank-tail identity to machine precision (< 1e-12)
      - Quantifies 15-concave-kernel agreement on dominant networks and sign-flip
        parameters on crossing networks.
  2.3 Explicit exposure-volume vs. partner-concentration decomposition:
      - Exact multiplicative (log-additive) decomposition:
          log(R_shuf / R_orig) = log(M_shuf / M_orig) + log(eta_shuf / eta_orig)
        plus exact additive Shapley volume/concentration decomposition.

Outputs:
    data/atlas381_multiplicity.csv
    data/atlas381_ordering_bootstrap.csv
    data/atlas381_multiplicity_summary.json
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

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "atlas_toolkit"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from exp_atlas_reconcile_stage2a_characterization import (  # noqa: E402
    load_fast_contiguous_csr,
)
from temporal_curvature.multiplicity import (  # noqa: E402
    build_psi_tables,
    discrete_second_difference,
    extract_source_dyad_counts,
)
from temporal_curvature.paths import get_paths  # noqa: E402
from temporal_curvature.shards import compute_mu, timestamp_shuffle  # noqa: E402

SEED = 20261212
DEFAULT_MAX_EVENTS = 150_000
HORIZON_LADDER = [1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0, 200.0]
P_GRID = [0.01, 0.02, 0.05, 0.10, 0.20, 0.35, 0.50, 0.70]
R_GRID = [1, 2, 3, 4]
CAP_GRID = [1, 2, 3, 5, 10]
N_SHUF_REPS = 5
N_WIN = 20
N_SRC = 6
N_BOOT = 400
M_BOOT_MAX = 15


def _select_matched_windows(
    t_orig: np.ndarray,
    shuf_times: list[np.ndarray],
    deadline: float,
    n_win: int,
    seed: int,
    min_ev: int = 12,
) -> np.ndarray:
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


def _spectrum_from_hist(h: np.ndarray, tot_M: float) -> np.ndarray:
    """Exact L(m) = sum_{c > m} (c - m) h[c] / tot_M for m = 1 .. len(h)-1."""
    cmax = len(h)
    Lm = np.zeros(max(1, cmax - 1), dtype=np.float64)
    if cmax > 2 and tot_M > 0:
        tail_cnt = np.cumsum(h[::-1])[::-1]
        s_tail = np.cumsum(tail_cnt[2:][::-1])[::-1]
        Lm[: len(s_tail)] = s_tail / tot_M
    return Lm


def _eval_kernel_direct_and_abel(
    h_o: np.ndarray,
    M_o: float,
    h_s: np.ndarray,
    M_s: float,
    L_o: np.ndarray,
    L_s: np.ndarray,
    psi_vals: np.ndarray,
    p_ref: float,
) -> tuple[float, float, float, float, float]:
    """Return (eta_o, eta_s, delta_eta_direct, delta_eta_abel, abs_err)."""
    # Direct normalized efficiency eta = (sum_c h[c] Psi(c)) / (M * p_ref)
    eta_o = float(np.dot(h_o, psi_vals) / (M_o * p_ref))
    eta_s = float(np.dot(h_s, psi_vals) / (M_s * p_ref))
    d_direct = eta_o - eta_s
    # Exact Abel identity: p_ref * Delta eta = sum_{m=1}^{cmax-1} Delta^2 Psi(m-1) * Delta L(m)
    d2 = discrete_second_difference(psi_vals)  # length len(psi_vals) - 2 -> corresponds to m=1..cmax-2
    m_len = min(len(d2), len(L_o))
    if m_len > 0:
        d_abel = float(np.dot(d2[:m_len], L_o[:m_len] - L_s[:m_len])) / p_ref
    else:
        d_abel = 0.0
    return eta_o, eta_s, d_direct, d_abel, abs(d_direct - d_abel)


def _worker_network_multiplicity(task: dict[str, Any]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Evaluate all eligible horizons of the 8-point ladder for one network."""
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
        "seed": SEED,
    }

    if task["elig_multiplicity_d10"] != "eligible":
        skip_row = {
            **base_meta,
            "D_over_mu": 10.0,
            "status": task["elig_multiplicity_d10"],
            "reason": task["reason_multiplicity_d10"],
        }
        return [skip_row], [skip_row]

    path = Path(task["atlas_dir"]) / str(task["local_npz_relpath"])
    loaded = load_fast_contiguous_csr(path, max_events=DEFAULT_MAX_EVENTS)
    if loaded is None:
        fail_row = {**base_meta, "D_over_mu": 10.0, "status": "computationally_unresolved", "reason": "loader_none"}
        return [fail_row], [fail_row]

    t_arr = np.asarray(loaded["time"], dtype=np.float64)
    ptr_arr = np.asarray(loaded["ptr"], dtype=np.int64)
    flat_arr = np.asarray(loaded["flat"], dtype=np.int64)
    n = int(loaded["n"])
    mu = float(compute_mu(t_arr, ptr_arr, flat_arr))
    if not (np.isfinite(mu) and mu > 0):
        fail_row = {**base_meta, "D_over_mu": 10.0, "status": "incompatible_event_representation", "reason": "invalid_mu"}
        return [fail_row], [fail_row]

    dur = float(t_arr[-1] - t_arr[0])
    shufs = [timestamp_shuffle(t_arr, ptr_arr, flat_arr, seed=SEED + 7 + 101 * r_i) for r_i in range(N_SHUF_REPS)]
    shuf_times = [s[0] for s in shufs]

    mult_rows: list[dict[str, Any]] = []
    boot_rows: list[dict[str, Any]] = []

    for d_mult in HORIZON_LADDER:
        deadline = d_mult * mu
        if dur < deadline * 1.02:
            continue
        t0_list = _select_matched_windows(t_arr, shuf_times, deadline, n_win=N_WIN, seed=SEED + int(d_mult * 100))
        if len(t0_list) < 4:
            continue

        # Collect per-window histograms & excess sums for orig and each of 5 shuffles
        streams: list[tuple[str, int, np.ndarray, np.ndarray, np.ndarray]] = [("orig", 0, t_arr, ptr_arr, flat_arr)]
        for r_i, (st, sp, sf) in enumerate(shufs):
            streams.append(("shuf", r_i, st, sp, sf))

        valid_wins: list[int] = []
        segs: dict[tuple[str, int], dict[int, tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]]] = {
            (k, ri): {} for k, ri, _, _, _ in streams
        }
        for w_idx, t0 in enumerate(t0_list):
            ok = True
            tmp = {}
            for kind, r_i, tt, pp, ff in streams:
                lo = int(np.searchsorted(tt, t0, side="left"))
                hi = int(np.searchsorted(tt, t0 + deadline, side="right"))
                if hi - lo < 4:
                    ok = False
                    break
                seg_t = tt[lo:hi] - t0
                seg_ptr = pp[lo : hi + 1] - pp[lo]
                seg_flat = ff[pp[lo] : pp[hi]]
                init_cut = min(mu, max(0.25 * deadline, 1e-9))
                first = min(max(1, int(np.searchsorted(seg_t, init_cut, side="right"))), len(seg_ptr) - 1)
                active = np.unique(seg_flat[: seg_ptr[first]])
                if len(active) == 0:
                    ok = False
                    break
                tmp[(kind, r_i)] = (seg_t, seg_ptr, seg_flat, active)
            if ok:
                valid_wins.append(w_idx)
                for ks, vs in tmp.items():
                    segs[ks][w_idx] = vs

        n_w = len(valid_wins)
        if n_w < 4:
            continue

        ex_o = np.zeros((n_w, M_BOOT_MAX), dtype=np.float64)
        m_o_vec = np.zeros(n_w, dtype=np.float64)
        ex_s_arr = np.zeros((N_SHUF_REPS, n_w, M_BOOT_MAX), dtype=np.float64)
        m_s_arr = np.zeros((N_SHUF_REPS, n_w), dtype=np.float64)

        orig_counts_all: list[np.ndarray] = []
        shuf_counts_all: list[np.ndarray] = []
        n_pairs_orig = 0
        n_pairs_shuf = 0

        for kind, r_i, _, _, _ in streams:
            for w_pos, w_idx in enumerate(valid_wins):
                seg_t, seg_ptr, seg_flat, active = segs[(kind, r_i)][w_idx]
                for c_idx in range(N_SRC):
                    s_seed = SEED + 10007 * r_i + 1009 * w_pos + c_idx
                    source = int(np.random.default_rng(s_seed).choice(active))
                    c_arr = extract_source_dyad_counts(seg_t, seg_ptr, seg_flat, n, deadline, source)
                    if kind == "orig":
                        n_pairs_orig += 1
                    else:
                        n_pairs_shuf += 1
                    if len(c_arr) == 0:
                        continue
                    c_sum = float(c_arr.sum())
                    if kind == "orig":
                        orig_counts_all.append(c_arr)
                        m_o_vec[w_pos] += c_sum
                        for m_val in range(1, M_BOOT_MAX + 1):
                            ex_o[w_pos, m_val - 1] += float(np.maximum(c_arr - m_val, 0).sum())
                    else:
                        shuf_counts_all.append(c_arr)
                        m_s_arr[r_i, w_pos] += c_sum
                        for m_val in range(1, M_BOOT_MAX + 1):
                            ex_s_arr[r_i, w_pos, m_val - 1] += float(np.maximum(c_arr - m_val, 0).sum())

        if not orig_counts_all or not shuf_counts_all:
            continue

        cat_o = np.concatenate(orig_counts_all)
        cat_s = np.concatenate(shuf_counts_all)
        # Normalize per-source expected histogram & volume so orig (1 rep) and shuf (5 reps) share exact per-source scale!
        h_o_raw = np.bincount(cat_o).astype(np.float64)
        h_s_raw = np.bincount(cat_s).astype(np.float64)
        cmax = max(len(h_o_raw), len(h_s_raw))
        # Pad by 2 so discrete_second_difference has full support up to cmax-1
        pad_len = cmax + 2
        h_o = np.zeros(pad_len, dtype=np.float64)
        h_s = np.zeros(pad_len, dtype=np.float64)
        h_o[: len(h_o_raw)] = h_o_raw / float(n_pairs_orig)
        h_s[: len(h_s_raw)] = h_s_raw / float(n_pairs_shuf)

        M_o = float(cat_o.sum()) / float(n_pairs_orig)
        M_s = float(cat_s.sum()) / float(n_pairs_shuf)
        if M_o <= 0 or M_s <= 0:
            continue

        if task.get("spectrum_dir"):
            # Sum unscaled integer frequencies before normalizing. Early division
            # accumulates visible roundoff for high multiplicities in RIS.
            L_o = _spectrum_from_hist(np.pad(h_o_raw,(0,pad_len-len(h_o_raw))),float(cat_o.sum()))
            L_s = _spectrum_from_hist(np.pad(h_s_raw,(0,pad_len-len(h_s_raw))),float(cat_s.sum()))
            pd.DataFrame(dict(rank=np.arange(len(L_o))+1,original=L_o,shuffled=L_s)).iloc[:cmax-1].to_csv(
                Path(task["spectrum_dir"])/f"spectrum_{int(d_mult)}.csv", index=False)
        else:
            L_o = _spectrum_from_hist(h_o, M_o)
            L_s = _spectrum_from_hist(h_s, M_s)
        dL = L_o - L_s

        eps = 1e-12
        max_pos = float(np.max(dL))
        min_neg = float(np.min(dL))
        if min_neg >= -eps and max_pos > eps:
            emp_regime = "orig_dominates_all_m"
        elif max_pos <= eps and min_neg < -eps:
            emp_regime = "shuf_dominates_all_m"
        elif max_pos <= eps and min_neg >= -eps:
            emp_regime = "equality"
        else:
            emp_regime = "crossing_spectra"

        k_pos_idx = int(np.argmax(dL)) + 1
        k_neg_idx = int(np.argmin(dL)) + 1

        # 2.2 Evaluate ALL response kernels & verify Abel identity to machine precision!
        cs = np.arange(pad_len, dtype=np.float64)
        psi_tab = build_psi_tables(R_GRID, P_GRID, pad_len - 1)
        abel_errs: list[float] = []

        row_m: dict[str, Any] = {
            **base_meta,
            "D_over_mu": float(d_mult),
            "status": "evaluated",
            "reason": "ok",
            "n_windows": int(n_w),
            "n_pairs_orig": int(n_pairs_orig),
            "n_shuf_reps": int(N_SHUF_REPS),
            "c_max": int(cmax - 1),
            "M_orig_per_source": M_o,
            "M_shuf_per_source": M_s,
            "vol_ratio_shuf_over_orig": M_s / M_o,
            "vol_log_ratio_shuf_over_orig": math.log(M_s / M_o),
            "L_orig_m1": float(L_o[0]),
            "L_shuf_m1": float(L_s[0]),
            "L_orig_m2": float(L_o[1]) if len(L_o) > 1 else 0.0,
            "L_shuf_m2": float(L_s[1]) if len(L_s) > 1 else 0.0,
            "L_orig_m5": float(L_o[4]) if len(L_o) > 4 else 0.0,
            "L_shuf_m5": float(L_s[4]) if len(L_s) > 4 else 0.0,
            "dL_m1": float(dL[0]),
            "max_dL": max_pos,
            "min_dL": min_neg,
            "ordering_regime": emp_regime,
            "K_max_dL": int(k_pos_idx),
            "K_min_dL": int(k_neg_idx),
            "d_eta_clip_Kmax": -float(dL[k_pos_idx - 1]),
            "d_eta_clip_Kmin": -float(dL[k_neg_idx - 1]),
        }

        concave_d_etas: list[float] = []
        # Single-hit r=1 across 8-point p grid
        p1_d_etas: list[float] = []
        for pv in P_GRID:
            psi = psi_tab[(1, pv)]
            eo, es, d_dir, d_ab, err = _eval_kernel_direct_and_abel(h_o, M_o, h_s, M_s, L_o, L_s, psi, pv)
            abel_errs.append(err)
            concave_d_etas.append(d_dir)
            p1_d_etas.append(d_dir)
            ptag = f"p{int(round(pv * 100)):02d}"
            row_m[f"d_eta_r1_{ptag}"] = d_dir
            if abs(pv - 0.20) < 1e-9:
                # 2.3 Exact volume vs concentration decomposition at primary p=0.20!
                R_o = M_o * pv * eo
                R_s = M_s * pv * es
                row_m["eta_orig_r1_p20"] = eo
                row_m["eta_shuf_r1_p20"] = es
                row_m["R_orig_r1_p20"] = R_o
                row_m["R_shuf_r1_p20"] = R_s
                row_m["conc_log_ratio_shuf_over_orig_p20"] = math.log(es / eo) if eo > 0 and es > 0 else float("nan")
                row_m["total_log_ratio_shuf_over_orig_p20"] = math.log(R_s / R_o) if R_o > 0 and R_s > 0 else float("nan")
                # Additive Shapley decomposition of R_s - R_o = vol_part + conc_part
                row_m["shapley_vol_part_p20"] = pv * (M_s - M_o) * 0.5 * (eo + es)
                row_m["shapley_conc_part_p20"] = pv * (es - eo) * 0.5 * (M_o + M_s)

        # Multi-hit r in {2, 3, 4} across 8-point p grid (normalized by p_ref = p^r for scale-free comparison)
        for rv in (2, 3, 4):
            r_d_etas = []
            for pv in P_GRID:
                psi = psi_tab[(rv, pv)]
                # Note: Psi_r(1) = 0 for r >= 2; normalize by p_ref = 1.0 (unscaled per-contact response)
                eo, es, d_dir, d_ab, err = _eval_kernel_direct_and_abel(h_o, M_o, h_s, M_s, L_o, L_s, psi, 1.0)
                abel_errs.append(err)
                r_d_etas.append(d_dir)
                if task.get("export_grid",False) or pv in (0.02, 0.10, 0.20, 0.50, 0.70):
                    ptag = f"p{int(round(pv * 100)):02d}"
                    row_m[f"d_eta_r{rv}_{ptag}"] = d_dir
            # Check if multi-hit r flips from burst-amplifying (d_eta > 0 at small p) to burst-suppressing (d_eta < 0 at large p)
            pos_ps = [P_GRID[i] for i, v in enumerate(r_d_etas) if v > 1e-12]
            neg_ps = [P_GRID[i] for i, v in enumerate(r_d_etas) if v < -1e-12]
            row_m[f"r{rv}_flips_sign_across_p"] = int(len(pos_ps) > 0 and len(neg_ps) > 0)
            row_m[f"r{rv}_first_neg_p"] = float(min(neg_ps)) if neg_ps else float("nan")

        # Capacity-limited min(c, K) for K in {1, 2, 3, 5, 10}
        for kv in CAP_GRID:
            psi = np.minimum(cs, float(kv))
            _, _, d_dir, _, err = _eval_kernel_direct_and_abel(h_o, M_o, h_s, M_s, L_o, L_s, psi, 1.0)
            abel_errs.append(err)
            concave_d_etas.append(d_dir)
            row_m[f"d_eta_cap_K{kv}"] = d_dir

        # Log(1+c), sqrt(c), linear negative control, convex quadratic & convex 2-hit controls
        for kname, psi, pref, is_conc in [
            ("log1p", np.log1p(cs), math.log(2.0), True),
            ("sqrt", np.sqrt(cs), 1.0, True),
            ("linear_ctrl", cs.copy(), 1.0, False),
            ("convex_quad_ctrl", 0.5 * cs * np.maximum(cs - 1.0, 0.0), 1.0, False),
            ("convex_2hit_ctrl", (cs >= 2).astype(np.float64), 1.0, False),
        ]:
            _, _, d_dir, _, err = _eval_kernel_direct_and_abel(h_o, M_o, h_s, M_s, L_o, L_s, psi, pref)
            abel_errs.append(err)
            if is_conc:
                concave_d_etas.append(d_dir)
            row_m[f"d_eta_{kname}"] = d_dir

        row_m["abel_max_abs_err"] = float(np.max(abel_errs))
        row_m["abel_identity_exact"] = bool(row_m["abel_max_abs_err"] < 1e-10)
        # Concave agreement across all 15 concave kernels
        all_conc_neg = all(v <= 1e-12 for v in concave_d_etas)
        all_conc_pos = all(v >= -1e-12 for v in concave_d_etas)
        row_m["all_15_concave_agree"] = int(all_conc_neg or all_conc_pos)
        # Crossing sign-flip identification (for crossing_spectra: verify capacity-clip reversal & single-hit p flip)
        row_m["crossing_cap_reversal_verified"] = int(
            (emp_regime == "crossing_spectra") and (row_m["d_eta_clip_Kmax"] < -1e-12) and (row_m["d_eta_clip_Kmin"] > 1e-12)
        )
        p1_has_pos = any(v > 1e-12 for v in p1_d_etas)
        p1_has_neg = any(v < -1e-12 for v in p1_d_etas)
        row_m["r1_flips_sign_across_p"] = int(p1_has_pos and p1_has_neg)
        mult_rows.append(row_m)

        # 2.1 Joint window-and-shuffle bootstrap (B = 400) with simultaneous 95% bands across active m=1..15!
        L_o_15 = ex_o.sum(axis=0) / max(1e-12, m_o_vec.sum())
        L_s_15 = ex_s_arr.sum(axis=(0, 1)) / max(1e-12, m_s_arr.sum())
        dL_pt = L_o_15 - L_s_15
        act_mask = (L_o_15 > 1e-6) | (L_s_15 > 1e-6)
        act_idx = np.flatnonzero(act_mask)

        if len(act_idx) == 0:
            boot_rows.append({
                **base_meta,
                "D_over_mu": float(d_mult),
                "status": "evaluated",
                "n_windows": int(n_w),
                "n_active_ranks": 0,
                "emp_regime_full_m": emp_regime,
                "point_regime_m15": "equality",
                "boot_prob_orig_dom": 0.0,
                "boot_prob_shuf_dom": 0.0,
                "boot_prob_crossing": 0.0,
                "simul_95_orig_dom": 0,
                "simul_95_shuf_dom": 0,
                "simul_95_crossing": 0,
                "stat_supported_regime": "inconclusive",
                "dL1_pt": 0.0,
                "dL1_simul_lo": 0.0,
                "dL1_simul_hi": 0.0,
            })
            continue

        brng = np.random.default_rng(SEED + 999 + int(d_mult * 17))
        dL_boot = np.zeros((N_BOOT, M_BOOT_MAX), dtype=np.float64)
        cnt_od = 0
        cnt_sd = 0
        cnt_cr = 0
        for b in range(N_BOOT):
            wi = brng.integers(0, n_w, size=n_w)
            ri = brng.integers(0, N_SHUF_REPS)
            mo_b = float(m_o_vec[wi].sum())
            ms_b = float(m_s_arr[ri, wi].sum())
            if mo_b <= 0 or ms_b <= 0:
                dL_boot[b] = dL_pt
            else:
                dL_boot[b] = (ex_o[wi].sum(axis=0) / mo_b) - (ex_s_arr[ri, wi].sum(axis=0) / ms_b)
            sub_b = dL_boot[b, act_idx]
            mx_b = float(np.max(sub_b))
            mn_b = float(np.min(sub_b))
            if mn_b >= -eps and mx_b > eps:
                cnt_od += 1
            elif mx_b <= eps and mn_b < -eps:
                cnt_sd += 1
            elif mx_b > eps and mn_b < -eps:
                cnt_cr += 1

        # Simultaneous 95% band over active ranks m in act_idx via sup-t critical value
        sub_boot = dL_boot[:, act_idx]
        sub_pt = dL_pt[act_idx]
        sd_act = np.std(sub_boot, axis=0, ddof=1)
        sd_safe = np.where(sd_act > 1e-12, sd_act, 1.0)
        z_sup = np.max(np.abs(sub_boot - sub_pt[None, :]) / sd_safe[None, :], axis=1)
        c_95 = float(np.quantile(z_sup, 0.95))
        lo_95 = sub_pt - c_95 * sd_act
        hi_95 = sub_pt + c_95 * sd_act

        sim_od = int(np.all(lo_95 >= -eps) and np.any(lo_95 > eps))
        sim_sd = int(np.all(hi_95 <= eps) and np.any(hi_95 < -eps))
        sim_cr = int(np.any(lo_95 > eps) and np.any(hi_95 < -eps))
        if sim_od:
            stat_reg = "stat_orig_dom"
        elif sim_sd:
            stat_reg = "stat_shuf_dom"
        elif sim_cr:
            stat_reg = "stat_crossing"
        else:
            stat_reg = "inconclusive"

        mx_p = float(np.max(sub_pt))
        mn_p = float(np.min(sub_pt))
        if mn_p >= -eps and mx_p > eps:
            pt_reg = "orig_dominates_m15"
        elif mx_p <= eps and mn_p < -eps:
            pt_reg = "shuf_dominates_m15"
        elif mx_p <= eps and mn_p >= -eps:
            pt_reg = "equality"
        else:
            pt_reg = "crossing_m15"

        idx0 = int(np.where(act_idx == 0)[0][0]) if 0 in act_idx else -1
        boot_rows.append({
            **base_meta,
            "D_over_mu": float(d_mult),
            "status": "evaluated",
            "n_windows": int(n_w),
            "n_active_ranks": int(len(act_idx)),
            "emp_regime_full_m": emp_regime,
            "point_regime_m15": pt_reg,
            "boot_prob_orig_dom": cnt_od / float(N_BOOT),
            "boot_prob_shuf_dom": cnt_sd / float(N_BOOT),
            "boot_prob_crossing": cnt_cr / float(N_BOOT),
            "simul_95_orig_dom": sim_od,
            "simul_95_shuf_dom": sim_sd,
            "simul_95_crossing": sim_cr,
            "stat_supported_regime": stat_reg,
            "dL1_pt": float(dL_pt[0]),
            "dL1_simul_lo": float(lo_95[idx0]) if idx0 >= 0 else float("nan"),
            "dL1_simul_hi": float(hi_95[idx0]) if idx0 >= 0 else float("nan"),
        })

    if not mult_rows:
        fail_row = {**base_meta, "D_over_mu": 10.0, "status": "statistically_ineligible", "reason": "no_valid_horizon_windows"}
        return [fail_row], [fail_row]
    return mult_rows, boot_rows


def main() -> None:
    parser = argparse.ArgumentParser(description="Atlas-381 Stage 3: Multiplicity Spectra & Ordering Bootstrap.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--workers", type=int, default=20)
    args = parser.parse_args()

    t0 = time.time()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"
    elig = pd.read_csv(data_dir / "atlas381_eligibility.csv")
    assert len(elig) == 381

    # Warm up Numba JIT
    _t = np.array([0.0, 1.0, 2.0], dtype=np.float64)
    _p = np.array([0, 2, 4, 6], dtype=np.int64)
    _f = np.array([0, 1, 0, 1, 0, 2], dtype=np.int64)
    extract_source_dyad_counts(_t, _p, _f, 3, 5.0, 0)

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
            "elig_multiplicity_d10": str(r["elig_multiplicity_d10"]),
            "reason_multiplicity_d10": str(r["reason_multiplicity_d10"]),
            "local_npz_relpath": str(r["local_npz_relpath"]) if pd.notna(r["local_npz_relpath"]) else "",
            "atlas_dir": str(atlas_dir),
        })

    print(f"[Stage 3] Running multiplicity spectra & bootstrap across 381 networks x 8 horizons ({args.workers} workers)...", flush=True)
    ctx = mp.get_context("spawn")
    mult_all: list[dict[str, Any]] = []
    boot_all: list[dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        done_c = 0
        for m_rows, b_rows in ex.map(_worker_network_multiplicity, tasks):
            mult_all.extend(m_rows)
            boot_all.extend(b_rows)
            done_c += 1
            if done_c % 50 == 0 or done_c == len(tasks):
                print(f"  [Stage 3] Completed {done_c}/{len(tasks)} networks ({time.time()-t0:.1f}s)", flush=True)

    mdf = pd.DataFrame(mult_all).sort_values(["D_over_mu", "dataset_id"]).reset_index(drop=True)
    bdf = pd.DataFrame(boot_all).sort_values(["D_over_mu", "dataset_id"]).reset_index(drop=True)
    mdf.to_csv(data_dir / "atlas381_multiplicity.csv", index=False)
    bdf.to_csv(data_dir / "atlas381_ordering_bootstrap.csv", index=False)

    # Summary statistics across horizons, domains, and regions
    ev_m = mdf[mdf["status"] == "evaluated"].copy()
    ev_b = bdf[bdf["status"] == "evaluated"].copy()
    by_h = {}
    for dm, g in ev_m.groupby("D_over_mu"):
        vc = g["ordering_regime"].value_counts().to_dict()
        n_g = len(g)
        n_dom = int(vc.get("orig_dominates_all_m", 0) + vc.get("shuf_dominates_all_m", 0))
        dom_sub = g[g["ordering_regime"].isin(["orig_dominates_all_m", "shuf_dominates_all_m"])]
        crs_sub = g[g["ordering_regime"] == "crossing_spectra"]
        gb = ev_b[ev_b["D_over_mu"] == dm]
        bvc = gb["stat_supported_regime"].value_counts().to_dict()
        # Family-weighted dominance fraction
        fam_w = 1.0 / g.groupby("canonical_family_id")["dataset_id"].transform("count")
        fam_w = fam_w / fam_w.sum()
        fam_dom_frac = float(np.sum(fam_w * g["ordering_regime"].isin(["orig_dominates_all_m", "shuf_dominates_all_m"]).to_numpy(float)))
        fam_orig_dom_frac = float(np.sum(fam_w * (g["ordering_regime"] == "orig_dominates_all_m").to_numpy(float)))

        by_h[f"D{int(dm)}"] = {
            "n_networks": int(n_g),
            "n_canonical_families": int(g["canonical_family_id"].nunique()),
            "empirical_counts": {str(k): int(v) for k, v in vc.items()},
            "empirical_universal_dom_frac_net": float(n_dom / max(1, n_g)),
            "empirical_universal_dom_frac_famw": fam_dom_frac,
            "empirical_orig_dom_frac_famw": fam_orig_dom_frac,
            "stat_supported_counts": {str(k): int(v) for k, v in bvc.items()},
            "stat_supported_dom_frac_net": float((bvc.get("stat_orig_dom", 0) + bvc.get("stat_shuf_dom", 0)) / max(1, len(gb))),
            "all_15_concave_agree_on_dom": float(dom_sub["all_15_concave_agree"].mean()) if len(dom_sub) else float("nan"),
            "crossing_cap_reversal_verified": f"{int(crs_sub['crossing_cap_reversal_verified'].sum())}/{len(crs_sub)}",
            "abel_max_abs_err": float(g["abel_max_abs_err"].max()),
            "linear_ctrl_max_abs": float(g["d_eta_linear_ctrl"].abs().max()),
            "convex_reversal_frac_on_orig_dom": float(
                (g.loc[g["ordering_regime"] == "orig_dominates_all_m", "d_eta_convex_quad_ctrl"] > 0).mean()
            ) if (g["ordering_regime"] == "orig_dominates_all_m").any() else float("nan"),
        }

    # Domain & region breakdown at primary D=10*mu
    m10 = ev_m[ev_m["D_over_mu"] == 10.0]
    b10 = ev_b[ev_b["D_over_mu"] == 10.0]
    by_dom_10 = {}
    for dom, g in m10.groupby("canonical_domain", sort=True):
        gb = b10[b10["canonical_domain"] == dom]
        by_dom_10[str(dom)] = {
            "n_networks": int(len(g)),
            "n_families": int(g["canonical_family_id"].nunique()),
            "emp_dom_frac": float(g["ordering_regime"].isin(["orig_dominates_all_m", "shuf_dominates_all_m"]).mean()),
            "emp_orig_dom_frac": float((g["ordering_regime"] == "orig_dominates_all_m").mean()),
            "emp_crossing_frac": float((g["ordering_regime"] == "crossing_spectra").mean()),
            "stat_dom_frac": float(gb["stat_supported_regime"].isin(["stat_orig_dom", "stat_shuf_dom"]).mean()) if len(gb) else float("nan"),
        }
    by_reg_10 = {}
    for reg, g in m10.groupby("region_k9", sort=True):
        gb = b10[b10["region_k9"] == reg]
        by_reg_10[f"R{int(reg)}"] = {
            "n_networks": int(len(g)),
            "n_families": int(g["canonical_family_id"].nunique()),
            "emp_dom_frac": float(g["ordering_regime"].isin(["orig_dominates_all_m", "shuf_dominates_all_m"]).mean()),
            "emp_orig_dom_frac": float((g["ordering_regime"] == "orig_dominates_all_m").mean()),
            "emp_crossing_frac": float((g["ordering_regime"] == "crossing_spectra").mean()),
            "stat_dom_frac": float(gb["stat_supported_regime"].isin(["stat_orig_dom", "stat_shuf_dom"]).mean()) if len(gb) else float("nan"),
        }

    # Multi-hit r-flip statistics at D=10*mu
    rhit_flips_10 = {
        f"r={rv}": {
            "n_flip_across_p": int(m10[f"r{rv}_flips_sign_across_p"].sum()),
            "frac_flip_across_p": float(m10[f"r{rv}_flips_sign_across_p"].mean()),
        }
        for rv in (2, 3, 4)
    }

    summary = {
        "elapsed_sec": round(time.time() - t0, 2),
        "total_evaluated_network_horizon_pairs": int(len(ev_m)),
        "global_abel_max_abs_err": float(ev_m["abel_max_abs_err"].max()),
        "global_linear_ctrl_max_abs": float(ev_m["d_eta_linear_ctrl"].abs().max()),
        "by_horizon": by_h,
        "by_domain_d10": by_dom_10,
        "by_region_k9_d10": by_reg_10,
        "multihit_sign_flips_d10": rhit_flips_10,
    }
    with open(data_dir / "atlas381_multiplicity_summary.json", "w") as f:
        json.dump(summary, f, indent=2)

    print(f"\n[Stage 3] ALL DONE in {time.time()-t0:.1f}s!", flush=True)
    print(f"  Total (network, horizon) pairs: {len(ev_m)} | Abel max abs err: {summary['global_abel_max_abs_err']:.2e} | Linear ctrl max: {summary['global_linear_ctrl_max_abs']:.2e}")
    for hk, hv in by_h.items():
        print(f"  {hk:4s}: n={hv['n_networks']:3d} ({hv['n_canonical_families']:3d} fam) | emp dom={hv['empirical_universal_dom_frac_net']*100:5.1f}% (fam-wt={hv['empirical_universal_dom_frac_famw']*100:5.1f}%) | stat 95% dom={hv['stat_supported_dom_frac_net']*100:5.1f}% | 15-conc agree={hv['all_15_concave_agree_on_dom']*100:.1f}% | cross rev={hv['crossing_cap_reversal_verified']}")


if __name__ == "__main__":
    main()
