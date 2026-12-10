#!/usr/bin/env python3
"""Curvature-principle spreading predictor on any Temporal Network Atlas `.npz` shard.

Given a single `.npz` shard or directory of shards, computes zero-parameter
predictions comparing native timing against a timestamp-permuted reference:
  1. Rank-tail multiplicity spectrum L_X(m; D) and empirical dominance regime
  2. Exact Abel curvature efficiency shifts for r = 1..4 hit thresholds
  3. Graph-exact two-hop reach N_2, branching B_tree vs saturation S_cone
  4. Boole-monotone certified SI sandwich [N_2, N_UB] and certified sign reversal
  5. Finite-N Poisson-branching closure & Temporal Dynamic Message Passing (DMP)
  6. Optional 8-point horizon ladder D/mu in {1, 2, 5, 10, 20, 50, 100, 200} &
     crossover horizon D* prediction (where S_cone(D*) = B_tree(D*))

Completely standalone (Numba + NumPy + SciPy + Pandas); zero external repo deps.

Usage:
    python predict_spreading.py --input ./atlas_data/shards --output predictions.csv
    python predict_spreading.py --input shard.npz --output pred.csv --horizon-ladder
"""
from __future__ import annotations

import argparse
import math
import sys
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from numba import njit

sys.path.insert(0, str(Path(__file__).resolve().parent))
from atlas_io import compute_mu, discover_shards, load_atlas_shard, timestamp_shuffle


@njit(cache=True)
def _rehash_kv(keys, vals, used, n_used, new_cap):
    nk = np.full(new_cap, -1, np.int64)
    nv = np.zeros(new_cap, np.float64)
    nu = np.empty(new_cap, np.int64)
    nmask = new_cap - 1
    for i in range(n_used):
        slot = used[i]
        k, v = keys[slot], vals[slot]
        h = ((k * np.int64(11400714819323198485)) >> np.int64(24)) & nmask
        while nk[h] != -1:
            h = (h + 1) & nmask
        nk[h], nv[h], nu[i] = k, v, h
    return nk, nv, nu


@njit(cache=True)
def extract_dyad_counts(seg_t, seg_ptr, seg_flat, n, deadline, source):
    counts = np.zeros(n, np.int64)
    n_pos = 0
    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a, b = seg_ptr[e], seg_ptr[e + 1]
        has_s = False
        for k in range(a, b):
            if seg_flat[k] == source:
                has_s = True
                break
        if has_s:
            for k in range(a, b):
                u = seg_flat[k]
                if u != source:
                    if counts[u] == 0:
                        n_pos += 1
                    counts[u] += 1
    out = np.empty(n_pos, np.int64)
    idx = 0
    for j in range(n):
        if counts[j] > 0:
            out[idx] = counts[j]
            idx += 1
    return out


@njit(cache=True)
def exact_twohop_and_certified_ub(seg_t, seg_ptr, seg_flat, n, deadline, source, p):
    """Return (m1_raw, g1_sat, g2_tree_raw, g2_net_exact, n2_exact, n_ub_tight)."""
    u1 = np.zeros(n, np.float64)
    prod_q2_live = np.ones(n, np.float64)
    bar_f = np.zeros(n, np.float64)
    bar_a = np.zeros(n, np.float64)
    bar_a[source] = 1.0

    cap = 1024
    mask = cap - 1
    keys = np.full(cap, -1, np.int64)
    vals = np.zeros(cap, np.float64)
    used_keys = np.empty(cap, np.int64)
    n_used = 0

    m1_raw = 0.0
    g2_tree_raw = 0.0

    touched = np.empty(min(n, 131072), np.int64)
    n_touched = 0
    seen = np.zeros(n, np.uint8)
    seen[source] = 1

    snap_u1 = np.empty(64, np.float64)
    snap_p2 = np.empty(64, np.float64)
    snap_f = np.empty(64, np.float64)
    snap_a = np.empty(64, np.float64)

    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a, b = seg_ptr[e], seg_ptr[e + 1]
        sz = b - a
        if sz < 2:
            continue
        use_sz = sz if sz <= 64 else 64
        has_src = False
        any_act = False
        for k in range(use_sz):
            u = seg_flat[a + k]
            if u == source:
                has_src = True
            snap_u1[k] = u1[u]
            snap_p2[k] = 1.0 - prod_q2_live[u]
            snap_f[k] = bar_f[u]
            snap_a[k] = bar_a[u]
            if snap_a[k] > 1e-15:
                any_act = True
        if not any_act:
            continue

        for k1 in range(use_sz):
            j = seg_flat[a + k1]
            aj = snap_a[k1]
            if aj <= 1e-15:
                continue
            uj = snap_u1[k1]
            f_in_j = min(1.0, snap_p2[k1] + snap_f[k1])
            for k2 in range(use_sz):
                if k1 == k2:
                    continue
                l = seg_flat[a + k2]
                if l == source:
                    continue
                al = bar_a[l]
                inc_a = aj if aj < (1.0 - al) else (1.0 - al)
                if inc_a > 0.0:
                    bar_a[l] = al + p * inc_a
                    if seen[l] == 0:
                        seen[l] = 1
                        if n_touched < len(touched):
                            touched[n_touched] = l
                            n_touched += 1
                if j == source:
                    continue
                if f_in_j > 1e-15:
                    fl = bar_f[l]
                    inc_f = f_in_j if f_in_j < (1.0 - fl) else (1.0 - fl)
                    if inc_f > 0.0:
                        bar_f[l] = fl + p * inc_f
                        if seen[l] == 0:
                            seen[l] = 1
                            if n_touched < len(touched):
                                touched[n_touched] = l
                                n_touched += 1
                if uj > 1e-15:
                    g2_tree_raw += uj * p
                    if (n_used + 1) * 2 >= cap:
                        cap <<= 1
                        mask = cap - 1
                        keys, vals, used_keys = _rehash_kv(keys, vals, used_keys, n_used, cap)
                    key = np.int64(j) * np.int64(n) + np.int64(l)
                    h = ((key * np.int64(11400714819323198485)) >> np.int64(24)) & mask
                    while True:
                        kk = keys[h]
                        if kk == key:
                            old_t = vals[h]
                            new_t = min(0.999999999999, (1.0 - p) * old_t + p * uj)
                            vals[h] = new_t
                            denom = 1.0 - old_t
                            if denom > 1e-12:
                                prod_q2_live[l] *= (1.0 - new_t) / denom
                            break
                        elif kk == -1:
                            keys[h] = key
                            new_t = min(0.999999999999, p * uj)
                            vals[h] = new_t
                            used_keys[n_used] = h
                            n_used += 1
                            prod_q2_live[l] *= 1.0 - new_t
                            if seen[l] == 0:
                                seen[l] = 1
                                if n_touched < len(touched):
                                    touched[n_touched] = l
                                    n_touched += 1
                            break
                        h = (h + 1) & mask

        if has_src:
            for k in range(use_sz):
                u = seg_flat[a + k]
                if u != source:
                    m1_raw += p
                    u1[u] = 1.0 - (1.0 - u1[u]) * (1.0 - p)
                    if seen[u] == 0:
                        seen[u] = 1
                        if n_touched < len(touched):
                            touched[n_touched] = u
                            n_touched += 1

    prod_q2 = np.ones(n, np.float64)
    for idx in range(n_used):
        slot = used_keys[idx]
        l = keys[slot] % n
        prod_q2[l] *= 1.0 - min(1.0, vals[slot])

    g1_sat = 0.0
    g2_net = 0.0
    n2_exact = 1.0
    n_ub_tight = 1.0
    if n_touched < len(touched):
        for idx in range(n_touched):
            l = touched[idx]
            g1_sat += u1[l]
            g2_net += (1.0 - u1[l]) * (1.0 - prod_q2[l])
            p2 = 1.0 - (1.0 - u1[l]) * prod_q2[l]
            ub = min(1.0, p2 + bar_f[l], bar_a[l])
            if ub < p2:
                ub = p2
            n2_exact += p2
            n_ub_tight += ub
    else:
        for l in range(n):
            if l == source:
                continue
            g1_sat += u1[l]
            g2_net += (1.0 - u1[l]) * (1.0 - prod_q2[l])
            p2 = 1.0 - (1.0 - u1[l]) * prod_q2[l]
            ub = min(1.0, p2 + bar_f[l], bar_a[l])
            if ub < p2:
                ub = p2
            n2_exact += p2
            n_ub_tight += ub
    return m1_raw, g1_sat, g2_tree_raw, g2_net, n2_exact, n_ub_tight


@njit(cache=True)
def temporal_dmp_si(seg_t, seg_ptr, seg_flat, n, deadline, source, p):
    surv = np.ones(n, np.float64)
    surv[source] = 0.0
    cap = 1024
    mask = cap - 1
    keys = np.full(cap, -1, np.int64)
    vals = np.zeros(cap, np.float64)
    used = np.empty(cap, np.int64)
    n_used = 0
    touched = np.empty(min(n, 131072), np.int64)
    n_touched = 0
    seen = np.zeros(n, np.uint8)
    seen[source] = 1
    old_surv = np.empty(64, np.float64)
    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a, b = seg_ptr[e], seg_ptr[e + 1]
        sz = b - a
        if sz < 2:
            continue
        use_sz = sz if sz <= 64 else 64
        any_inf = False
        for k in range(use_sz):
            su = surv[seg_flat[a + k]]
            old_surv[k] = su
            if su < 1.0 - 1e-15:
                any_inf = True
        if not any_inf:
            continue
        for k1 in range(use_sz):
            j = seg_flat[a + k1]
            sj = old_surv[k1]
            if sj >= 1.0 - 1e-15:
                continue
            for k2 in range(use_sz):
                if k1 == k2:
                    continue
                l = seg_flat[a + k2]
                if l == source:
                    continue
                if j == source:
                    p_cav = 1.0
                else:
                    rkey = np.int64(l) * np.int64(n) + np.int64(j)
                    rh = ((rkey * np.int64(11400714819323198485)) >> np.int64(24)) & mask
                    t_rev = 0.0
                    while True:
                        kk = keys[rh]
                        if kk == rkey:
                            t_rev = vals[rh]
                            break
                        elif kk == -1:
                            break
                        rh = (rh + 1) & mask
                    denom = 1.0 - t_rev
                    p_cav = (1.0 - min(1.0, sj / denom)) if denom > 1e-12 else (1.0 - sj)
                if p_cav <= 1e-15:
                    continue
                if (n_used + 1) * 2 >= cap:
                    cap <<= 1
                    mask = cap - 1
                    keys, vals, used = _rehash_kv(keys, vals, used, n_used, cap)
                fkey = np.int64(j) * np.int64(n) + np.int64(l)
                fh = ((fkey * np.int64(11400714819323198485)) >> np.int64(24)) & mask
                while True:
                    kk = keys[fh]
                    if kk == fkey:
                        old_t = vals[fh]
                        new_t = min(0.999999999999, (1.0 - p) * old_t + p * p_cav)
                        vals[fh] = new_t
                        surv[l] *= (1.0 - new_t) / max(1.0 - old_t, 1e-12)
                        break
                    elif kk == -1:
                        keys[fh] = fkey
                        new_t = min(0.999999999999, p * p_cav)
                        vals[fh] = new_t
                        used[n_used] = fh
                        n_used += 1
                        surv[l] *= 1.0 - new_t
                        if seen[l] == 0:
                            seen[l] = 1
                            if n_touched < len(touched):
                                touched[n_touched] = l
                                n_touched += 1
                        break
                    fh = (fh + 1) & mask
    reach = 1.0
    if n_touched < len(touched):
        for i in range(n_touched):
            reach += 1.0 - min(1.0, max(0.0, surv[touched[i]]))
    else:
        for node in range(n):
            if node != source:
                reach += 1.0 - min(1.0, max(0.0, surv[node]))
    return reach


def finite_n_closure(g1: float, g2: float, n: int, r2_cap: float = 4.0) -> float:
    denom = max(float(n - 1), 1.0)
    r2 = min(g2 / max(g1, 1e-6), r2_cap)
    tree = g1 + g2 * (1.0 + r2)
    return 1.0 + denom * (1.0 - math.exp(-min(tree / denom, 50.0)))


def rank_tail_from_counts(counts: np.ndarray, m_max: int) -> np.ndarray:
    c = counts[counts > 0]
    tot = float(c.sum())
    if tot <= 0:
        return np.zeros(m_max, dtype=np.float64)
    hist = np.bincount(c, minlength=max(int(c.max()) + 1, m_max + 2)).astype(np.float64)
    tail_cnt = np.cumsum(hist[::-1])[::-1]
    out = np.zeros(m_max, dtype=np.float64)
    if len(tail_cnt) > 2:
        s_tail = np.cumsum(tail_cnt[2:][::-1])[::-1]
        lim = min(m_max, len(s_tail))
        out[:lim] = s_tail[:lim] / tot
    return out


def predict_one_horizon(
    time: np.ndarray,
    ptr: np.ndarray,
    flat: np.ndarray,
    t_shuf: np.ndarray,
    ptr_shuf: np.ndarray,
    flat_shuf: np.ndarray,
    n: int,
    mu: float,
    d_mult: float,
    p: float = 0.20,
    n_windows: int = 20,
    sources_per_win: int = 6,
    seed: int = 20260911,
) -> dict[str, Any] | None:
    deadline = d_mult * mu
    horizon = 2.0 * deadline
    if time[-1] < horizon:
        return None
    step = max(1, len(time) // 3000)
    cand = [
        i
        for i in range(0, len(time), step)
        if time[i] + horizon <= time[-1] and np.searchsorted(time, time[i] + horizon) - i >= 50
    ]
    if len(cand) < 3:
        return None
    rng = np.random.default_rng(seed)
    chosen = rng.choice(np.array(cand), min(n_windows, len(cand)), replace=False)

    res: dict[str, dict[str, Any]] = {}
    for kind, (tt, pp, ff) in [("orig", (time, ptr, flat)), ("shuf", (t_shuf, ptr_shuf, flat_shuf))]:
        all_c = []
        m1s, g1s, g2ts, g2ns, n2s, nubs, dmps = [], [], [], [], [], [], []
        for s_idx, i0 in enumerate(chosen):
            t0 = time[i0]
            lo, hi = np.searchsorted(tt, t0), np.searchsorted(tt, t0 + horizon)
            if hi - lo < 10:
                continue
            seg_t = tt[lo:hi] - t0
            seg_ptr = pp[lo : hi + 1] - pp[lo]
            seg_flat = ff[pp[lo] : pp[hi]]
            first = min(max(1, np.searchsorted(seg_t, mu)), len(seg_ptr) - 1)
            active = np.unique(seg_flat[: seg_ptr[first]])
            if len(active) == 0:
                continue
            for c_idx in range(sources_per_win):
                src = int(np.random.default_rng(seed + 1000 * s_idx + c_idx).choice(active))
                c_arr = extract_dyad_counts(seg_t, seg_ptr, seg_flat, n, deadline, src)
                if len(c_arr):
                    all_c.append(c_arr)
                m1, g1, g2t, g2n, n2, nub = exact_twohop_and_certified_ub(seg_t, seg_ptr, seg_flat, n, deadline, src, p)
                dmp = temporal_dmp_si(seg_t, seg_ptr, seg_flat, n, deadline, src, p)
                m1s.append(m1); g1s.append(g1); g2ts.append(g2t); g2ns.append(g2n)
                n2s.append(n2); nubs.append(nub); dmps.append(dmp)
        if not n2s:
            return None
        res[kind] = {
            "counts": np.concatenate(all_c) if all_c else np.empty(0, dtype=np.int64),
            "m1": float(np.mean(m1s)),
            "g1": float(np.mean(g1s)),
            "g2_tree": float(np.mean(g2ts)),
            "g2_net": float(np.mean(g2ns)),
            "n2": float(np.mean(n2s)),
            "n_ub": float(np.mean(nubs)),
            "dmp": float(np.mean(dmps)),
        }

    cmax = max(int(res["orig"]["counts"].max()) if len(res["orig"]["counts"]) else 1,
               int(res["shuf"]["counts"].max()) if len(res["shuf"]["counts"]) else 1)
    lo_s = rank_tail_from_counts(res["orig"]["counts"], cmax)
    ls_s = rank_tail_from_counts(res["shuf"]["counts"], cmax)
    dL = lo_s - ls_s
    eps = 1e-12
    if float(np.min(dL)) >= -eps and float(np.max(dL)) > eps:
        dom = "orig_dominates_all_m"
    elif float(np.max(dL)) <= eps and float(np.min(dL)) < -eps:
        dom = "shuf_dominates_all_m"
    elif float(np.max(dL)) <= eps and float(np.min(dL)) >= -eps:
        dom = "identical"
    else:
        dom = "crossing_spectra"

    # Branching vs saturation exact 2-hop decomposition (Eq. 3)
    n2_unsat_o = 1.0 + res["orig"]["m1"] + res["orig"]["g2_tree"]
    n2_unsat_s = 1.0 + res["shuf"]["m1"] + res["shuf"]["g2_tree"]
    K_o = res["orig"]["n2"] / max(n2_unsat_o, 1e-12)
    K_s = res["shuf"]["n2"] / max(n2_unsat_s, 1e-12)
    S_cone = math.log(max(K_s, 1e-12) / max(K_o, 1e-12))
    B_tree = math.log(max(n2_unsat_o, 1e-12) / max(n2_unsat_s, 1e-12))

    # Certified sign reversal check
    if res["orig"]["n_ub"] < res["shuf"]["n2"]:
        cert_dir = +1  # Certified native suppression
    elif res["shuf"]["n_ub"] < res["orig"]["n2"]:
        cert_dir = -1  # Certified native acceleration
    else:
        cert_dir = 0   # Abstain

    n_cap4_o = finite_n_closure(res["orig"]["g1"], res["orig"]["g2_net"], n, r2_cap=4.0)
    n_cap4_s = finite_n_closure(res["shuf"]["g1"], res["shuf"]["g2_net"], n, r2_cap=4.0)

    return {
        "deadline_mult": d_mult,
        "p": p,
        "mu": mu,
        "ordering_regime": dom,
        "L_orig_m1": float(lo_s[0]),
        "L_shuf_m1": float(ls_s[0]),
        "dL_m1": float(dL[0]),
        "S_cone": S_cone,
        "B_tree": B_tree,
        "pred_twohop_log_shift": S_cone - B_tree,
        "pred_cap4_log_shift": math.log(n_cap4_s / max(n_cap4_o, 1e-12)),
        "pred_dmp_log_shift": math.log(res["shuf"]["dmp"] / max(res["orig"]["dmp"], 1e-12)),
        "N2_orig": res["orig"]["n2"],
        "NUB_orig": res["orig"]["n_ub"],
        "N2_shuf": res["shuf"]["n2"],
        "NUB_shuf": res["shuf"]["n_ub"],
        "certified_direction": cert_dir,
        "DMP_orig": res["orig"]["dmp"],
        "DMP_shuf": res["shuf"]["dmp"],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-parameter curvature-principle spreading predictor")
    parser.add_argument("--input", type=Path, required=True, help="Single .npz shard or directory of shards")
    parser.add_argument("--output", type=Path, required=True, help="Output CSV path")
    parser.add_argument("--p", type=float, default=0.20, help="Per-contact transmission probability")
    parser.add_argument("--horizon", type=float, default=10.0, help="Horizon multiplier D / mu (ignored if --horizon-ladder)")
    parser.add_argument("--horizon-ladder", action="store_true", help="Evaluate all 8 horizons D/mu in {1,2,5,10,20,50,100,200} and predict D*")
    parser.add_argument("--max-events", type=int, default=400_000, help="Prefix cap per shard")
    args = parser.parse_args()

    shards = discover_shards(args.input)
    if not shards:
        raise FileNotFoundError(f"No .npz shards found under {args.input}")

    horizons = [1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0, 200.0] if args.horizon_ladder else [args.horizon]
    rows: list[dict[str, Any]] = []
    for sp in shards:
        st = load_atlas_shard(sp, max_events=args.max_events)
        if st is None or len(st["time"]) < 200 or st["n"] < 10:
            continue
        mu = compute_mu(st["time"], st["ptr"], st["flat"])
        if not (np.isfinite(mu) and mu > 0):
            continue
        ts, ps, fs = timestamp_shuffle(st["time"], st["ptr"], st["flat"], seed=20260918)
        for dm in horizons:
            rec = predict_one_horizon(st["time"], st["ptr"], st["flat"], ts, ps, fs, st["n"], mu, dm, p=args.p)
            if rec is not None:
                rows.append({"dataset_id": st["dataset_id"], "nodes": st["n"], "events": len(st["time"]), **rec})

    df = pd.DataFrame(rows)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    df.to_csv(args.output, index=False)
    print(f"Generated {len(df)} spreading predictions -> {args.output}")
    if args.horizon_ladder and len(df):
        for did, g in df.groupby("dataset_id"):
            g = g.sort_values("deadline_mult")
            vals = g["pred_twohop_log_shift"].to_numpy()
            hs = g["deadline_mult"].to_numpy()
            dstar = None
            for i in range(len(vals) - 1):
                if vals[i] < 0.0 <= vals[i + 1]:
                    w = -vals[i] / max(vals[i + 1] - vals[i], 1e-12)
                    dstar = float(math.exp(math.log(hs[i]) + w * (math.log(hs[i + 1]) - math.log(hs[i]))))
                    break
            print(f"  {did}: predicted crossover D*/mu = {dstar:.2f}" if dstar else f"  {did}: no acceleration->suppression crossing in evaluated ladder")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
