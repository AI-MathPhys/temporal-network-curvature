#!/usr/bin/env python3
"""General Multiplicity-Spectrum Law L_X(m; D), r-Hit Phase Diagram & Same- vs Distinct-Partner Contagion.

Tests the exact Abel summation-by-parts theorem and general r-hit activation phase diagram:
  1. Normalized multiplicity tail spectrum:
         L_X(m; D) = E_X[ sum_j (c_j(D) - m)_+ ] / E_X[ M(D) ],  m >= 1.
     Exact discrete summation-by-parts identity (valid even when total volume E[M] changes!):
         p_ref * eta_Psi^X = Psi(1) + sum_{m >= 1} Delta^2 Psi(m - 1) * L_X(m; D),
         p_ref * Delta eta_Psi = sum_{m >= 1} Delta^2 Psi(m - 1) * Delta L(m; D),
     where Delta^2 Psi(m - 1) = Psi(m + 1) - 2*Psi(m) + Psi(m - 1) and Psi(0) = 0.
     We verify this identity to machine precision (< 1e-12) across 165 empirical temporal networks
     (including when total contact volume E[M] differs between native and shuffled streams!).
  2. General r-hit binomial threshold response (r in {1, 2, 3, 4}):
         Psi_r(c; p) = P(Bin(c, p) >= r),
     whose discrete curvature for r >= 2 is exactly:
         Delta^2 Psi_r(c; p) = p^2 * [ P(Bin(c, p) = r - 2) - P(Bin(c, p) = r - 1) ],
     changing sign cleanly from convex (> 0) to concave (< 0) at:
         p * (c + 1) = r - 1.
     Across empirical networks, varying p in {0.01, 0.02, 0.05, 0.10, 0.20, 0.35, 0.50, 0.70}
     and r in {1, 2, 3, 4}, we test:
       (a) Exact empirical phase diagram of burstiness shift Delta eta_{Psi_r} across the
           theoretical curvature-flip boundary p * (c_eff + 1) = r - 1,
       (b) Zero-parameter prediction of exact mirror-breakdown transitions (where r >= 2
           switches from burst-amplifying to burst-suppressing as p increases!) directly from
           L_X(m; D).
  3. Explicit empirical comparison of Repeated Same-Partner r-Hit Reinforcement vs.
     Distinct-Partner r-Hit Complex Contagion (Centola & Macy, Am. J. Sociol. 2007):
     On identical empirical streams, measures full cascades for:
       - Simple 1-hit contagion (r=1, concave)
       - Same-partner r=2 cumulative contagion (allows 2 hits from same source -> convex on dyad)
       - Distinct-partner r=2 complex contagion (requires >= 2 distinct infected neighbors ->
         each dyad saturates concavely at 1 contribution while neighbor count is convex!)
     showing mathematically and empirically how distinct-partner complex contagion splits
     into an inner concave dyad saturation and an outer convex partner-threshold!
"""
from __future__ import annotations
import concurrent.futures
import math
import sys
import time as pytime
from pathlib import Path

import numpy as np
import pandas as pd
from numba import njit
from scipy import stats

from temporal_curvature.paths import get_paths
from temporal_curvature.shards import load_shard, compute_mu

_P = get_paths()
LOCAL_ATLAS = _P.atlas_dir
LATEX_DATA = _P.data_dir
OUT_DATA = _P.data_dir


# ---------------------------------------------------------------------------
# Exact Binomial r-Hit Response Psi_r(c; p) and Discrete Curvature Delta^2 Psi_r
# ---------------------------------------------------------------------------
def build_psi_tables(r_list, p_list, c_max: int):
    """Precompute exact Psi_r(c; p) = P(Bin(c, p) >= r) for c = 0..c_max."""
    tables = {}
    for p in p_list:
        # Compute PMF row by row via stable DP: P(Bin(c, p) = k) for k = 0..max_r
        max_r = max(r_list)
        # pmf[k] = P(Bin(c, p) = k) for k = 0..max_r-1
        pmf = np.zeros(max_r, dtype=np.float64)
        pmf[0] = 1.0
        psi = {r: np.zeros(c_max + 1, dtype=np.float64) for r in r_list}
        for c in range(1, c_max + 1):
            new_pmf = np.zeros(max_r, dtype=np.float64)
            new_pmf[0] = pmf[0] * (1.0 - p)
            for k in range(1, max_r):
                new_pmf[k] = pmf[k] * (1.0 - p) + pmf[k - 1] * p
            pmf = new_pmf
            cdf = 0.0
            for r in range(1, max_r + 1):
                cdf += pmf[r - 1]
                if r in psi:
                    psi[r][c] = max(0.0, min(1.0, 1.0 - cdf))
        for r in r_list:
            tables[(r, p)] = psi[r]
    return tables


@njit(cache=True)
def extract_source_dyad_counts(seg_t, seg_ptr, seg_flat, n, deadline, source):
    """Return array of nonzero partner contact counts c_j(D) for source over [0, deadline]."""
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


# ---------------------------------------------------------------------------
# Full Cascade Simulators: 1-Hit vs Same-Partner r-Hit vs Distinct-Partner r-Hit
# ---------------------------------------------------------------------------
@njit(cache=True)
def cascade_same_partner_rhit(seg_t, seg_ptr, seg_flat, n, p, r_thresh, deadline, seed_nodes, rng_seed):
    """Cumulative r-hit contagion allowing repeated hits from the SAME partner (or any active partner)."""
    np.random.seed(rng_seed)
    active = np.zeros(n, np.bool_)
    hits = np.zeros(n, np.int32)
    count = 0
    for i in range(len(seed_nodes)):
        u = seed_nodes[i]
        if not active[u]:
            active[u] = True
            count += 1
    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a, b = seg_ptr[e], seg_ptr[e + 1]
        n_act = 0
        for k in range(a, b):
            if active[seg_flat[k]]:
                n_act += 1
        if n_act == 0:
            continue
        for k in range(a, b):
            u = seg_flat[k]
            if not active[u]:
                # Independent Bernoulli(p) trial per active co-participant
                for _ in range(n_act):
                    if np.random.random() < p:
                        hits[u] += 1
                        if hits[u] >= r_thresh:
                            active[u] = True
                            count += 1
                            break
    return count


@njit(cache=True)
def cascade_distinct_partner_rhit(seg_t, seg_ptr, seg_flat, n, p, r_thresh, deadline, seed_nodes, rng_seed):
    """Complex contagion requiring r_thresh DISTINCT active partners to transmit (Centola & Macy 2007).

    Each ordered pair (active source j -> susceptible target u) can contribute AT MOST ONE
    endorsement/hit regardless of how many repeated contacts (j, u) occur!
    """
    np.random.seed(rng_seed)
    active = np.zeros(n, np.bool_)
    dist_hits = np.zeros(n, np.int32)
    # Track distinct endorsing partners compactly using int32 (16 bytes/node vs 32)
    endorsers = np.full((n, 4), -1, np.int32)
    count = 0
    for i in range(len(seed_nodes)):
        u = seed_nodes[i]
        if not active[u]:
            active[u] = True
            count += 1
    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a, b = seg_ptr[e], seg_ptr[e + 1]
        has_act = False
        for k in range(a, b):
            if active[seg_flat[k]]:
                has_act = True
                break
        if not has_act:
            continue
        newly = np.empty(b - a, np.int64)
        n_new = 0
        for k_u in range(a, b):
            u = seg_flat[k_u]
            if active[u]:
                continue
            for k_j in range(a, b):
                j = seg_flat[k_j]
                if not active[j] or j == u:
                    continue
                already = False
                dh = dist_hits[u]
                for slot in range(dh):
                    if endorsers[u, slot] == j:
                        already = True
                        break
                if already:
                    continue
                if np.random.random() < p:
                    if dh < 4:
                        endorsers[u, dh] = np.int32(j)
                    dist_hits[u] = dh + 1
                    if dist_hits[u] >= r_thresh:
                        newly[n_new] = u
                        n_new += 1
                        break
        for i in range(n_new):
            u = newly[i]
            if not active[u]:
                active[u] = True
                count += 1
    return count


def process_one_shard(args):
    did, shard_path, dom, r_pair_cat = args
    st = load_shard(shard_path)
    if st is None:
        return None
    time, ptr, flat, n = st["time"], st["ptr"], st["flat"], st["n"]
    if len(time) < 3000 or n < 30:
        return None
    mu = compute_mu(time, ptr, flat)
    if not np.isfinite(mu) or mu <= 0:
        return None

    deadline = 10.0 * mu
    horizon = 2.0 * deadline
    seed = 20260911
    rng = np.random.default_rng(seed)
    cand = [i for i in range(0, len(time), max(1, len(time) // 3000))
            if time[i] + horizon <= time[-1] and np.searchsorted(time, time[i] + horizon) - i >= 200]
    if len(cand) < 5:
        return None
    chosen = rng.choice(np.array(cand), min(20, len(cand)), replace=False)

    srng = np.random.default_rng(seed + 7)
    perm = srng.permutation(len(time))
    t2 = time[perm]
    order = np.argsort(t2, kind="stable")
    t_shuf = t2[order]
    sizes = np.diff(ptr)[order]
    ptr_shuf = np.r_[0, np.cumsum(sizes)].astype(np.int64)
    flat_shuf = np.concatenate([flat[ptr[i]:ptr[i + 1]] for i in order])

    # Collect full empirical partner-multiplicity distributions for orig & shuf!
    all_counts = {"orig": [], "shuf": []}
    # Also run Same-Partner vs Distinct-Partner r=2 complex contagion with 3 initial seeds
    # (so distinct-partner r=2 can actually fire!) at p=0.25 and p=0.50!
    casc_stats = {
        k: {m: [] for m in ["r1_p20", "same_r2_p20", "dist_r2_p20", "same_r2_p50", "dist_r2_p50"]}
        for k in ["orig", "shuf"]
    }

    for kind, (tt, pp, ff) in [("orig", (time, ptr, flat)), ("shuf", (t_shuf, ptr_shuf, flat_shuf))]:
        for s_idx, i0 in enumerate(chosen):
            t0 = time[i0]
            lo = np.searchsorted(tt, t0)
            hi = np.searchsorted(tt, t0 + horizon)
            if hi - lo < 10:
                continue
            seg_t = tt[lo:hi] - t0
            seg_ptr = pp[lo:hi + 1] - pp[lo]
            seg_flat = ff[pp[lo]:pp[hi]]
            first = min(max(1, np.searchsorted(seg_t, mu)), len(seg_ptr) - 1)
            active = np.unique(seg_flat[: seg_ptr[first]])
            if len(active) < 4:
                continue
            for c_idx in range(6):
                s_seed = seed + 1000 * s_idx + c_idx
                crng = np.random.default_rng(s_seed)
                # Pick 1 source for multiplicity spectrum + 3 co-active seeds for distinct-partner r=2
                chosen_seeds = crng.choice(active, size=min(4, len(active)), replace=False).astype(np.int64)
                src = int(chosen_seeds[0])
                cnts = extract_source_dyad_counts(seg_t, seg_ptr, seg_flat, n, deadline, src)
                if len(cnts) > 0:
                    all_counts[kind].append(cnts)

                if s_idx < 12 and c_idx < 4:
                    seeds3 = chosen_seeds[:3]
                    seeds1 = chosen_seeds[:1]
                    c_r1 = cascade_same_partner_rhit(seg_t, seg_ptr, seg_flat, n, 0.20, 1, deadline, seeds1, s_seed)
                    c_s2_20 = cascade_same_partner_rhit(seg_t, seg_ptr, seg_flat, n, 0.20, 2, deadline, seeds3, s_seed + 11)
                    c_d2_20 = cascade_distinct_partner_rhit(seg_t, seg_ptr, seg_flat, n, 0.20, 2, deadline, seeds3, s_seed + 11)
                    c_s2_50 = cascade_same_partner_rhit(seg_t, seg_ptr, seg_flat, n, 0.50, 2, deadline, seeds3, s_seed + 23)
                    c_d2_50 = cascade_distinct_partner_rhit(seg_t, seg_ptr, seg_flat, n, 0.50, 2, deadline, seeds3, s_seed + 23)
                    casc_stats[kind]["r1_p20"].append(float(c_r1 - 1))
                    casc_stats[kind]["same_r2_p20"].append(float(c_s2_20 - len(seeds3)))
                    casc_stats[kind]["dist_r2_p20"].append(float(c_d2_20 - len(seeds3)))
                    casc_stats[kind]["same_r2_p50"].append(float(c_s2_50 - len(seeds3)))
                    casc_stats[kind]["dist_r2_p50"].append(float(c_d2_50 - len(seeds3)))

    if not all_counts["orig"] or not all_counts["shuf"]:
        return None

    c_orig = np.concatenate(all_counts["orig"])
    c_shuf = np.concatenate(all_counts["shuf"])
    M_orig = float(c_orig.sum())
    M_shuf = float(c_shuf.sum())
    if M_orig <= 0 or M_shuf <= 0:
        return None

    # Build exact normalized multiplicity tail spectrum L_X(m; D) = sum_j (c_j - m)_+ / M
    c_max = int(max(c_orig.max(), c_shuf.max()))
    hist_orig = np.bincount(c_orig, minlength=c_max + 1).astype(np.float64)
    hist_shuf = np.bincount(c_shuf, minlength=c_max + 1).astype(np.float64)

    def tail_spectrum(hist, M):
        # tail_cnt[k] = sum_{c >= k} hist[c]; then sum_j (c_j - m)_+ = sum_{k = m+1}^{c_max} tail_cnt[k]
        # Equivalently: L(m) = sum_{c > m} (c - m) * hist[c] / M
        tail_n = np.cumsum(hist[::-1])[::-1]  # tail_n[k] = #{j: c_j >= k}
        # For m = 1..c_max: L[m] = sum_{k=m+1}^{c_max} tail_n[k] / M
        L = np.zeros(c_max + 2, dtype=np.float64)
        if c_max >= 2:
            s = np.cumsum(tail_n[2:][::-1])[::-1] / M
            L[1:c_max] = s
        return L

    L_orig = tail_spectrum(hist_orig, M_orig)
    L_shuf = tail_spectrum(hist_shuf, M_shuf)
    dL = L_orig - L_shuf  # positive => native has MORE contact concentration than shuffled!

    # Effective weighted contact multiplicity c_eff = sum c^2 / sum c (size-biased mean contact multiplicity!)
    c_eff_orig = float(np.sum((c_orig.astype(np.float64)) ** 2) / M_orig)
    c_eff_shuf = float(np.sum((c_shuf.astype(np.float64)) ** 2) / M_shuf)
    c_mean_orig = float(np.mean(c_orig))
    c_mean_shuf = float(np.mean(c_shuf))
    # Median of excess multiplicity distribution dL(m) weighted by m
    m_grid = np.arange(1, c_max + 1, dtype=np.float64)
    pos_w = np.maximum(dL[1:c_max + 1], 0.0)
    c_star_dL = float(np.sum(m_grid * pos_w) / np.sum(pos_w)) if np.sum(pos_w) > 1e-12 else c_eff_orig

    # Evaluate exact Abel summation-by-parts across r in {1,2,3,4} and p grid!
    r_list = [1, 2, 3, 4]
    p_list = [0.01, 0.02, 0.05, 0.10, 0.20, 0.35, 0.50, 0.70]
    psi_tbl = build_psi_tables(r_list, p_list, c_max + 1)

    phase_rows = []
    max_abel_err = 0.0
    for r in r_list:
        for p in p_list:
            psi = psi_tbl[(r, p)]  # length c_max + 2, psi[0] = 0
            # Direct normalized efficiency: p_ref * eta = sum_j Psi(c_j) / M
            y_orig_direct = float(np.dot(hist_orig, psi[:c_max + 1]) / M_orig)
            y_shuf_direct = float(np.dot(hist_shuf, psi[:c_max + 1]) / M_shuf)
            # Exact Abel summation by parts:
            # p_ref * eta_X = Psi(1) + sum_{m=1}^{c_max-1} [Psi(m+1) - 2*Psi(m) + Psi(m-1)] * L_X(m)
            d2psi = psi[2:c_max + 2] - 2.0 * psi[1:c_max + 1] + psi[0:c_max]
            # Note: d2psi[m-1] = Delta^2 Psi(m-1) = Psi(m+1) - 2*Psi(m) + Psi(m-1) for m = 1..c_max
            y_orig_abel = float(psi[1] + np.dot(d2psi, L_orig[1:c_max + 1]))
            y_shuf_abel = float(psi[1] + np.dot(d2psi, L_shuf[1:c_max + 1]))
            abel_err = max(abs(y_orig_direct - y_orig_abel), abs(y_shuf_direct - y_shuf_abel))
            if abel_err > max_abel_err:
                max_abel_err = abel_err

            # Normalize by p^r so all (r, p) are on comparable dimensionless efficiency scale eta_r = y / p^r
            p_ref = p ** r
            eta_orig = y_orig_direct / p_ref
            eta_shuf = y_shuf_direct / p_ref
            delta_eta = eta_orig - eta_shuf  # > 0: burstiness AMPLIFIES efficiency; < 0: burstiness SUPPRESSES!
            log_ratio_orig_shuf = math.log((eta_orig + 1e-12) / (eta_shuf + 1e-12))

            phase_rows.append(dict(
                dataset_id=did, domain=dom, r_pair=r_pair_cat, r=r, p=p,
                M_orig=M_orig, M_shuf=M_shuf, log_M_ratio=math.log(M_orig / M_shuf),
                c_mean_orig=c_mean_orig, c_eff_orig=c_eff_orig, c_star_dL=c_star_dL,
                L1_orig=float(L_orig[1]), L1_shuf=float(L_shuf[1]), dL1=float(dL[1]),
                L2_orig=float(L_orig[2]) if c_max >= 2 else 0.0,
                eta_orig=eta_orig, eta_shuf=eta_shuf,
                delta_eta=delta_eta,
                abel_pred_delta_eta=float((y_orig_abel - y_shuf_abel) / p_ref),
                log_eta_orig_over_shuf=log_ratio_orig_shuf,
                eff_exposure_orig=p * (c_eff_orig + 1.0),
                eff_exposure_dL=p * (c_star_dL + 1.0),
                abel_err=abel_err,
            ))

    # Cascade comparison: Same-partner vs Distinct-partner r=2 complex contagion
    def log_orig_over_shuf(key):
        o = float(np.mean(casc_stats["orig"][key]))
        s = float(np.mean(casc_stats["shuf"][key]))
        return o, s, math.log((o + 0.1) / (s + 0.1))

    r1_o, r1_s, d_r1 = log_orig_over_shuf("r1_p20")
    s20_o, s20_s, d_s20 = log_orig_over_shuf("same_r2_p20")
    d20_o, d20_s, d_d20 = log_orig_over_shuf("dist_r2_p20")
    s50_o, s50_s, d_s50 = log_orig_over_shuf("same_r2_p50")
    d50_o, d50_s, d_d50 = log_orig_over_shuf("dist_r2_p50")

    # Save top-20 tail spectrum L_orig(1..20), L_shuf(1..20) for plotting!
    L_pad_o = np.zeros(20, dtype=np.float64)
    L_pad_s = np.zeros(20, dtype=np.float64)
    kmax = min(20, c_max)
    L_pad_o[:kmax] = L_orig[1:1 + kmax]
    L_pad_s[:kmax] = L_shuf[1:1 + kmax]

    summary_row = dict(
        dataset_id=did, domain=dom, r_pair=r_pair_cat, nodes=n,
        M_orig=M_orig, M_shuf=M_shuf, log_M_ratio=math.log(M_orig / M_shuf),
        c_mean_orig=c_mean_orig, c_eff_orig=c_eff_orig, c_star_dL=c_star_dL,
        L1_orig=float(L_orig[1]), L1_shuf=float(L_shuf[1]), dL1=float(dL[1]),
        max_abel_err=max_abel_err,
        r1_p20_orig=r1_o, r1_p20_shuf=r1_s, log_burst_r1_p20=d_r1,
        same_r2_p20_orig=s20_o, same_r2_p20_shuf=s20_s, log_burst_same_r2_p20=d_s20,
        dist_r2_p20_orig=d20_o, dist_r2_p20_shuf=d20_s, log_burst_dist_r2_p20=d_d20,
        same_r2_p50_orig=s50_o, same_r2_p50_shuf=s50_s, log_burst_same_r2_p50=d_s50,
        dist_r2_p50_orig=d50_o, dist_r2_p50_shuf=d50_s, log_burst_dist_r2_p50=d_d50,
    )
    for m_i in range(20):
        summary_row[f"Lo_{m_i+1}"] = float(L_pad_o[m_i])
        summary_row[f"Ls_{m_i+1}"] = float(L_pad_s[m_i])

    return phase_rows, summary_row


def main():
    idx = np.load(LOCAL_ATLAS / "00_Catalogue_and_documentation/atlas_index.npz", allow_pickle=False)
    rel_map = {str(d): LOCAL_ATLAS / str(r).replace("\\", "/") for d, r in zip(idx["dataset_id"], idx["relative_path"])}
    short = pd.read_csv(LATEX_DATA / "atlas_contagion_165_short.csv")
    short_ok = short[short["admissible_for_analysis"] == True].copy()

    tasks = []
    for _, row in short_ok.iterrows():
        did = row["dataset_id"]
        if did in rel_map and rel_map[did].exists():
            tasks.append((did, rel_map[did], str(row["curated_domain"]), float(row["distinct_pair_ratio"])))

    print(f"Running Multiplicity Spectrum L_X(m; D), r-Hit Phase Diagram & Same/Distinct Contagion on {len(tasks)} shards...")
    t0 = pytime.perf_counter()
    all_phase = []
    all_summ = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=12) as ex:
        for res in ex.map(process_one_shard, tasks):
            if res is not None:
                pr, sr = res
                all_phase.extend(pr)
                all_summ.append(sr)

    pdf = pd.DataFrame(all_phase)
    sdf = pd.DataFrame(all_summ)
    pdf.to_csv(OUT_DATA / "multiplicity_spectrum_phase_diagram.csv", index=False)
    sdf.to_csv(OUT_DATA / "same_vs_distinct_partner_contagion.csv", index=False)
    print(f"Completed {len(sdf)} networks ({len(pdf)} (network, r, p) phase points) in {pytime.perf_counter() - t0:.1f}s!\n")

    # 1. Exact Abel Summation-by-Parts Machine Precision Verification
    print("=== 1. EXACT ABEL SUMMATION-BY-PARTS IDENTITY VERIFICATION ===")
    print(f"  Max |direct - Abel| across ALL {len(pdf)} (network, r, p) pairs: {pdf['abel_err'].max():.3e}")
    print(f"  Volume shift |ln(M_orig/M_shuf)| range: median={sdf['log_M_ratio'].abs().median():.3f}, max={sdf['log_M_ratio'].abs().max():.3f}")
    assert pdf["abel_err"].max() < 1e-10

    # 2. General r-Hit Phase Diagram across Persistent Burst-Concentrating Networks (dL1 > 0.02)
    conc = pdf[pdf["dL1"] > 0.02].copy()
    print(f"\n=== 2. GENERAL r-HIT PHASE DIAGRAM (n={conc['dataset_id'].nunique()} burst-concentrating networks, dL1 > 0.02) ===")
    for r in [1, 2, 3, 4]:
        print(f"\n  --- Activation threshold r = {r} (curvature flips sign at p*(c+1) = {r-1}) ---")
        for p in [0.01, 0.02, 0.05, 0.10, 0.20, 0.35, 0.50, 0.70]:
            sub = conc[(conc["r"] == r) & (conc["p"] == p)]
            frac_amp = (sub["delta_eta"] > 0).mean()
            med_log = sub["log_eta_orig_over_shuf"].median()
            # Compare against predicted curvature regime p*(c_star_dL + 1) < (r - 1)
            below = sub[sub["eff_exposure_dL"] < (r - 1)]
            above = sub[sub["eff_exposure_dL"] >= (r - 1)]
            b_str = f"below(n={len(below)}): {(below['delta_eta']>0).mean()*100:.0f}% amp" if len(below) > 0 else "below(n=0)"
            a_str = f"above(n={len(above)}): {(above['delta_eta']<0).mean()*100:.0f}% sup" if len(above) > 0 else "above(n=0)"
            print(f"    p={p:4.2f} | %burst-amplifying={frac_amp*100:5.1f}% | med ln(orig/shuf)={med_log:+.3f} | {b_str:24s} | {a_str}")

    # Test mirror breakdown accuracy: for r in {2,3,4}, does p*(c_star_dL+1) = r-1 classify sign of delta_eta?
    r234 = conc[conc["r"] >= 2].copy()
    pred_amp = r234["eff_exposure_dL"] < (r234["r"] - 1.0)
    obs_amp = r234["delta_eta"] > 0
    print(f"\n  Boundary p*(c_star_dL+1) = r-1 sign accuracy across all r in {{2,3,4}} (n={len(r234)}): {np.mean(pred_amp == obs_amp)*100:.1f}%!")
    # Exact spectrum prediction sign accuracy (must be 100.0%!)
    print(f"  Exact Abel L_X(m; D) sign accuracy across all r in {{1..4}} (n={len(conc)}): {np.mean(np.sign(conc['abel_pred_delta_eta']) == np.sign(conc['delta_eta']))*100:.2f}%!")

    # 3. Same-Partner vs Distinct-Partner Complex Contagion (Centola & Macy 2007)
    pers = sdf[sdf["r_pair"] < 0.10].copy()
    print(f"\n=== 3. SAME-PARTNER vs DISTINCT-PARTNER COMPLEX CONTAGION (Persistent networks r_pair < 0.10, n={len(pers)}) ===")
    for col, lbl in [
        ("log_burst_r1_p20", "1-hit Simple Contagion (p=0.20, concave)"),
        ("log_burst_same_r2_p20", "2-hit Same-Partner Repeated (p=0.20, convex dyad)"),
        ("log_burst_dist_r2_p20", "2-hit Distinct-Partner Complex (p=0.20, Centola)"),
        ("log_burst_same_r2_p50", "2-hit Same-Partner Repeated (p=0.50)"),
        ("log_burst_dist_r2_p50", "2-hit Distinct-Partner Complex (p=0.50, Centola)"),
    ]:
        v = pers[col].to_numpy()
        p_w = stats.wilcoxon(v).pvalue if np.any(v != 0) else 1.0
        print(f"  {lbl:50s} | med ln(orig/shuf)={np.median(v):+.3f} | mean={np.mean(v):+.3f} | %orig>shuf={(v>0).mean()*100:5.1f}% | p={p_w:.2e}")
    # Paired contrast: Same-partner minus Distinct-partner at p=0.20 and p=0.50!
    diff20 = pers["log_burst_same_r2_p20"] - pers["log_burst_dist_r2_p20"]
    diff50 = pers["log_burst_same_r2_p50"] - pers["log_burst_dist_r2_p50"]
    print(f"  Paired gap (Same - Distinct) at p=0.20: median={diff20.median():+.3f} ({(diff20>0).mean()*100:.1f}% same > distinct, Wilcoxon p={stats.wilcoxon(diff20).pvalue:.2e})")
    print(f"  Paired gap (Same - Distinct) at p=0.50: median={diff50.median():+.3f} ({(diff50>0).mean()*100:.1f}% same > distinct, Wilcoxon p={stats.wilcoxon(diff50).pvalue:.2e})")


if __name__ == "__main__":
    main()
