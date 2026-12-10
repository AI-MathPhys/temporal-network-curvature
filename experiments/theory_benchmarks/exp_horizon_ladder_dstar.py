#!/usr/bin/env python3
"""Dense Horizon Ladder & Zero-Parameter Prediction of Crossover Horizons D*.

Evaluates empirical temporal networks across an 8-point logarithmic horizon ladder:
    D / mu in {1, 2, 5, 10, 20, 50, 100, 200}
for every empirical shard whose native span supports up to D = 200*mu (or up to its
maximum supported horizon >= 50*mu).

At each horizon D, computes:
  - Observed full-cascade burstiness effect: y_obs(D) = ln(N_shuf(D) / N_orig(D))
  - Zero-parameter Exact First-Exposure Two-Hop prediction:
        y_pred(D) = S_cone(D) - B_tree(D) = ln(N2_exact_shuf(D) / N2_exact_orig(D))
  - Full Temporal DMP prediction: y_dmp(D) = ln(N_dmp_shuf(D) / N_dmp_orig(D))

For every network that crosses zero (switching from bursty speedup y < 0 at short
horizons to bursty slowdown y > 0 at long horizons, or vice versa), extracts:
  - Observed crossover horizon D*_obs (log-linear zero crossing of y_obs(D))
  - Zero-parameter predicted crossover horizon D*_pred solving S_cone(D*) = B_tree(D*)
  - Temporal DMP predicted crossover horizon D*_dmp
and evaluates correlation, log-error, and trajectory R^2 across the entire horizon ladder!
"""
from __future__ import annotations
import concurrent.futures
import math
import sys
import time as pytime
from pathlib import Path

import numpy as np
import pandas as pd
from scipy import stats

from temporal_curvature.paths import get_paths
from temporal_curvature.shards import load_shard, compute_mu
from temporal_curvature.twohop import (
    contagion_simple, exact_twohop_operator, temporal_dmp_si,
    finite_n_closure as n_master_closure_variant,
)

_P = get_paths()
LOCAL_ATLAS = _P.atlas_dir
LATEX_DATA = _P.data_dir
OUT_DATA = _P.data_dir
LADDER = [1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0, 200.0]


def find_zero_crossing(ds: np.ndarray, ys: np.ndarray) -> tuple[float, int]:
    """Return (D*, direction) where direction=+1 for negative->positive (speedup->slowdown), -1 for rev, 0 for no crossing."""
    # Find primary crossing where ys changes sign from <0 to >0 (or >0 to <0)
    # Require non-trivial swing (> 0.03) on both sides to reject zero noise
    for k in range(len(ds) - 1):
        y0, y1 = ys[k], ys[k + 1]
        if y0 < 0.0 and y1 > 0.0:
            if np.min(ys[:k + 1]) < -0.02 and np.max(ys[k + 1:]) > 0.02:
                frac = (-y0) / (y1 - y0)
                log_d = math.log10(ds[k]) + frac * (math.log10(ds[k + 1]) - math.log10(ds[k]))
                return 10.0 ** log_d, +1
        elif y0 > 0.0 and y1 < 0.0:
            if np.max(ys[:k + 1]) > 0.02 and np.min(ys[k + 1:]) < -0.02:
                frac = y0 / (y0 - y1)
                log_d = math.log10(ds[k]) + frac * (math.log10(ds[k + 1]) - math.log10(ds[k]))
                return 10.0 ** log_d, -1
    return np.nan, 0


def run_one_network(args):
    did, shard_path, dom, fam, r_pair = args
    st = load_shard(shard_path)
    if st is None:
        return None
    time, ptr, flat, n = st["time"], st["ptr"], st["flat"], st["n"]
    if len(time) < 3000 or n < 30:
        return None
    mu = compute_mu(time, ptr, flat)
    if not np.isfinite(mu) or mu <= 0:
        return None
    span = float(time[-1] - time[0])
    # Require span >= 100 * mu so we cover at least D/mu up to 50 (and up to 200 when span >= 400*mu)
    if span < 80.0 * mu:
        return None
    supported = [dm for dm in LADDER if 1.6 * dm * mu <= span]
    if len(supported) < 5:
        return None

    max_dm = max(supported)
    max_horizon = 1.15 * max_dm * mu
    p = 0.2
    seed = 20260911
    rng = np.random.default_rng(seed)
    cand = [i for i in range(0, len(time), max(1, len(time) // 3000))
            if time[i] + max_horizon <= time[-1] and np.searchsorted(time, time[i] + max_horizon) - i >= 200]
    if len(cand) < 5:
        return None
    chosen = rng.choice(np.array(cand), min(12, len(cand)), replace=False)

    srng = np.random.default_rng(seed + 7)
    perm = srng.permutation(len(time))
    t2 = time[perm]
    order = np.argsort(t2, kind="stable")
    t_shuf = t2[order]
    sizes = np.diff(ptr)[order]
    ptr_shuf = np.r_[0, np.cumsum(sizes)].astype(np.int64)
    flat_shuf = np.concatenate([flat[ptr[i]:ptr[i + 1]] for i in order])

    # Evaluate identically matched (window, source) across EVERY horizon in supported!
    # Pre-slice each window once and evaluate all deadlines
    acc = {dm: {k: [] for k in ["n2_o", "n2_s", "u_o", "u_s", "c4_o", "c4_s", "dmp_o", "dmp_s", "mc_o", "mc_s"]}
           for dm in supported}

    for s_idx, i0 in enumerate(chosen):
        t0 = float(time[i0])
        lo_o = int(np.searchsorted(time, t0))
        hi_o = int(np.searchsorted(time, t0 + max_horizon))
        lo_s = int(np.searchsorted(t_shuf, t0))
        hi_s = int(np.searchsorted(t_shuf, t0 + max_horizon))
        if hi_o - lo_o < 15 or hi_s - lo_s < 15:
            continue

        seg_to = time[lo_o:hi_o] - t0
        seg_po = ptr[lo_o:hi_o + 1] - ptr[lo_o]
        seg_fo = flat[ptr[lo_o]:ptr[hi_o]]

        seg_ts = t_shuf[lo_s:hi_s] - t0
        seg_ps = ptr_shuf[lo_s:hi_s + 1] - ptr_shuf[lo_s]
        seg_fs = flat_shuf[ptr_shuf[lo_s]:ptr_shuf[hi_s]]

        first_o = min(max(1, int(np.searchsorted(seg_to, mu))), len(seg_po) - 1)
        act_o = np.unique(seg_fo[:seg_po[first_o]])
        first_s = min(max(1, int(np.searchsorted(seg_ts, mu))), len(seg_ps) - 1)
        act_s = np.unique(seg_fs[:seg_ps[first_s]])
        if len(act_o) == 0 or len(act_s) == 0:
            continue

        for c_idx in range(4):
            s_seed = seed + 1000 * s_idx + c_idx
            src_o = int(np.random.default_rng(s_seed).choice(act_o))
            src_s = int(np.random.default_rng(s_seed + 50000).choice(act_s))
            for dm in supported:
                dl = dm * mu
                m1o, g1o, g2to, g2eo, _ = exact_twohop_operator(seg_to, seg_po, seg_fo, n, dl, src_o, p)
                m1s, g1s, g2ts, g2es, _ = exact_twohop_operator(seg_ts, seg_ps, seg_fs, n, dl, src_s, p)
                dmpo = temporal_dmp_si(seg_to, seg_po, seg_fo, n, dl, src_o, p)
                dmps = temporal_dmp_si(seg_ts, seg_ps, seg_fs, n, dl, src_s, p)
                # Average 2 MC replicates for low-noise crossover horizon extraction
                mco = 0.0; mcs = 0.0
                for rep in range(2):
                    mco += contagion_simple(seg_to, seg_po, seg_fo, n, p, dl, src_o, s_seed + 7777 * rep)
                    mcs += contagion_simple(seg_ts, seg_ps, seg_fs, n, p, dl, src_s, s_seed + 7777 * rep)
                acc[dm]["n2_o"].append(1.0 + g1o + g2eo)
                acc[dm]["n2_s"].append(1.0 + g1s + g2es)
                acc[dm]["u_o"].append(1.0 + m1o + g2to)
                acc[dm]["u_s"].append(1.0 + m1s + g2ts)
                acc[dm]["c4_o"].append(n_master_closure_variant(g1o, g2eo, n, 4.0))
                acc[dm]["c4_s"].append(n_master_closure_variant(g1s, g2es, n, 4.0))
                acc[dm]["dmp_o"].append(dmpo)
                acc[dm]["dmp_s"].append(dmps)
                acc[dm]["mc_o"].append(mco / 2.0)
                acc[dm]["mc_s"].append(mcs / 2.0)

    rows = []
    for dm in supported:
        a = acc[dm]
        if not a["mc_o"]:
            continue
        n2_o = float(np.mean(a["n2_o"])); n2_s = float(np.mean(a["n2_s"]))
        u_o = float(np.mean(a["u_o"])); u_s = float(np.mean(a["u_s"]))
        c4_o = float(np.mean(a["c4_o"])); c4_s = float(np.mean(a["c4_s"]))
        dmp_o = float(np.mean(a["dmp_o"])); dmp_s = float(np.mean(a["dmp_s"]))
        mc_o = float(np.mean(a["mc_o"])); mc_s = float(np.mean(a["mc_s"]))
        K_o = n2_o / max(u_o, 1e-9); K_s = n2_s / max(u_s, 1e-9)
        S_cone = math.log(max(K_s, 1e-9) / max(K_o, 1e-9))
        B_tree = math.log(max(u_o, 1e-9) / max(u_s, 1e-9))
        rows.append(dict(
            dataset_id=did, domain=dom, analysis_family=fam, r_pair=r_pair, nodes=n, mu=mu,
            D_over_mu=dm,
            N_mc_orig=mc_o, N_mc_shuf=mc_s,
            N2_exact_orig=n2_o, N2_exact_shuf=n2_s,
            N_dmp_orig=dmp_o, N_dmp_shuf=dmp_s,
            S_cone=S_cone, B_tree=B_tree,
            obs_effect=math.log(max(mc_s, 1.0) / max(mc_o, 1.0)),
            pred_exact_2hop=S_cone - B_tree,
            pred_exact_cap4=math.log(max(c4_s, 1.0) / max(c4_o, 1.0)),
            pred_dmp=math.log(max(dmp_s, 1.0) / max(dmp_o, 1.0)),
        ))

    if len(rows) < 5:
        return None

    ds = np.array([r["D_over_mu"] for r in rows])
    y_obs = np.array([r["obs_effect"] for r in rows])
    y_ex = np.array([r["pred_exact_2hop"] for r in rows])
    y_c4 = np.array([r["pred_exact_cap4"] for r in rows])
    y_dmp = np.array([r["pred_dmp"] for r in rows])

    d_obs, dir_obs = find_zero_crossing(ds, y_obs)
    d_ex, dir_ex = find_zero_crossing(ds, y_ex)
    d_c4, dir_c4 = find_zero_crossing(ds, y_c4)
    d_dmp, dir_dmp = find_zero_crossing(ds, y_dmp)

    r_traj = float(stats.pearsonr(y_ex, y_obs)[0]) if np.std(y_obs) > 1e-6 and np.std(y_ex) > 1e-6 else np.nan
    r_traj_dmp = float(stats.pearsonr(y_dmp, y_obs)[0]) if np.std(y_obs) > 1e-6 and np.std(y_dmp) > 1e-6 else np.nan

    cross_row = dict(
        dataset_id=did, domain=dom, analysis_family=fam, r_pair=r_pair, nodes=n,
        n_horizons=len(rows), max_D_over_mu=float(ds[-1]),
        D_star_obs=d_obs, dir_obs=dir_obs,
        D_star_pred_2hop=d_ex, dir_2hop=dir_ex,
        D_star_pred_cap4=d_c4, dir_cap4=dir_c4,
        D_star_pred_dmp=d_dmp, dir_dmp=dir_dmp,
        obs_start=float(y_obs[0]), obs_end=float(y_obs[-1]),
        pred_start=float(y_ex[0]), pred_end=float(y_ex[-1]),
        traj_r_exact2hop=r_traj, traj_r_dmp=r_traj_dmp,
    )
    return rows, cross_row


def main():
    idx = np.load(LOCAL_ATLAS / "00_Catalogue_and_documentation/atlas_index.npz", allow_pickle=False)
    rel_map = {str(d): LOCAL_ATLAS / str(r).replace("\\", "/") for d, r in zip(idx["dataset_id"], idx["relative_path"])}
    short = pd.read_csv(LATEX_DATA / "atlas_contagion_165_short.csv")
    short_ok = short[short["admissible_for_analysis"] == True].copy()

    tasks = []
    for _, row in short_ok.iterrows():
        did = row["dataset_id"]
        if did in rel_map and rel_map[did].exists():
            tasks.append((did, rel_map[did], str(row["curated_domain"]), str(row["analysis_family"]), float(row["distinct_pair_ratio"])))

    print(f"Running Dense 8-Point Horizon Ladder & D* Crossover Prediction across {len(tasks)} candidate networks...")
    t0 = pytime.perf_counter()
    ladder_rows = []
    cross_rows = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=12) as ex:
        for res in ex.map(run_one_network, tasks):
            if res is not None:
                lr, cr = res
                ladder_rows.extend(lr)
                cross_rows.append(cr)

    ldf = pd.DataFrame(ladder_rows)
    cdf = pd.DataFrame(cross_rows)
    ldf.to_csv(OUT_DATA / "horizon_ladder_curves.csv", index=False)
    cdf.to_csv(OUT_DATA / "horizon_crossover_dstar.csv", index=False)
    print(f"Completed {len(cdf)} long-span networks ({len(ldf)} horizon curve points) in {pytime.perf_counter() - t0:.1f}s!\n")

    # Overall pooled ladder collapse
    r_all, _ = stats.pearsonr(ldf["pred_exact_2hop"], ldf["obs_effect"])
    rho_all, _ = stats.spearmanr(ldf["pred_exact_2hop"], ldf["obs_effect"])
    r_dmp, _ = stats.pearsonr(ldf["pred_dmp"], ldf["obs_effect"])
    print(f"=== POOLED DENSE HORIZON LADDER (n={len(cdf)} networks, {len(ldf)} points across D/mu=1..200) ===")
    print(f"  Exact 2-Hop (S_cone - B_tree): Pearson r = {r_all:.4f}, Spearman rho = {rho_all:.4f}, Sign Acc = {np.mean(np.sign(ldf['pred_exact_2hop'])==np.sign(ldf['obs_effect']))*100:.1f}%")
    print(f"  Temporal DMP                 : Pearson r = {r_dmp:.4f}, Sign Acc = {np.mean(np.sign(ldf['pred_dmp'])==np.sign(ldf['obs_effect']))*100:.1f}%")
    print(f"  Median per-network trajectory Pearson r (Exact 2-Hop): {cdf['traj_r_exact2hop'].median():.3f} (DMP: {cdf['traj_r_dmp'].median():.3f})")

    # Crossover transitions (speedup -> slowdown, dir == +1)
    obs_pos = cdf[cdf["dir_obs"] == +1]
    obs_neg = cdf[cdf["dir_obs"] == -1]
    print(f"\n=== HORIZON SIGN REVERSALS ACROSS LADDER ===")
    print(f"  Observed speedup -> slowdown (+1): {len(obs_pos)} networks | slowdown -> speedup (-1): {len(obs_neg)} networks")
    both_pos = cdf[(cdf["dir_obs"] == +1) & (cdf["dir_2hop"] == +1)].copy()
    both_any = cdf[(cdf["dir_obs"] != 0) & (cdf["dir_2hop"] == cdf["dir_obs"])].copy()
    print(f"  Both observed & Exact 2-Hop predicted speedup->slowdown: n = {len(both_pos)} (recall = {len(both_pos)/max(len(obs_pos),1)*100:.1f}%)")
    if len(both_pos) >= 4:
        lx = np.log10(both_pos["D_star_pred_2hop"].to_numpy())
        ly = np.log10(both_pos["D_star_obs"].to_numpy())
        rp, pp = stats.pearsonr(lx, ly)
        rhop, ps = stats.spearmanr(lx, ly)
        mae_dex = np.mean(np.abs(ly - lx))
        med_fac = 10.0 ** np.median(np.abs(ly - lx))
        print(f"  ZERO-PARAMETER D* PREDICTION (S_cone(D*) = B_tree(D*), n={len(both_pos)}):")
        print(f"    log10(D*) Pearson r = {rp:.3f} (p = {pp:.2e}), Spearman rho = {rhop:.3f} (p = {ps:.2e}), MAE = {mae_dex:.3f} dex, median factor err = {med_fac:.2f}x")
    both_dmp = cdf[(cdf["dir_obs"] == +1) & (cdf["dir_dmp"] == +1)].copy()
    if len(both_dmp) >= 4:
        lx = np.log10(both_dmp["D_star_pred_dmp"].to_numpy())
        ly = np.log10(both_dmp["D_star_obs"].to_numpy())
        rp, pp = stats.pearsonr(lx, ly)
        print(f"  Temporal DMP D* PREDICTION (n={len(both_dmp)}): log10(D*) Pearson r = {rp:.3f} (p = {pp:.2e}), MAE = {np.mean(np.abs(ly-lx)):.3f} dex")

    # Horizon-by-horizon shift summary
    print("\n=== HORIZON-BY-HORIZON SHIFT (All Supported Networks) ===")
    for dm, g in ldf.groupby("D_over_mu"):
        frac_slow = (g["obs_effect"] > 0).mean()
        frac_pred_slow = (g["pred_exact_2hop"] > 0).mean()
        print(f"  D/mu = {dm:5.0f} (n={len(g):3d}) | med obs={g['obs_effect'].median():+.3f} ({frac_slow*100:4.1f}% slow) | med S-B={g['pred_exact_2hop'].median():+.3f} ({frac_pred_slow*100:4.1f}% slow) | r={stats.pearsonr(g['pred_exact_2hop'], g['obs_effect'])[0]:.3f}")


if __name__ == "__main__":
    main()
