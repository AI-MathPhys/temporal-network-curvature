#!/usr/bin/env python3
"""Compute complete temporal-network properties and features on Atlas `.npz` shards.

Computes on any single shard or directory of shards:
  - Basic stream metrics: nodes, events, incidences, duration, event_rate, mu, IET quantiles
  - 8 resolution-sensitive timing observables (F1..F8):
      F1_simultaneity, F2_iet_burstiness, F3_weibull_kappa, F4_iet_cv,
      F5_lag1_autocorr, F6_renewal_defect, F7_partner_switch, F8_window_union_log_k
  - 9 coarse-graining-invariant structural coordinates (I1..I9) used in the Atlas UMAP:
      I1_macro_modulation, I2_participation_entropy, I3_active_core_ratio,
      I4_hub_dominance, I5_tie_recurrence, I5_macro_split_stability,
      I6_neighborhood_breadth, I7_partner_heterogeneity,
      I8_native_log_arity, I9_native_order_entropy
  - Best-AIC marginal waiting-time distribution among {exponential, gamma, weibull, lognormal, pareto}

Usage:
    python compute_atlas_features.py --input ./atlas_data/shards --output features.csv
    python compute_atlas_features.py --input shard.npz --output single_features.csv
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import math
import sys
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import stats

sys.path.insert(0, str(Path(__file__).resolve().parent))
from atlas_io import compute_mu, discover_shards, load_atlas_shard


def fit_waiting_time_aic(gaps: np.ndarray, max_samples: int = 20_000) -> tuple[str, dict[str, float]]:
    """Compare five positive waiting-time laws by AIC on positive node inter-event times."""
    pos = gaps[np.isfinite(gaps) & (gaps > 0)]
    if len(pos) < 50:
        return "insufficient_data", {}
    if len(pos) > max_samples:
        rng = np.random.default_rng(20261210)
        pos = rng.choice(pos, size=max_samples, replace=False)
    # Normalize scale to mean 1 for numerical stability across time units
    x = pos / float(np.mean(pos))
    logx = np.log(x)
    n = float(len(x))
    aics: dict[str, float] = {}

    # 1. Exponential (k = 1): mean = 1 -> ll = -n
    aics["exponential"] = float(2.0 * 1.0 - 2.0 * (-n))

    # 2. Lognormal (k = 2): closed-form MLE
    mu_l = float(np.mean(logx))
    sd_l = float(np.std(logx))
    if sd_l > 1e-9:
        ll_ln = float(-n * math.log(sd_l * math.sqrt(2.0 * math.pi)) - np.sum(logx) - 0.5 * n)
        aics["lognormal"] = float(2.0 * 2.0 - 2.0 * ll_ln)

    # 3. Weibull (k = 2)
    try:
        c_w, _, sc_w = stats.weibull_min.fit(x, floc=0.0)
        ll_w = float(np.sum(stats.weibull_min.logpdf(x, c_w, loc=0.0, scale=sc_w)))
        if np.isfinite(ll_w):
            aics["weibull"] = float(2.0 * 2.0 - 2.0 * ll_w)
    except Exception:
        pass

    # 4. Gamma (k = 2)
    try:
        a_g, _, sc_g = stats.gamma.fit(x, floc=0.0)
        ll_g = float(np.sum(stats.gamma.logpdf(x, a_g, loc=0.0, scale=sc_g)))
        if np.isfinite(ll_g):
            aics["gamma"] = float(2.0 * 2.0 - 2.0 * ll_g)
    except Exception:
        pass

    # 5. Pareto / Lomax (shifted Pareto type II, k = 2)
    try:
        c_p, _, sc_p = stats.lomax.fit(x, floc=0.0)
        ll_p = float(np.sum(stats.lomax.logpdf(x, c_p, loc=0.0, scale=sc_p)))
        if np.isfinite(ll_p):
            aics["pareto"] = float(2.0 * 2.0 - 2.0 * ll_p)
    except Exception:
        pass

    if not aics:
        return "unresolved", {}
    best = min(aics.items(), key=lambda kv: kv[1])[0]
    return best, aics


def compute_network_features(
    time: np.ndarray,
    ptr: np.ndarray,
    flat: np.ndarray,
    n: int,
    *,
    union_k: float | None = None,
    fit_iet: bool = True,
) -> dict[str, Any]:
    """Compute all 8 timing observables (F1..F8), 9 structural invariants (I1..I9), and IET fits."""
    E = len(time)
    if E < 20 or n < 2:
        return {}
    span = float(time[-1] - time[0])
    if span <= 0.0:
        return {}

    n_uniq_t = len(np.unique(time))
    f_sim = 1.0 - (n_uniq_t / float(E))
    orders = np.diff(ptr).astype(np.float64)

    if union_k is None:
        _, inv_t = np.unique(time, return_inverse=True)
        bin_sets: list[set[int]] = [set() for _ in range(n_uniq_t)]
        for e in range(E):
            bin_sets[inv_t[e]].update(int(x) for x in flat[ptr[e] : ptr[e + 1]])
        sizes_u = [len(s) for s in bin_sets if len(s) >= 2]
        union_k = float(np.mean(sizes_u)) if sizes_u else 2.0

    nts: dict[int, list[float]] = collections.defaultdict(list)
    part_counts: dict[int, dict[int, int]] = collections.defaultdict(lambda: collections.defaultdict(int))
    node_inc = np.zeros(n, dtype=np.int64)
    groups_seen: set[tuple[int, ...]] = set()
    dyads_seen: set[tuple[int, int]] = set()
    total_dyad_occ = 0

    for e in range(E):
        t_val = float(time[e])
        g = tuple(sorted(set(int(x) for x in flat[ptr[e] : ptr[e + 1]])))
        groups_seen.add(g)
        for u in g:
            nts[u].append(t_val)
            node_inc[u] += 1
        if 2 <= len(g) <= 25:
            for i_u in range(len(g)):
                u = g[i_u]
                d_u = part_counts[u]
                for i_v in range(i_u + 1, len(g)):
                    v = g[i_v]
                    d_u[v] += 1
                    part_counts[v][u] += 1
                    dyads_seen.add((u, v))
                    total_dyad_occ += 1

    # Node-level inter-event times on top 200 active nodes
    top_nodes = sorted(nts.keys(), key=lambda u: -len(nts[u]))[:200]
    all_iets: list[np.ndarray] = []
    kappas: list[float] = []
    lag1s: list[float] = []
    rcds: list[float] = []
    for u in top_nodes:
        ts = np.unique(np.asarray(nts[u], dtype=np.float64))
        if len(ts) >= 6:
            gaps = np.diff(ts)
            gaps = gaps[gaps > 0]
            if len(gaps) >= 5:
                all_iets.append(gaps)
            if len(gaps) >= 12:
                s_ln = float(np.std(np.log(gaps)))
                if s_ln > 1e-6:
                    kappas.append(float(np.clip(math.pi / (math.sqrt(6.0) * s_ln), 0.12, 5.0)))
                r1 = stats.spearmanr(gaps[:-1], gaps[1:]).statistic
                if np.isfinite(r1):
                    lag1s.append(float(r1))
                pv, nx = gaps[:-1], gaps[1:]
                med = np.median(pv)
                g_lo, g_hi = nx[pv <= med], nx[pv > med]
                if len(g_lo) >= 4 and len(g_hi) >= 4:
                    rcds.append(float(stats.ks_2samp(g_lo, g_hi).statistic))

    if all_iets:
        cat_iets = np.concatenate(all_iets)
        mu_iet = float(np.mean(cat_iets))
        med_iet = float(np.median(cat_iets))
        sd_iet = float(np.std(cat_iets))
        iet_B = (sd_iet - mu_iet) / (sd_iet + mu_iet) if (sd_iet + mu_iet) > 0 else float("nan")
        iet_cv = sd_iet / mu_iet if mu_iet > 0 else float("nan")
        q10, q25, q75, q90 = [float(v) for v in np.quantile(cat_iets, [0.10, 0.25, 0.75, 0.90])]
        best_iet, aics = fit_waiting_time_aic(cat_iets) if fit_iet else ("skipped", {})
    else:
        mu_iet = med_iet = iet_B = iet_cv = q10 = q25 = q75 = q90 = float("nan")
        best_iet, aics = "insufficient_data", {}

    # Focal partner-switch rate on top 80 active nodes
    focal_last: dict[int, int] = {}
    sw_num, sw_den = 0, 0
    active_top = set(top_nodes[:80])
    for e in range(min(E, 50_000)):
        g = [int(x) for x in flat[ptr[e] : ptr[e + 1]]]
        if len(g) == 2:
            a, b = g[0], g[1]
            for u, v in ((a, b), (b, a)):
                if u in active_top:
                    if u in focal_last:
                        sw_den += 1
                        if focal_last[u] != v:
                            sw_num += 1
                    focal_last[u] = v
    p_switch = (sw_num / sw_den) if sw_den >= 20 else float("nan")

    # 9 Coarse-graining-invariant structural coordinates (I1..I9)
    edges_10 = np.linspace(float(time[0]), float(time[-1]) + 1e-9, 11)
    hist_10, _ = np.histogram(time, bins=edges_10)
    m10 = float(np.mean(hist_10))
    cv_macro = float(np.std(hist_10) / m10) if m10 > 0 else 0.0
    I1_macro_mod = math.log1p(cv_macro)

    pos_inc = node_inc[node_inc > 0].astype(np.float64)
    n_act = max(len(pos_inc), 2)
    p_i = pos_inc / pos_inc.sum()
    I2_part_ent = float(-np.sum(p_i * np.log(p_i))) / math.log(n_act)
    I3_core_ratio = (-math.log(max(float(np.sum(p_i * p_i)), 1e-15))) / math.log(n_act)
    I4_hub_dom = math.log1p(n_act * float(np.max(p_i)))

    # Tie recurrence fraction & split-half activity stability
    group_rec = 1.0 - (len(groups_seen) / float(E))
    dyad_rec = 1.0 - (len(dyads_seen) / float(max(total_dyad_occ, 1)))
    I5_tie_rec = float(np.clip(group_rec if np.mean(orders) > 2.01 else dyad_rec, 0.0, 1.0))

    t_mid = 0.5 * (float(time[0]) + float(time[-1]))
    mid_idx = int(np.searchsorted(time, t_mid))
    inc1 = np.bincount(flat[: ptr[mid_idx]], minlength=n).astype(np.float64)
    inc2 = np.bincount(flat[ptr[mid_idx] :], minlength=n).astype(np.float64)
    if inc1.sum() > 0 and inc2.sum() > 0:
        I5_split_stab = float(np.dot(inc1 / np.linalg.norm(inc1), inc2 / np.linalg.norm(inc2)))
    else:
        I5_split_stab = float("nan")

    d_effs = []
    for d_u in part_counts.values():
        if d_u:
            cnts = np.fromiter(d_u.values(), dtype=np.float64)
            s_c = cnts.sum()
            if s_c > 0:
                pu = cnts / s_c
                d_effs.append(1.0 / float(np.sum(pu * pu)))
    if d_effs:
        d_arr = np.asarray(d_effs, dtype=np.float64)
        mean_d = float(np.mean(d_arr))
        cv_d = float(np.std(d_arr) / mean_d) if mean_d > 0 else 0.0
        I6_breadth = math.log1p(float(np.median(d_arr)) / max(n_act - 1, 1))
        I7_het = math.log1p(cv_d)
    else:
        I6_breadth = I7_het = float("nan")

    mean_k = float(np.mean(orders))
    I8_log_arity = math.log(max(mean_k, 1.0))
    _, k_cnts = np.unique(orders.astype(np.int64), return_counts=True)
    pk = k_cnts / k_cnts.sum()
    I9_order_ent = float(-np.sum(pk * np.log(pk))) if len(pk) > 1 else 0.0

    mu_full = compute_mu(time, ptr, flat)

    return {
        "nodes": int(n),
        "events": int(E),
        "incidences": int(len(flat)),
        "duration": span,
        "event_rate": float(E / span),
        "mu": mu_full,
        "mean_iet": mu_iet,
        "median_iet": med_iet,
        "iet_q10": q10,
        "iet_q25": q25,
        "iet_q75": q75,
        "iet_q90": q90,
        "best_iet_fit": best_iet,
        "F1_simultaneity": f_sim,
        "F2_iet_burstiness": iet_B,
        "F3_weibull_kappa": float(np.median(kappas)) if kappas else float("nan"),
        "F4_iet_cv": math.log1p(iet_cv) if np.isfinite(iet_cv) else float("nan"),
        "F5_lag1_autocorr": float(np.median(lag1s)) if lag1s else float("nan"),
        "F6_renewal_defect": float(np.median(rcds)) if rcds else float("nan"),
        "F7_partner_switch": p_switch,
        "F8_window_union_log_k": math.log(max(union_k, 1.0)),
        "I1_macro_modulation": I1_macro_mod,
        "I2_participation_entropy": I2_part_ent,
        "I3_active_core_ratio": I3_core_ratio,
        "I4_hub_dominance": I4_hub_dom,
        "I5_tie_recurrence": I5_tie_rec,
        "I5_macro_split_stability": I5_split_stab,
        "I6_neighborhood_breadth": I6_breadth,
        "I7_partner_heterogeneity": I7_het,
        "I8_native_log_arity": I8_log_arity,
        "I9_native_order_entropy": I9_order_ent,
        **{f"iet_aic_{k}": v for k, v in aics.items()},
    }


def _process_one(args: tuple[Path, int, bool]) -> dict[str, Any] | None:
    path, max_events, fit_iet = args
    st = load_atlas_shard(path, max_events=max_events)
    if st is None:
        return None
    feats = compute_network_features(st["time"], st["ptr"], st["flat"], st["n"], fit_iet=fit_iet)
    if not feats:
        return None
    return {
        "dataset_id": st["dataset_id"],
        "domain": st["meta"].get("domain", ""),
        "repository": st["meta"].get("repository", ""),
        "license_spdx": st["meta"].get("license_spdx", ""),
        "encoding": st["encoding"],
        **feats,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Compute Temporal Network Atlas features on .npz shards")
    parser.add_argument("--input", type=Path, required=True, help="Single .npz shard or directory of shards")
    parser.add_argument("--output", type=Path, required=True, help="Output CSV path")
    parser.add_argument("--max-events", type=int, default=150_000, help="Contiguous prefix cap per shard")
    parser.add_argument("--workers", type=int, default=4, help="Parallel worker processes")
    parser.add_argument("--no-iet-fit", action="store_true", help="Skip 5-family AIC waiting-time fits")
    args = parser.parse_args()

    shards = discover_shards(args.input)
    if not shards:
        raise FileNotFoundError(f"No .npz shards found under {args.input}")
    tasks = [(s, args.max_events, not args.no_iet_fit) for s in shards]
    rows: list[dict[str, Any]] = []
    if args.workers <= 1 or len(tasks) == 1:
        for t in tasks:
            r = _process_one(t)
            if r:
                rows.append(r)
    else:
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
            for r in ex.map(_process_one, tasks):
                if r:
                    rows.append(r)

    df = pd.DataFrame(rows)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    df.to_csv(args.output, index=False)
    print(f"Computed {len(df)} feature rows ({df.shape[1]} columns) -> {args.output}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
