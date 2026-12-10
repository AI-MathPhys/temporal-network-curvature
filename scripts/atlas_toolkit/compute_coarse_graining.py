#!/usr/bin/env python3
"""Temporal coarse-graining (binning) and Bernoulli thinning stability benchmark.

Applies the paper's observation-filter suite to any Temporal Network Atlas `.npz`
shard or directory of shards:
  - Timestamp binning at Delta/mu in {0, 0.1, 0.5, 2.0, 10.0}
  - Independent Bernoulli event retention at p in {1.0, 0.5, 0.2}
and outputs:
  1. Per-shard, per-condition observables (F1..F8 timing vs I1..I8 structural)
  2. Cross-network Spearman rank stability & standardized drift summary (when >= 3 shards)

Usage:
    python compute_coarse_graining.py --input ./atlas_data/shards --output-dir ./coarse_out
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import sys
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import stats

sys.path.insert(0, str(Path(__file__).resolve().parent))
from atlas_io import compute_mu, discover_shards, load_atlas_shard
from compute_atlas_features import compute_network_features

FRAGILE_COLS = [
    "F1_simultaneity",
    "F2_iet_burstiness",
    "F3_weibull_kappa",
    "F4_iet_cv",
    "F5_lag1_autocorr",
    "F6_renewal_defect",
    "F7_partner_switch",
    "F8_window_union_log_k",
]
INVARIANT_COLS = [
    "I1_macro_modulation",
    "I2_participation_entropy",
    "I3_active_core_ratio",
    "I4_hub_dominance",
    "I5_macro_split_stability",
    "I6_neighborhood_breadth",
    "I7_partner_heterogeneity",
    "I8_native_log_arity",
]


def bin_and_thin_csr(
    time: np.ndarray,
    ptr: np.ndarray,
    flat: np.ndarray,
    delta: float = 0.0,
    p_ret: float = 1.0,
    seed: int = 20261124,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, float] | None:
    """Apply Bernoulli(p_ret) retention and timestamp binning at width ``delta``."""
    m_ev = len(time)
    if p_ret < 1.0:
        rng = np.random.default_rng(seed)
        keep = np.flatnonzero(rng.random(m_ev) < p_ret)
        if len(keep) < 20:
            return None
        t_use = time[keep]
        groups = [tuple(sorted(set(int(x) for x in flat[ptr[i] : ptr[i + 1]]))) for i in keep]
    else:
        t_use = time
        groups = [tuple(sorted(set(int(x) for x in flat[ptr[i] : ptr[i + 1]]))) for i in range(m_ev)]

    if delta <= 0.0:
        u_times, inv = np.unique(t_use, return_inverse=True)
        bin_sets: list[set[int]] = [set() for _ in range(len(u_times))]
        for idx_b, g in zip(inv, groups):
            bin_sets[idx_b].update(g)
        sizes_u = [len(s) for s in bin_sets if len(s) >= 2]
        union_k = float(np.mean(sizes_u)) if sizes_u else 2.0
        sizes = [len(g) for g in groups]
        new_ptr = np.r_[0, np.cumsum(sizes)].astype(np.int64)
        new_flat = np.array([u for g in groups for u in g], dtype=np.int64)
        return t_use.astype(np.float64), new_ptr, new_flat, union_k

    t0 = float(t_use[0])
    b_idx = np.floor((t_use - t0) / delta).astype(np.int64)
    seen_in_bin: set[tuple[int, tuple[int, ...]]] = set()
    t_binned: list[float] = []
    g_binned: list[tuple[int, ...]] = []
    union_map: dict[int, set[int]] = collections.defaultdict(set)
    for b, g in zip(b_idx, groups):
        if len(g) < 2:
            continue
        ib = int(b)
        union_map[ib].update(g)
        key = (ib, g)
        if key not in seen_in_bin:
            seen_in_bin.add(key)
            t_binned.append(t0 + float(ib) * delta)
            g_binned.append(g)
    if len(t_binned) < 20:
        return None
    sizes_u = [len(s) for s in union_map.values() if len(s) >= 2]
    union_k = float(np.mean(sizes_u)) if sizes_u else 2.0
    sizes = [len(g) for g in g_binned]
    new_ptr = np.r_[0, np.cumsum(sizes)].astype(np.int64)
    new_flat = np.array([u for g in g_binned for u in g], dtype=np.int64)
    return np.asarray(t_binned, dtype=np.float64), new_ptr, new_flat, union_k


def eval_shard_coarsening(args: tuple[Path, int]) -> list[dict[str, Any]]:
    path, max_events = args
    st = load_atlas_shard(path, max_events=max_events)
    if st is None:
        return []
    time, ptr, flat, n = st["time"], st["ptr"], st["flat"], st["n"]
    if len(time) < 200 or n < 10:
        return []
    mu = compute_mu(time, ptr, flat)
    if not (np.isfinite(mu) and mu > 0):
        return []

    configs = [
        ("native", 0.0, 1.0),
        ("bin_0.1mu", 0.1 * mu, 1.0),
        ("bin_0.5mu", 0.5 * mu, 1.0),
        ("bin_2mu", 2.0 * mu, 1.0),
        ("bin_10mu", 10.0 * mu, 1.0),
        ("thin_p0.5", 0.0, 0.5),
        ("thin_p0.2", 0.0, 0.2),
    ]
    rows: list[dict[str, Any]] = []
    for cname, delta, p_ret in configs:
        bt = bin_and_thin_csr(time, ptr, flat, delta=delta, p_ret=p_ret)
        if bt is None:
            continue
        tb, pb, fb, uk = bt
        obs = compute_network_features(tb, pb, fb, n, union_k=uk, fit_iet=False)
        if obs:
            rows.append({"dataset_id": st["dataset_id"], "condition": cname, **obs})
    return rows


def summarize_rank_stability(raw_df: pd.DataFrame) -> pd.DataFrame:
    native = raw_df[raw_df["condition"] == "native"].set_index("dataset_id")
    conds = ["bin_0.1mu", "bin_0.5mu", "bin_2mu", "bin_10mu", "thin_p0.5", "thin_p0.2"]
    out = []
    for col in FRAGILE_COLS + INVARIANT_COLS:
        kind = "Standard Fragile" if col in FRAGILE_COLS else "Fundamental Invariant"
        rec: dict[str, Any] = {"feature": col, "kind": kind}
        n_valid_max = 0
        for cond in conds:
            sub = raw_df[raw_df["condition"] == cond].set_index("dataset_id")
            common = native.index.intersection(sub.index)
            x = native.loc[common, col].to_numpy(dtype=float)
            y = sub.loc[common, col].to_numpy(dtype=float)
            ok = np.isfinite(x) & np.isfinite(y)
            n_ok = int(ok.sum())
            n_valid_max = max(n_valid_max, n_ok)
            if n_ok >= 3 and np.std(x[ok]) > 1e-12 and np.std(y[ok]) > 1e-12:
                rho = float(stats.spearmanr(x[ok], y[ok]).statistic)
                iqr = float(np.subtract(*np.quantile(x[ok], [0.75, 0.25])))
                drift = float(np.median(np.abs(y[ok] - x[ok])) / max(iqr, 1e-6))
            else:
                rho = drift = float("nan")
            rec[f"rho_{cond}"] = rho
            rec[f"drift_{cond}"] = drift
        rec["n_streams"] = n_valid_max
        out.append(rec)
    return pd.DataFrame(out)


def main() -> int:
    parser = argparse.ArgumentParser(description="Coarse-graining and thinning stability benchmark")
    parser.add_argument("--input", type=Path, required=True, help="Single .npz shard or directory of shards")
    parser.add_argument("--output-dir", type=Path, required=True, help="Output directory")
    parser.add_argument("--max-events", type=int, default=80_000, help="Prefix cap per shard")
    parser.add_argument("--workers", type=int, default=4, help="Parallel workers")
    args = parser.parse_args()

    shards = discover_shards(args.input)
    if not shards:
        raise FileNotFoundError(f"No .npz shards found under {args.input}")
    tasks = [(s, args.max_events) for s in shards]
    all_rows: list[dict[str, Any]] = []
    if args.workers <= 1 or len(tasks) == 1:
        for t in tasks:
            all_rows.extend(eval_shard_coarsening(t))
    else:
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
            for rlist in ex.map(eval_shard_coarsening, tasks):
                all_rows.extend(rlist)

    args.output_dir.mkdir(parents=True, exist_ok=True)
    raw_df = pd.DataFrame(all_rows)
    raw_path = args.output_dir / "coarsening_raw.csv"
    raw_df.to_csv(raw_path, index=False)
    print(f"Wrote {len(raw_df)} coarsening rows -> {raw_path}")

    if raw_df["dataset_id"].nunique() >= 3:
        bench_df = summarize_rank_stability(raw_df)
        bench_path = args.output_dir / "coarsening_stability_summary.csv"
        bench_df.to_csv(bench_path, index=False)
        f_med = bench_df[bench_df["kind"] == "Standard Fragile"]["rho_bin_2mu"].median()
        i_med = bench_df[bench_df["kind"] == "Fundamental Invariant"]["rho_bin_2mu"].median()
        print(f"Median Spearman rho at Delta=2*mu: Fragile={f_med:.3f} vs Invariant={i_med:.3f} -> {bench_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
