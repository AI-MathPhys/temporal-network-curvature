#!/usr/bin/env python3
"""Atlas-wide descriptor stability under temporal coarsening, thinning & truncation.

Extends the historical 116-shard / 91-family (66% human-dominated) benchmark to
ALL eligible independent source families across the Temporal Network Atlas using
contiguous, undecimated event blocks (up to 80,000 events per family).

Evaluates all 17 primary descriptors:
  - 8 conventional timing descriptors (F1--F8):
      F1_simultaneity, F2_iet_burstiness, F3_weibull_kappa, F4_iet_cv,
      F5_lag1_autocorr, F6_renewal_defect, F7_partner_switch, F8_window_union_log_k
  - 9 structural descriptors (I1--I9, exact Atlas UMAP definitions):
      I1_macro_modulation, I2_participation_entropy, I3_active_core_ratio,
      I4_hub_dominance, I5_tie_recurrence, I6_neighborhood_breadth,
      I7_partner_heterogeneity, I8_native_log_arity, I9_native_order_entropy
plus legacy `I5_macro_split_stability` for direct row-by-row reconciliation with
Supplementary Table B1.

Applies 8 observation transformations to every eligible contiguous stream:
  - Temporal coarsening (binning with within-bin deduplication): Delta/mu in {0.1, 0.5, 2.0, 10.0}
  - Independent Bernoulli event thinning: p in {0.5, 0.2}
  - Contiguous temporal prefix truncation: fraction in {0.5T, 0.25T}

Reports pooled family-level Spearman rank stability and IQR-normalized drift
with 1,000-replicate family-level bootstrap 95% CIs, domain-stratified stability
across all Atlas domains, and direct comparison against the legacy 116-shard roster.

Usage:
    python experiments/theory_benchmarks/exp_atlas_wide_descriptor_stability.py [--workers 32]
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import math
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
from atlas_io import compute_mu, load_atlas_shard  # noqa: E402
from compute_atlas_features import compute_network_features  # noqa: E402
from compute_coarse_graining import bin_and_thin_csr  # noqa: E402
from temporal_curvature.paths import get_paths  # noqa: E402

TIMING_COLS = [
    "F1_simultaneity",
    "F2_iet_burstiness",
    "F3_weibull_kappa",
    "F4_iet_cv",
    "F5_lag1_autocorr",
    "F6_renewal_defect",
    "F7_partner_switch",
    "F8_window_union_log_k",
]
STRUCTURAL_COLS = [
    "I1_macro_modulation",
    "I2_participation_entropy",
    "I3_active_core_ratio",
    "I4_hub_dominance",
    "I5_tie_recurrence",
    "I6_neighborhood_breadth",
    "I7_partner_heterogeneity",
    "I8_native_log_arity",
    "I9_native_order_entropy",
]
LEGACY_EXTRA_COLS = ["I5_macro_split_stability"]
ALL_FEATURES = TIMING_COLS + STRUCTURAL_COLS + LEGACY_EXTRA_COLS

CONDITIONS = [
    "bin_0.1mu",
    "bin_0.5mu",
    "bin_2mu",
    "bin_10mu",
    "thin_p0.5",
    "thin_p0.2",
    "trunc_0.5T",
    "trunc_0.25T",
]

MAX_CONTIGUOUS_EVENTS = 80_000
MIN_EVENTS = 1_500
MIN_NODES = 15
N_BOOTSTRAP = 1_000
SEED = 20261211


def truncate_prefix_csr(
    time: np.ndarray,
    ptr: np.ndarray,
    flat: np.ndarray,
    frac_span: float,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, float] | None:
    """Contiguous temporal prefix retaining all events in [t0, t0 + frac_span * (t_end - t0)]."""
    t0 = float(time[0])
    t_cut = t0 + frac_span * float(time[-1] - t0)
    k = int(np.searchsorted(time, t_cut, side="right"))
    if k < 20:
        return None
    t_sub = time[:k]
    p_sub = ptr[: k + 1]
    f_sub = flat[: p_sub[-1]]
    u_times, inv = np.unique(t_sub, return_inverse=True)
    bin_sets: list[set[int]] = [set() for _ in range(len(u_times))]
    for e_i in range(k):
        bin_sets[inv[e_i]].update(int(x) for x in f_sub[p_sub[e_i] : p_sub[e_i + 1]])
    sizes_u = [len(s) for s in bin_sets if len(s) >= 2]
    union_k = float(np.mean(sizes_u)) if sizes_u else 2.0
    return t_sub, p_sub, f_sub, union_k


def load_contiguous_csr(path: Path, max_events: int = MAX_CONTIGUOUS_EVENTS) -> dict[str, Any] | None:
    """Fast contiguous CSR loader preserving all hyperedge sizes >= 2 (no 25-node truncation)."""
    with np.load(path, allow_pickle=False) as z:
        meta: dict[str, Any] = {}
        if "metadata_json" in z.files and z["metadata_json"].size:
            raw = z["metadata_json"].item() if z["metadata_json"].ndim == 0 else z["metadata_json"][0]
            meta = json.loads(str(raw))
        ev_class = str(meta.get("event_class", ""))
        if ev_class and ev_class not in {"native_event", "derived_event"}:
            return None
        t_raw = np.asarray(z["time"], dtype=np.float64)
        if len(t_raw) == 0:
            return None
        is_sorted = bool(np.all(t_raw[:-1] <= t_raw[1:])) if len(t_raw) > 1 else True

        has_csr = ("event_ptr" in z.files) and (z["event_ptr"].size > 1) and (len(z["src"]) == 0)
        if has_csr:
            ep = np.asarray(z["event_ptr"], dtype=np.int64)
            en = np.asarray(z["event_nodes"], dtype=np.int64)
            sizes = np.diff(ep)
            if is_sorted:
                sel = np.flatnonzero(sizes >= 2)[:max_events]
            else:
                order = np.argsort(t_raw, kind="stable")
                sel = order[sizes[order] >= 2][:max_events]
            if len(sel) == 0:
                return None
            t_list: list[float] = []
            m_list: list[np.ndarray] = []
            for idx in sel:
                g = np.unique(en[ep[idx] : ep[idx + 1]])
                if len(g) >= 2:
                    t_list.append(float(t_raw[idx]))
                    m_list.append(g)
            if not m_list:
                return None
            time_out = np.asarray(t_list, dtype=np.float64)
            time_out = time_out - time_out[0]
            ptr_out = np.r_[0, np.cumsum([len(g) for g in m_list])].astype(np.int64)
            flat_raw = np.concatenate(m_list).astype(np.int64)
        else:
            src = np.asarray(z["src"], dtype=np.int64)
            dst = np.asarray(z["dst"], dtype=np.int64)
            keep = (src != dst) & (src >= 0) & (dst >= 0)
            if is_sorted:
                sel = np.flatnonzero(keep)[:max_events]
            else:
                order = np.argsort(t_raw, kind="stable")
                sel = order[keep[order]][:max_events]
            if len(sel) == 0:
                return None
            time_out = t_raw[sel] - float(t_raw[sel[0]])
            s_sel = src[sel]
            d_sel = dst[sel]
            u = np.minimum(s_sel, d_sel)
            v = np.maximum(s_sel, d_sel)
            n_ev = len(time_out)
            ptr_out = np.arange(0, 2 * n_ev + 1, 2, dtype=np.int64)
            flat_raw = np.empty(2 * n_ev, dtype=np.int64)
            flat_raw[0::2] = u
            flat_raw[1::2] = v

    uniq, inv = np.unique(flat_raw, return_inverse=True)
    return {
        "time": time_out,
        "ptr": ptr_out,
        "flat": inv.astype(np.int64),
        "n": int(len(uniq)),
        "dataset_id": str(meta.get("dataset_id", path.stem)),
    }


def eval_family_shard(args: tuple[str, str, str, Path]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Evaluate one canonical family shard across native + 8 observation transforms."""
    fam, did, domain, path = args
    meta_out = {"independent_family": fam, "dataset_id": did, "clean_domain": domain}
    try:
        st = load_contiguous_csr(path, max_events=MAX_CONTIGUOUS_EVENTS)
    except Exception as exc:
        return {**meta_out, "eligible": False, "exclusion_reason": f"load_error:{type(exc).__name__}"}, []

    if st is None:
        return {**meta_out, "eligible": False, "exclusion_reason": "empty_or_invalid_shard"}, []

    time_arr, ptr, flat, n = st["time"], st["ptr"], st["flat"], st["n"]
    E = int(len(time_arr))
    if E < MIN_EVENTS:
        return {**meta_out, "eligible": False, "exclusion_reason": "too_few_events", "events_used": E, "nodes": n}, []
    if n < MIN_NODES:
        return {**meta_out, "eligible": False, "exclusion_reason": "too_few_nodes", "events_used": E, "nodes": n}, []
    span = float(time_arr[-1] - time_arr[0])
    if span <= 0.0:
        return {**meta_out, "eligible": False, "exclusion_reason": "zero_time_span", "events_used": E, "nodes": n}, []

    mu = compute_mu(time_arr, ptr, flat)
    if not (np.isfinite(mu) and mu > 0.0):
        return {**meta_out, "eligible": False, "exclusion_reason": "nonpositive_mu", "events_used": E, "nodes": n}, []

    rows: list[dict[str, Any]] = []
    # Native + binning + thinning
    bt_configs = [
        ("native", 0.0, 1.0),
        ("bin_0.1mu", 0.1 * mu, 1.0),
        ("bin_0.5mu", 0.5 * mu, 1.0),
        ("bin_2mu", 2.0 * mu, 1.0),
        ("bin_10mu", 10.0 * mu, 1.0),
        ("thin_p0.5", 0.0, 0.5),
        ("thin_p0.2", 0.0, 0.2),
    ]
    for cname, delta, p_ret in bt_configs:
        bt = bin_and_thin_csr(time_arr, ptr, flat, delta=delta, p_ret=p_ret, seed=20261124)
        if bt is None:
            continue
        tb, pb, fb, uk = bt
        obs = compute_network_features(tb, pb, fb, n, union_k=uk, fit_iet=False)
        if obs:
            # Match legacy F4_iet_cv = log1p(iet_cv) scale used in feature_invariance_benchmark.csv
            if np.isfinite(obs.get("F4_iet_cv", float("nan"))):
                obs["F4_iet_cv_raw"] = obs["F4_iet_cv"]
                obs["F4_iet_cv"] = math.log1p(max(obs["F4_iet_cv"], 0.0))
            rows.append({**meta_out, "condition": cname, "mu": float(mu), **obs})

    # Contiguous temporal prefix truncation
    for cname, frac in (("trunc_0.5T", 0.5), ("trunc_0.25T", 0.25)):
        tr = truncate_prefix_csr(time_arr, ptr, flat, frac)
        if tr is None:
            continue
        tb, pb, fb, uk = tr
        obs = compute_network_features(tb, pb, fb, n, union_k=uk, fit_iet=False)
        if obs:
            if np.isfinite(obs.get("F4_iet_cv", float("nan"))):
                obs["F4_iet_cv_raw"] = obs["F4_iet_cv"]
                obs["F4_iet_cv"] = math.log1p(max(obs["F4_iet_cv"], 0.0))
            rows.append({**meta_out, "condition": cname, "mu": float(mu), **obs})

    if not any(r["condition"] == "native" for r in rows):
        return {**meta_out, "eligible": False, "exclusion_reason": "native_feature_failed", "events_used": E, "nodes": n}, []

    return {
        **meta_out,
        "eligible": True,
        "exclusion_reason": "none",
        "events_used": E,
        "nodes": int(n),
        "mu": float(mu),
        "n_conditions_ok": len(rows),
    }, rows


def _spearman_and_drift(x: np.ndarray, y: np.ndarray) -> tuple[float, float]:
    if len(x) < 5:
        return float("nan"), float("nan")
    sx, sy = float(np.std(x)), float(np.std(y))
    iqr = float(np.quantile(x, 0.75) - np.quantile(x, 0.25))
    drift = float(np.median(np.abs(y - x)) / iqr) if iqr > 1e-12 else (0.0 if np.max(np.abs(y - x)) < 1e-12 else float("nan"))
    if sx < 1e-12 and sy < 1e-12:
        # Constant identical descriptors (e.g. purely dyadic subset for I8/I9)
        return (1.0 if np.max(np.abs(y - x)) < 1e-12 else float("nan")), drift
    if sx < 1e-12 or sy < 1e-12:
        return float("nan"), drift
    rho = float(stats.spearmanr(x, y).statistic)
    return rho, drift


def bootstrap_stability_pair(
    x: np.ndarray,
    y: np.ndarray,
    n_boot: int,
    rng: np.random.Generator,
) -> dict[str, float]:
    """Point estimate + family-level bootstrap 95% CI for Spearman rho and IQR-normalized drift."""
    rho, drift = _spearman_and_drift(x, y)
    n = len(x)
    if n < 8 or not np.isfinite(rho):
        return {
            "n_families": n,
            "rho": rho,
            "rho_ci_lo": float("nan"),
            "rho_ci_hi": float("nan"),
            "drift": drift,
            "drift_ci_lo": float("nan"),
            "drift_ci_hi": float("nan"),
        }
    b_rho = np.empty(n_boot, dtype=np.float64)
    b_dr = np.empty(n_boot, dtype=np.float64)
    for b in range(n_boot):
        idx = rng.integers(0, n, size=n)
        r_b, d_b = _spearman_and_drift(x[idx], y[idx])
        b_rho[b] = r_b
        b_dr[b] = d_b
    ok_r = b_rho[np.isfinite(b_rho)]
    ok_d = b_dr[np.isfinite(b_dr)]
    return {
        "n_families": n,
        "rho": rho,
        "rho_ci_lo": float(np.quantile(ok_r, 0.025)) if len(ok_r) >= 20 else float("nan"),
        "rho_ci_hi": float(np.quantile(ok_r, 0.975)) if len(ok_r) >= 20 else float("nan"),
        "drift": drift,
        "drift_ci_lo": float(np.quantile(ok_d, 0.025)) if len(ok_d) >= 20 else float("nan"),
        "drift_ci_hi": float(np.quantile(ok_d, 0.975)) if len(ok_d) >= 20 else float("nan"),
    }


def summarize_table(raw_df: pd.DataFrame, n_boot: int, seed: int) -> tuple[pd.DataFrame, dict[str, Any]]:
    """Compute per-feature and class-median stability with family-level bootstrap CIs."""
    nat = raw_df[raw_df["condition"] == "native"].set_index("independent_family")
    rng = np.random.default_rng(seed)

    rows = []
    for feat in ALL_FEATURES:
        kind = "Timing" if feat in TIMING_COLS else ("Structural" if feat in STRUCTURAL_COLS else "Legacy_split")
        rec: dict[str, Any] = {"feature": feat, "kind": kind}
        n_max = 0
        for cond in CONDITIONS:
            sub = raw_df[raw_df["condition"] == cond].set_index("independent_family")
            common = nat.index.intersection(sub.index)
            x = nat.loc[common, feat].to_numpy(dtype=np.float64)
            y = sub.loc[common, feat].to_numpy(dtype=np.float64)
            ok = np.isfinite(x) & np.isfinite(y)
            st_pair = bootstrap_stability_pair(x[ok], y[ok], n_boot=n_boot, rng=rng)
            n_max = max(n_max, st_pair["n_families"])
            rec[f"n_{cond}"] = st_pair["n_families"]
            rec[f"rho_{cond}"] = st_pair["rho"]
            rec[f"rho_{cond}_lo"] = st_pair["rho_ci_lo"]
            rec[f"rho_{cond}_hi"] = st_pair["rho_ci_hi"]
            rec[f"drift_{cond}"] = st_pair["drift"]
            rec[f"drift_{cond}_lo"] = st_pair["drift_ci_lo"]
            rec[f"drift_{cond}_hi"] = st_pair["drift_ci_hi"]
        rec["n_families_max"] = n_max
        rows.append(rec)
    sum_df = pd.DataFrame(rows)

    # Family-level joint bootstrap of CLASS MEDIANS (Timing F1..F8 vs Structural I1..I9) across conditions
    fams = nat.index.to_numpy()
    nf = len(fams)
    class_summary: dict[str, Any] = {}
    for cond in CONDITIONS:
        sub = raw_df[raw_df["condition"] == cond].set_index("independent_family")
        common = nat.index.intersection(sub.index)
        nc = len(common)
        if nc < 8:
            continue
        # Point medians from sum_df
        t_med = float(sum_df[sum_df["kind"] == "Timing"][f"rho_{cond}"].median())
        s_med = float(sum_df[sum_df["kind"] == "Structural"][f"rho_{cond}"].median())
        t_dr = float(sum_df[sum_df["kind"] == "Timing"][f"drift_{cond}"].median())
        s_dr = float(sum_df[sum_df["kind"] == "Structural"][f"drift_{cond}"].median())

        # Joint family bootstrap (resampling the SAME family indices across all 17 features!)
        nat_mat = {f: nat.loc[common, f].to_numpy(dtype=np.float64) for f in TIMING_COLS + STRUCTURAL_COLS}
        sub_mat = {f: sub.loc[common, f].to_numpy(dtype=np.float64) for f in TIMING_COLS + STRUCTURAL_COLS}
        bt_med = np.empty(n_boot, dtype=np.float64)
        bs_med = np.empty(n_boot, dtype=np.float64)
        bgap = np.empty(n_boot, dtype=np.float64)
        for b in range(n_boot):
            idx = rng.integers(0, nc, size=nc)
            trhos = []
            for f in TIMING_COLS:
                xb, yb = nat_mat[f][idx], sub_mat[f][idx]
                ok = np.isfinite(xb) & np.isfinite(yb)
                r, _ = _spearman_and_drift(xb[ok], yb[ok])
                if np.isfinite(r):
                    trhos.append(r)
            srhos = []
            for f in STRUCTURAL_COLS:
                xb, yb = nat_mat[f][idx], sub_mat[f][idx]
                ok = np.isfinite(xb) & np.isfinite(yb)
                r, _ = _spearman_and_drift(xb[ok], yb[ok])
                if np.isfinite(r):
                    srhos.append(r)
            bt_med[b] = float(np.median(trhos)) if trhos else float("nan")
            bs_med[b] = float(np.median(srhos)) if srhos else float("nan")
            bgap[b] = bs_med[b] - bt_med[b]
        class_summary[cond] = {
            "n_families": int(nc),
            "timing_median_rho": t_med,
            "timing_rho_ci": [float(np.nanquantile(bt_med, 0.025)), float(np.nanquantile(bt_med, 0.975))],
            "structural_median_rho": s_med,
            "structural_rho_ci": [float(np.nanquantile(bs_med, 0.025)), float(np.nanquantile(bs_med, 0.975))],
            "gap_structural_minus_timing": s_med - t_med,
            "gap_ci": [float(np.nanquantile(bgap, 0.025)), float(np.nanquantile(bgap, 0.975))],
            "timing_median_drift": t_dr,
            "structural_median_drift": s_dr,
        }
    return sum_df, class_summary


def main() -> int:
    parser = argparse.ArgumentParser(description="Atlas-wide 17-descriptor coarsening, thinning & truncation benchmark")
    parser.add_argument("--workers", type=int, default=32, help="Parallel worker processes")
    parser.add_argument("--n-boot", type=int, default=N_BOOTSTRAP, help="Family-level bootstrap replicates")
    parser.add_argument("--limit", type=int, default=0, help="Optional limit for smoke tests")
    args = parser.parse_args()

    t0 = time.time()
    paths = get_paths()
    atlas_dir = paths.atlas_dir
    if atlas_dir is None or not (atlas_dir / "01_Processed_networks").exists():
        raise FileNotFoundError("Local Atlas shard directory not found; set $TNC_ATLAS_DIR.")

    umap = pd.read_csv(paths.data_dir / "atlas_structural_descriptors.csv")
    ck = pd.read_csv(atlas_dir / "00_Catalogue_and_documentation" / "export_checksums.csv")
    ck = ck[ck["kind"] == "processed_network"].drop_duplicates("dataset_id").set_index("dataset_id")

    # Map canonical 481 independent systems to local .npz files
    local_by_rel = {str(p.relative_to(atlas_dir)): p for p in (atlas_dir / "01_Processed_networks").rglob("*.npz")}
    tasks: list[tuple[str, str, str, Path]] = []
    census_rows: list[dict[str, Any]] = []

    for r in umap.itertuples(index=False):
        fam = str(r.independent_family)
        did = str(r.dataset_id)
        dom = str(r.clean_domain)
        if did in ck.index:
            rel = str(ck.loc[did, "destination"])
            p = local_by_rel.get(rel)
            if p is not None and p.exists():
                tasks.append((fam, did, dom, p))
                continue
        census_rows.append({
            "independent_family": fam,
            "dataset_id": did,
            "clean_domain": dom,
            "eligible": False,
            "exclusion_reason": "external_or_metadata_only_no_shard",
        })

    if args.limit > 0:
        tasks = tasks[: args.limit]

    small_tasks = [t for t in tasks if t[3].stat().st_size <= 300_000_000]
    large_tasks = [t for t in tasks if t[3].stat().st_size > 300_000_000]

    print(
        f"[Stability] Evaluating {len(tasks)} canonical Atlas families across 8 transforms "
        f"(standard={len(small_tasks)} @ {args.workers}w, large>300MB={len(large_tasks)} @ 1w)...",
        flush=True,
    )
    raw_rows: list[dict[str, Any]] = []
    done = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        for c_row, f_rows in ex.map(eval_family_shard, small_tasks, chunksize=1):
            census_rows.append(c_row)
            raw_rows.extend(f_rows)
            done += 1
            if done % 50 == 0 or done == len(small_tasks):
                n_el = sum(1 for c in census_rows if c.get("eligible") is True)
                print(f"  [Stability] {done}/{len(tasks)} done (eligible={n_el}, rows={len(raw_rows)}, {time.time()-t0:.1f}s)", flush=True)
    for t_big in large_tasks:
        c_row, f_rows = eval_family_shard(t_big)
        census_rows.append(c_row)
        raw_rows.extend(f_rows)
        done += 1
        print(f"  [Stability] {done}/{len(tasks)} done (large: {t_big[1]}, {time.time()-t0:.1f}s)", flush=True)

    census_df = pd.DataFrame(census_rows).sort_values("independent_family").reset_index(drop=True)
    raw_df = pd.DataFrame(raw_rows).sort_values(["independent_family", "condition"]).reset_index(drop=True)

    # Pooled summary + family bootstrap CIs
    sum_df, class_summary = summarize_table(raw_df, n_boot=args.n_boot, seed=SEED)

    # Domain-stratified summary (every domain with >= 6 eligible families, plus non-human pooled!)
    dom_rows = []
    rng_dom = np.random.default_rng(SEED + 77)
    eligible_fams = raw_df[raw_df["condition"] == "native"]
    dom_groups = [("ALL_ATLAS", raw_df), ("NON_HUMAN_ALL", raw_df[raw_df["clean_domain"] != "Human social"])]
    for dom, grp in raw_df.groupby("clean_domain"):
        if grp[grp["condition"] == "native"]["independent_family"].nunique() >= 6:
            dom_groups.append((str(dom), grp))

    for dname, ddf in dom_groups:
        n_dom = int(ddf[ddf["condition"] == "native"]["independent_family"].nunique())
        d_sum, d_cls = summarize_table(ddf, n_boot=min(args.n_boot, 500), seed=int(rng_dom.integers(1, 1_000_000)))
        for cond in ("bin_0.5mu", "bin_2mu", "bin_10mu", "thin_p0.2", "trunc_0.5T", "trunc_0.25T"):
            if cond not in d_cls:
                continue
            c = d_cls[cond]
            dom_rows.append({
                "domain": dname,
                "n_families": n_dom,
                "condition": cond,
                "timing_median_rho": c["timing_median_rho"],
                "timing_rho_ci_lo": c["timing_rho_ci"][0],
                "timing_rho_ci_hi": c["timing_rho_ci"][1],
                "structural_median_rho": c["structural_median_rho"],
                "structural_rho_ci_lo": c["structural_rho_ci"][0],
                "structural_rho_ci_hi": c["structural_rho_ci"][1],
                "gap_structural_minus_timing": c["gap_structural_minus_timing"],
                "gap_ci_lo": c["gap_ci"][0],
                "gap_ci_hi": c["gap_ci"][1],
                "timing_median_drift": c["timing_median_drift"],
                "structural_median_drift": c["structural_median_drift"],
            })
    dom_df = pd.DataFrame(dom_rows)

    # Domain composition of eligible families
    dom_comp = eligible_fams["clean_domain"].value_counts().to_dict()
    excl_counts = census_df[~census_df["eligible"]]["exclusion_reason"].value_counts().to_dict()

    out_raw = paths.data_dir / "atlas_wide_descriptor_stability_raw.csv"
    out_sum = paths.data_dir / "atlas_wide_descriptor_stability_summary.csv"
    out_dom = paths.data_dir / "atlas_wide_descriptor_stability_by_domain.csv"
    out_man = paths.data_dir / "atlas_wide_descriptor_stability_manifest.json"

    raw_df.to_csv(out_raw, index=False)
    sum_df.to_csv(out_sum, index=False)
    dom_df.to_csv(out_dom, index=False)

    manifest = {
        "elapsed_sec": round(time.time() - t0, 2),
        "max_contiguous_events": MAX_CONTIGUOUS_EVENTS,
        "min_events": MIN_EVENTS,
        "min_nodes": MIN_NODES,
        "n_bootstrap": int(args.n_boot),
        "n_total_canonical_systems": int(len(census_df)),
        "n_eligible_families": int(len(eligible_fams)),
        "n_excluded_families": int((~census_df["eligible"]).sum()),
        "exclusion_reasons": {str(k): int(v) for k, v in excl_counts.items()},
        "eligible_domain_composition": {str(k): int(v) for k, v in dom_comp.items()},
        "class_medians_pooled": class_summary,
    }
    out_man.write_text(json.dumps(manifest, indent=2))

    print(f"\n=== ATLAS-WIDE 17-DESCRIPTOR STABILITY (n={len(eligible_fams)} independent families) ===")
    print(sum_df[["feature", "kind", "n_families_max", "rho_bin_0.5mu", "rho_bin_2mu", "drift_bin_2mu", "rho_bin_10mu", "rho_thin_p0.2", "rho_trunc_0.25T"]].to_string(index=False))
    print("\n=== CLASS MEDIANS BY DOMAIN AT Delta = 2*mu ===")
    print(dom_df[dom_df["condition"] == "bin_2mu"][["domain", "n_families", "timing_median_rho", "structural_median_rho", "gap_structural_minus_timing", "gap_ci_lo", "gap_ci_hi"]].to_string(index=False))
    print(f"\nSaved outputs in {time.time()-t0:.1f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
