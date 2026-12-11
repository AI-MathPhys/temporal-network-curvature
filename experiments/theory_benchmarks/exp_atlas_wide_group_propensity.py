#!/usr/bin/env python3
"""Atlas-wide within-order group-propensity classification (additive vs. multiplicative).

Extends the historical 68-record / 37-qualified native-group benchmark and the
164-family coarsening contrast across ALL eligible temporal networks in the
Temporal Network Atlas (both native higher-order hypergraphs and dyadic streams),
using contiguous, undecimated event blocks (no `np.linspace` decimation),
timestamp-balanced within-order log-likelihood contrasts, 2,000-replicate block
bootstrap confidence intervals, explicit minimum coverage and sample-size
qualification criteria, and family-level deduplication (one vote per independent
source family).

Evaluates BOTH:
  1. Degree-k homogeneous additive propensity (exact manuscript Eq. F.1--F.3):
       Lambda_add^(k)(g, t) = w_g * ( (1/k) * sum_{i in g} h_i(t) )^k
       Lambda_prod(g, t)    = w_g * prod_{i in g} h_i(t)
  2. Degree-1 arithmetic-mean additive propensity (legacy scorer reconciliation):
       Lambda_add^(1)(g, t) = w_g * ( (1/k) * sum_{i in g} h_i(t) )

Usage:
    python experiments/theory_benchmarks/exp_atlas_wide_group_propensity.py [--workers 32]
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import sparse
from scipy.special import logsumexp

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
from temporal_curvature.paths import get_paths  # noqa: E402

# Exact 14-bin normalized-age grid from benchmark_core.py / group_mark_atlas.py
REL = np.array([0.0, 0.05, 0.1, 0.2, 0.35, 0.55, 0.8, 1.1, 1.5, 2.0, 3.0, 4.5, 7.0, 12.0, np.inf], dtype=np.float64)
MAX_CONTIGUOUS_EVENTS = 150_000
MAX_CANDIDATES_EXPANDED = 2_000
MAX_CANDIDATES_LEGACY = 200
MAX_SCORED_EVENTS = 5_000
MIN_GROUP_RECURRENCE = 3
MIN_NODE_TIMESTAMPS = 6  # >= 5 inter-event intervals
N_BOOTSTRAP = 2_000
SEED = 20260906


def piecewise_hazard_norm(x_events: np.ndarray, x_censors: np.ndarray) -> np.ndarray:
    """Piecewise-constant normalized renewal hazard estimator (exact legacy estimator)."""
    allx = np.concatenate([x_events, x_censors]) if len(x_censors) else x_events
    n_ev = len(x_events)
    rates = np.empty(len(REL) - 1, dtype=np.float64)
    for k in range(len(REL) - 1):
        a = REL[k]
        b = REL[k + 1]
        if np.isinf(b):
            exposure = float(np.maximum(0.0, allx - a).sum())
            deaths = int(np.count_nonzero(x_events >= a))
        else:
            exposure = float(np.maximum(0.0, np.minimum(allx, b) - a).sum())
            deaths = int(np.count_nonzero((x_events >= a) & (x_events < b)))
        rates[k] = (deaths + 0.5) / (exposure + 0.5)
    return rates


def densest_block_bounds(t_sorted: np.ndarray, max_events: int) -> tuple[int, int]:
    """Contiguous block of length ``max_events`` with smallest time span (no decimation)."""
    n = len(t_sorted)
    if n <= max_events:
        return 0, n
    spans = t_sorted[max_events - 1 :] - t_sorted[: n - max_events + 1]
    lo = int(np.argmin(spans))
    return lo, lo + max_events


def _fast_contiguous_slice(
    t_raw: np.ndarray,
    valid_mask: np.ndarray | None,
    max_events: int,
) -> tuple[np.ndarray, np.ndarray]:
    """Return sorted timestamps and original event indices for the densest contiguous block.

    Avoids O(N log N) sorting on already-chronological multi-hundred-million-event shards.
    """
    n_tot = len(t_raw)
    is_sorted = bool(np.all(t_raw[:-1] <= t_raw[1:])) if n_tot > 1 else True
    if is_sorted:
        if valid_mask is None:
            lo, hi = densest_block_bounds(t_raw, max_events)
            sel = np.arange(lo, hi, dtype=np.int64)
            return t_raw[lo:hi], sel
        valid_idx = np.flatnonzero(valid_mask)
        if len(valid_idx) == 0:
            return np.empty(0, dtype=np.float64), np.empty(0, dtype=np.int64)
        t_v = t_raw[valid_idx]
        lo, hi = densest_block_bounds(t_v, max_events)
        return t_v[lo:hi], valid_idx[lo:hi]
    order = np.argsort(t_raw, kind="stable")
    if valid_mask is not None:
        order = order[valid_mask[order]]
    if len(order) == 0:
        return np.empty(0, dtype=np.float64), np.empty(0, dtype=np.int64)
    t_v = t_raw[order]
    lo, hi = densest_block_bounds(t_v, max_events)
    return t_v[lo:hi], order[lo:hi]


def load_shard_groups(path: Path, max_events: int = MAX_CONTIGUOUS_EVENTS) -> dict[str, Any] | None:
    """Load contiguous undecimated event tuples from an Atlas .npz shard."""
    with np.load(path, allow_pickle=False) as z:
        meta = json.loads(str(z["metadata_json"])) if "metadata_json" in z else {}
        did = str(meta.get("dataset_id") or path.stem)
        ev_class = str(meta.get("event_class", ""))
        if ev_class not in {"native_event", "derived_event"}:
            return {
                "dataset_id": did,
                "status": "non_event_class",
                "event_class": ev_class,
                "storage_mode": "none",
                "full_events": int(len(z["time"])) if "time" in z else 0,
            }
        t_raw = np.asarray(z["time"], dtype=np.float64)
        full_n = int(len(t_raw))
        if full_n < 300:
            return {
                "dataset_id": did,
                "status": "too_few_events",
                "event_class": ev_class,
                "storage_mode": "csr_group" if ("event_ptr" in z and len(z["event_ptr"]) > 1 and len(z["src"]) == 0) else "dyadic_src_dst",
                "full_events": full_n,
            }

        has_csr = ("event_ptr" in z) and (len(z["event_ptr"]) > 1) and (len(z["src"]) == 0)
        if has_csr:
            storage_mode = "csr_group"
            ep = np.asarray(z["event_ptr"], dtype=np.int64)
            en = np.asarray(z["event_nodes"], dtype=np.int64)
            sizes = np.diff(ep)
            _, sel = _fast_contiguous_slice(t_raw, sizes >= 2, max_events)
            if len(sel) < 300:
                return {
                    "dataset_id": did,
                    "status": "too_few_events",
                    "event_class": ev_class,
                    "storage_mode": storage_mode,
                    "full_events": full_n,
                }
            times_list: list[float] = []
            groups: list[tuple[int, ...]] = []
            for idx in sel:
                seg = en[ep[idx] : ep[idx + 1]]
                if len(seg) == 2:
                    u, v = int(seg[0]), int(seg[1])
                    if u == v:
                        continue
                    g = (u, v) if u < v else (v, u)
                else:
                    g = tuple(sorted(set(int(x) for x in seg)))
                    if len(g) < 2:
                        continue
                times_list.append(float(t_raw[idx]))
                groups.append(g)
            times = np.asarray(times_list, dtype=np.float64)
        else:
            storage_mode = "dyadic_src_dst"
            src = np.asarray(z["src"], dtype=np.int64)
            dst = np.asarray(z["dst"], dtype=np.int64)
            times, sel = _fast_contiguous_slice(t_raw, (src != dst) & (src >= 0) & (dst >= 0), max_events)
            if len(sel) < 300:
                return {
                    "dataset_id": did,
                    "status": "too_few_events",
                    "event_class": ev_class,
                    "storage_mode": storage_mode,
                    "full_events": full_n,
                }
            s_sel = src[sel]
            d_sel = dst[sel]
            a = np.minimum(s_sel, d_sel)
            b = np.maximum(s_sel, d_sel)
            groups = list(zip(a.tolist(), b.tolist()))

    n = len(groups)
    if n < 300:
        return {
            "dataset_id": did,
            "status": "too_few_events",
            "event_class": ev_class,
            "storage_mode": storage_mode,
            "full_events": full_n,
        }
    orders = np.fromiter((len(g) for g in groups), dtype=np.int64, count=n)
    return {
        "dataset_id": did,
        "status": "loaded",
        "event_class": ev_class,
        "storage_mode": storage_mode,
        "full_events": full_n,
        "analysis_events": n,
        "sampling": "exact" if n == full_n else f"contiguous_densest_{n}",
        "times": times,
        "groups": groups,
        "stream_mean_order": float(orders.mean()),
        "stream_max_order": int(orders.max()),
        "stream_frac_order_ge3": float((orders >= 3).mean()),
    }


def _block_bootstrap_ci(
    block_vals: np.ndarray,
    n_boot: int,
    rng: np.random.Generator,
) -> tuple[float, float]:
    nb = len(block_vals)
    if nb < 2:
        return float("nan"), float("nan")
    # Vectorized bootstrap in chunks to keep memory tiny even when nb is large
    boots = np.empty(n_boot, dtype=np.float64)
    chunk = 250
    for s in range(0, n_boot, chunk):
        e = min(s + chunk, n_boot)
        idx = rng.integers(0, nb, size=(e - s, nb))
        boots[s:e] = block_vals[idx].mean(axis=1)
    return float(np.quantile(boots, 0.025)), float(np.quantile(boots, 0.975))


def _coarse_contiguous_ci(
    block_vals: np.ndarray,
    n_coarse: int,
    n_boot: int,
    rng: np.random.Generator,
) -> tuple[float, float]:
    """Chronological coarse-block bootstrap (accounts for temporal autocorrelation across timestamps)."""
    nb = len(block_vals)
    if nb < 10:
        return float("nan"), float("nan")
    k = min(n_coarse, nb // 2)
    chunks = np.array_split(block_vals, k)
    cmeans = np.array([c.mean() for c in chunks if len(c) > 0], dtype=np.float64)
    return _block_bootstrap_ci(cmeans, n_boot, rng)


def score_dataset_group_propensity(
    loaded: dict[str, Any],
    max_candidates: int = MAX_CANDIDATES_EXPANDED,
    seed: int = SEED,
) -> dict[str, Any]:
    """Run within-order additive vs. multiplicative scoring (both degree-k and degree-1)."""
    base = {
        "dataset_id": loaded["dataset_id"],
        "event_class": loaded.get("event_class", ""),
        "storage_mode": loaded.get("storage_mode", ""),
        "events": int(loaded.get("full_events", 0)),
        "analysis_events": int(loaded.get("analysis_events", 0)),
        "sampling": loaded.get("sampling", ""),
        "stream_mean_order": loaded.get("stream_mean_order", float("nan")),
        "stream_max_order": loaded.get("stream_max_order", 0),
        "stream_frac_order_ge3": loaded.get("stream_frac_order_ge3", float("nan")),
        "max_candidates_cap": int(max_candidates),
    }
    if loaded.get("status") != "loaded":
        return {**base, "status": loaded.get("status", "load_failed")}

    t = loaded["times"]
    g = loaded["groups"]
    n = len(g)
    a = int(0.6 * n)
    b = int(0.8 * n)
    train = g[:a]
    count = collections.Counter(train)

    candidates = [x for x, c in count.items() if c >= MIN_GROUP_RECURRENCE and len(x) >= 2]
    if len(candidates) < 2:
        return {**base, "status": "insufficient_recurrent_groups", "candidate_groups": len(candidates)}
    if len(candidates) > max_candidates:
        candidates = sorted(candidates, key=lambda x: (-count[x], x))[:max_candidates]

    cnodes = sorted({v for x in candidates for v in x})
    ci = {v: i for i, v in enumerate(cnodes)}
    nt: dict[int, list[float]] = collections.defaultdict(list)
    for ti, gi in zip(t[:a], train):
        for v in gi:
            if v in ci:
                nt[v].append(float(ti))

    duration = max(float(t[a - 1] - t[0]), 1.0)
    t_train_end = float(t[a - 1])
    models: dict[int, tuple[float, np.ndarray]] = {}
    last = np.full(len(cnodes), np.nan, dtype=np.float64)
    for v in cnodes:
        x = np.unique(np.asarray(nt[v], dtype=np.float64))
        if len(x) >= MIN_NODE_TIMESTAMPS:
            mean_iet = duration / float(len(x))
            it = np.diff(x)
            cens = np.asarray([max(t_train_end - float(x[-1]), 0.0) / mean_iet], dtype=np.float64)
            models[v] = (mean_iet, piecewise_hazard_norm(it / mean_iet, cens))
            last[ci[v]] = float(x[-1])

    candidates = [x for x in candidates if all(v in models for v in x)]
    if len(candidates) < 2:
        return {**base, "status": "insufficient_fitted_candidates", "candidate_groups": len(candidates)}

    # Keep only order strata with >= 2 competing candidate groups (nontrivial within-order contrast)
    by_order_raw: dict[int, list[tuple[int, ...]]] = collections.defaultdict(list)
    for x in candidates:
        by_order_raw[len(x)].append(x)
    by_order = {k: gg for k, gg in by_order_raw.items() if len(gg) >= 2}
    if not by_order:
        return {**base, "status": "no_nontrivial_order_stratum", "candidate_groups": len(candidates)}

    nontrivial_candidates = {x for gg in by_order.values() for x in gg}

    # Build compact node arrays for vectorized hazard lookup
    active_nodes = sorted({v for x in nontrivial_candidates for v in x})
    ni = {v: i for i, v in enumerate(active_nodes)}
    n_act = len(active_nodes)
    mu_arr = np.array([models[v][0] for v in active_nodes], dtype=np.float64)
    rates_mat = np.vstack([models[v][1] for v in active_nodes])  # (n_act, 14)
    last_arr = np.array([last[ci[v]] for v in active_nodes], dtype=np.float64)
    node_idx_arange = np.arange(n_act, dtype=np.int64)

    # Sparse incidence matrix & static log-weight vector per order stratum
    order_state: dict[int, tuple[sparse.csr_matrix, np.ndarray, dict[tuple[int, ...], int]]] = {}
    for k, gg in by_order.items():
        rr: list[int] = []
        cc: list[int] = []
        for row_i, grp in enumerate(gg):
            for v in grp:
                rr.append(row_i)
                cc.append(ni[v])
        inc = sparse.csr_matrix((np.ones(len(rr), dtype=np.float64), (rr, cc)), shape=(len(gg), n_act))
        lf = np.log(np.array([count[grp] for grp in gg], dtype=np.float64) + 0.5)
        lookup = {grp: row_i for row_i, grp in enumerate(gg)}
        order_state[k] = (inc, lf, lookup)

    # Validation slice [a, b): update participant ages without scoring
    for ti, gi in zip(t[a:b], g[a:b]):
        for v in gi:
            idx_v = ni.get(v)
            if idx_v is not None:
                last_arr[idx_v] = float(ti)

    # Held-out test slice [b, n)
    eligible = sum(1 for x in g[b:] if x in nontrivial_candidates)
    if eligible == 0:
        return {
            **base,
            "status": "no_scored_events",
            "candidate_groups": len(nontrivial_candidates),
            "candidate_coverage": 0.0,
        }
    stride = max(1, eligible // MAX_SCORED_EVENTS)
    rows_t: list[float] = []
    rows_k: list[int] = []
    rows_dk: list[float] = []  # degree-k homogeneous additive (exact Eq. F.1)
    rows_d1: list[float] = []  # degree-1 arithmetic-mean additive (legacy scorer)

    seen = 0
    i = b
    rel_edges = REL[1:]
    n_bins_m1 = len(REL) - 2
    while i < n:
        t_cur = float(t[i])
        j = i + 1
        while j < n and t[j] == t_cur:
            j += 1

        # Collect eligible events to score in this simultaneous timestamp slice
        to_score: dict[int, list[tuple[int, ...]]] = collections.defaultdict(list)
        for gi in g[i:j]:
            if gi in nontrivial_candidates:
                seen += 1
                if seen % stride == 0:
                    to_score[len(gi)].append(gi)

        if to_score:
            age = np.maximum(t_cur - last_arr, 1e-9)
            bin_idx = np.minimum(np.searchsorted(rel_edges, age / mu_arr, side="right"), n_bins_m1)
            hz = np.clip(rates_mat[node_idx_arange, bin_idx], 1e-6, 50.0)
            log_hz = np.log(hz)

            for k, g_list in to_score.items():
                inc, lf, lookup = order_state[k]
                xp = lf + np.asarray(inc @ log_hz).ravel()
                mean_h = np.maximum(np.asarray(inc @ hz).ravel() / float(k), 1e-12)
                log_mean_h = np.log(mean_h)
                xa_k = lf + float(k) * log_mean_h
                xa_1 = lf + log_mean_h

                lse_p = float(logsumexp(xp))
                lse_ak = float(logsumexp(xa_k))
                lse_a1 = float(logsumexp(xa_1))
                for gi in g_list:
                    idx_g = lookup[gi]
                    dk = float((xp[idx_g] - lse_p) - (xa_k[idx_g] - lse_ak))
                    d1 = float((xp[idx_g] - lse_p) - (xa_1[idx_g] - lse_a1))
                    rows_t.append(t_cur)
                    rows_k.append(k)
                    rows_dk.append(dk)
                    rows_d1.append(d1)

        # Update ages for ALL events at timestamp t_cur after scoring
        for gi in g[i:j]:
            for v in gi:
                idx_v = ni.get(v)
                if idx_v is not None:
                    last_arr[idx_v] = t_cur
        i = j

    if not rows_t:
        return {
            **base,
            "status": "no_scored_events",
            "candidate_groups": len(nontrivial_candidates),
            "candidate_coverage": float(eligible / max(n - b, 1)),
        }

    df_ev = pd.DataFrame({"time": rows_t, "order": rows_k, "dk": rows_dk, "d1": rows_d1})
    grp_t = df_ev.groupby("time", sort=True)
    blk_dk = grp_t["dk"].mean().to_numpy(dtype=np.float64)
    blk_d1 = grp_t["d1"].mean().to_numpy(dtype=np.float64)

    rng = np.random.default_rng(seed + (abs(hash(loaded["dataset_id"])) % 100_000))
    dk_lo, dk_hi = _block_bootstrap_ci(blk_dk, N_BOOTSTRAP, rng)
    d1_lo, d1_hi = _block_bootstrap_ci(blk_d1, N_BOOTSTRAP, rng)
    dk_clo, dk_chi = _coarse_contiguous_ci(blk_dk, 20, N_BOOTSTRAP, rng)

    cov = float(eligible / max(n - b, 1))
    n_ev_sc = int(len(df_ev))
    n_ts_sc = int(len(blk_dk))
    qual_legacy = bool((cov >= 0.005) and (n_ev_sc >= 50) and (n_ts_sc >= 20))
    qual_strict = bool((cov >= 0.02) and (n_ev_sc >= 100) and (n_ts_sc >= 50))

    def _cls(lo: float, hi: float) -> str:
        if not (np.isfinite(lo) and np.isfinite(hi)):
            return "inconclusive"
        if lo > 0.0:
            return "multiplicative"
        if hi < 0.0:
            return "additive"
        return "inconclusive"

    uniq_t = np.unique(t)
    dt_res = float(np.min(np.diff(uniq_t))) if len(uniq_t) > 1 else float("nan")

    return {
        **base,
        "status": "scored",
        "candidate_groups": int(len(nontrivial_candidates)),
        "n_order_strata": int(len(by_order)),
        "candidate_coverage": cov,
        "events_scored": n_ev_sc,
        "timestamps_scored": n_ts_sc,
        "scored_mean_order": float(df_ev["order"].mean()),
        "scored_frac_order_ge3": float((df_ev["order"] >= 3).mean()),
        "resolution": dt_res,
        # Primary: degree-k homogeneous additive (exact Eq. F.1--F.3)
        "degk_event_mean": float(df_ev["dk"].mean()),
        "degk_tb_mean": float(blk_dk.mean()),
        "degk_boot_lo": dk_lo,
        "degk_boot_hi": dk_hi,
        "degk_coarse_boot_lo": dk_clo,
        "degk_coarse_boot_hi": dk_chi,
        "degk_classification": _cls(dk_lo, dk_hi),
        "degk_coarse_classification": _cls(dk_clo, dk_chi),
        # Reconciliation: degree-1 arithmetic-mean additive (legacy scorer)
        "deg1_event_mean": float(df_ev["d1"].mean()),
        "deg1_tb_mean": float(blk_d1.mean()),
        "deg1_boot_lo": d1_lo,
        "deg1_boot_hi": d1_hi,
        "deg1_classification": _cls(d1_lo, d1_hi),
        "coverage_qualified": qual_legacy,
        "strict_qualified": qual_strict,
    }


def _worker(args: tuple[str, Path, int]) -> dict[str, Any]:
    did, path, max_cand = args
    try:
        loaded = load_shard_groups(path)
        if loaded is None:
            return {"dataset_id": did, "status": "load_failed"}
        loaded["dataset_id"] = did
        return score_dataset_group_propensity(loaded, max_candidates=max_cand)
    except Exception as exc:
        return {"dataset_id": did, "status": f"error:{type(exc).__name__}"}


def summarize_cohort(df: pd.DataFrame, cohort_name: str, model_col: str, qual_col: str) -> dict[str, Any]:
    n_tot = int(len(df))
    n_scored = int((df["status"] == "scored").sum())
    qual = df[(df["status"] == "scored") & (df[qual_col] == True)]  # noqa: E712
    n_qual = int(len(qual))
    n_mult = int((qual[model_col] == "multiplicative").sum())
    n_add = int((qual[model_col] == "additive").sum())
    n_inc = int((qual[model_col] == "inconclusive").sum())
    n_inel = n_tot - n_qual
    tb_col = "degk_tb_mean" if model_col.startswith("degk") else "deg1_tb_mean"
    return {
        "cohort": cohort_name,
        "model": model_col,
        "qualification": qual_col,
        "n_evaluated": n_tot,
        "n_scored": n_scored,
        "n_qualified": n_qual,
        "n_ineligible": n_inel,
        "n_multiplicative": n_mult,
        "n_additive": n_add,
        "n_inconclusive": n_inc,
        "frac_multiplicative": float(n_mult / n_qual) if n_qual else float("nan"),
        "frac_additive": float(n_add / n_qual) if n_qual else float("nan"),
        "frac_inconclusive": float(n_inc / n_qual) if n_qual else float("nan"),
        "median_tb_contrast": float(qual[tb_col].median()) if n_qual else float("nan"),
        "iqr_tb_contrast": float(qual[tb_col].quantile(0.75) - qual[tb_col].quantile(0.25)) if n_qual else float("nan"),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Atlas-wide within-order group-propensity classification")
    parser.add_argument("--workers", type=int, default=32, help="Parallel worker processes")
    parser.add_argument("--max-candidates", type=int, default=MAX_CANDIDATES_EXPANDED, help="Max recurring candidate groups")
    parser.add_argument("--limit", type=int, default=0, help="Optional limit for smoke tests")
    args = parser.parse_args()

    t0 = time.time()
    paths = get_paths()
    atlas_dir = paths.atlas_dir
    if atlas_dir is None or not (atlas_dir / "01_Processed_networks").exists():
        raise FileNotFoundError("Local Atlas shard directory not found; set $TNC_ATLAS_DIR.")

    umap = pd.read_csv(paths.data_dir / "atlas_structural_descriptors.csv")
    g49 = pd.read_csv(paths.data_dir / "group_product_additive_classified.csv")
    rg164 = pd.read_csv(paths.data_dir / "rg_flow_points.csv")
    cat_path = atlas_dir / "00_Catalogue_and_documentation" / "atlas_catalogue.csv"
    ck_path = atlas_dir / "00_Catalogue_and_documentation" / "export_checksums.csv"

    cat = pd.read_csv(cat_path, low_memory=False) if cat_path.exists() else pd.DataFrame()
    ck = pd.read_csv(ck_path) if ck_path.exists() else pd.DataFrame()
    if len(ck):
        ck = ck[ck["kind"] == "processed_network"].drop_duplicates("dataset_id")
        dest_to_did = dict(zip(ck["destination"], ck["dataset_id"]))
    else:
        dest_to_did = {}

    # Build family and domain maps anchored on atlas_structural_descriptors (canonical 481 systems)
    _RAW_TO_CLEAN_DOMAIN = {
        "human": "Human social",
        "biology": "Biology & neural",
        "technology": "Tech & cyber",
        "commerce": "Markets & finance",
        "finance": "Markets & finance",
        "political": "Civic & institutions",
        "communication": "Communication",
        "physical": "Quantum & physical",
        "clinical": "Clinical & health",
        "infrastructure": "Infrastructure",
        "collaboration": "Academic & coauth.",
        "scientific": "Academic & coauth.",
    }
    did_to_fam = dict(zip(umap["dataset_id"], umap["independent_family"]))
    did_to_dom = dict(zip(umap["dataset_id"], umap["clean_domain"]))
    if len(cat):
        for r in cat.itertuples(index=False):
            did = getattr(r, "dataset_id", None)
            if not did:
                continue
            if did not in did_to_fam:
                fam = getattr(r, "curated_family", None) or getattr(r, "analysis_family", None) or did
                did_to_fam[did] = str(fam)
            if did not in did_to_dom:
                raw_dom = str(getattr(r, "curated_domain", None) or getattr(r, "domain", None) or "Other")
                did_to_dom[did] = _RAW_TO_CLEAN_DOMAIN.get(raw_dom.strip().lower(), raw_dom)

    # Discover all local .npz shards under 01_Processed_networks
    npz_files = sorted((atlas_dir / "01_Processed_networks").rglob("*.npz"))
    tasks: list[tuple[str, Path, int]] = []
    seen_dids: set[str] = set()
    for p in npz_files:
        rel = str(p.relative_to(atlas_dir))
        did = dest_to_did.get(rel)
        if not did:
            try:
                with np.load(p, allow_pickle=False) as z:
                    meta = json.loads(str(z["metadata_json"])) if "metadata_json" in z else {}
                did = str(meta.get("dataset_id") or p.stem)
            except Exception:
                did = p.stem
        if did in seen_dids:
            continue
        seen_dids.add(did)
        tasks.append((did, p, args.max_candidates))

    if args.limit > 0:
        tasks = tasks[: args.limit]

    small_tasks = [t for t in tasks if t[1].stat().st_size <= 300_000_000]
    large_tasks = [t for t in tasks if t[1].stat().st_size > 300_000_000]

    print(
        f"[GroupProp] Scoring {len(tasks)} local Atlas shards "
        f"(standard={len(small_tasks)} @ {args.workers}w, large>300MB={len(large_tasks)} @ 1w, max_cand={args.max_candidates})...",
        flush=True,
    )
    rows: list[dict[str, Any]] = []
    done = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        for res in ex.map(_worker, small_tasks, chunksize=1):
            rows.append(res)
            done += 1
            if done % 50 == 0 or done == len(small_tasks):
                n_sc = sum(1 for r in rows if r.get("status") == "scored")
                n_q = sum(1 for r in rows if r.get("coverage_qualified") is True)
                print(f"  [GroupProp] {done}/{len(tasks)} done (scored={n_sc}, qualified={n_q}, {time.time()-t0:.1f}s)", flush=True)
    for t_big in large_tasks:
        rows.append(_worker(t_big))
        done += 1
        print(f"  [GroupProp] {done}/{len(tasks)} done (large: {t_big[0]}, {time.time()-t0:.1f}s)", flush=True)

    df = pd.DataFrame(rows).sort_values("dataset_id").reset_index(drop=True)
    df["independent_family"] = df["dataset_id"].map(did_to_fam).fillna(df["dataset_id"])
    df["clean_domain"] = df["dataset_id"].map(did_to_dom).fillna("Other")
    df["is_higher_order"] = (df["stream_max_order"].fillna(0) >= 3) | (df["stream_mean_order"].fillna(0) > 2.0001)
    df["is_native_csr_group"] = df["storage_mode"] == "csr_group"
    df["in_umap_481"] = df["dataset_id"].isin(set(umap["dataset_id"]))
    df["in_legacy_49_scored"] = df["dataset_id"].isin(set(g49["dataset_id"]))
    df["in_legacy_37_qualified"] = df["dataset_id"].isin(set(g49[g49["coverage_qualified"] == True]["dataset_id"]))  # noqa: E712
    df["in_legacy_164_rg"] = df["dataset_id"].isin(set(rg164["dataset_id"]))

    # Family-level deduplication (one vote per independent_family)
    # Priority: coverage_qualified > scored > higher-order > timestamps_scored > candidate_coverage > dataset_id
    df["_rank_q"] = df["coverage_qualified"].eq(True).astype(int)
    df["_rank_s"] = (df["status"] == "scored").astype(int)
    df["_rank_u"] = df["in_umap_481"].astype(int)
    df["_rank_ts"] = df["timestamps_scored"].fillna(-1.0)
    df["_rank_cov"] = df["candidate_coverage"].fillna(-1.0)
    fam_df = (
        df.sort_values(
            ["_rank_q", "_rank_s", "_rank_ts", "_rank_cov", "_rank_u", "dataset_id"],
            ascending=[False, False, False, False, False, True],
        )
        .drop_duplicates("independent_family")
        .drop(columns=["_rank_q", "_rank_s", "_rank_u", "_rank_ts", "_rank_cov"])
        .sort_values("independent_family")
        .reset_index(drop=True)
    )
    df = df.drop(columns=["_rank_q", "_rank_s", "_rank_u", "_rank_ts", "_rank_cov"])

    # Also build dedicated higher-order-only family deduplication (in case a family has both dyadic & HO records)
    ho_fam_df = (
        df[df["is_higher_order"]]
        .assign(
            _q=lambda d: d["coverage_qualified"].eq(True).astype(int),
            _s=lambda d: (d["status"] == "scored").astype(int),
            _ts=lambda d: d["timestamps_scored"].fillna(-1.0),
        )
        .sort_values(["_q", "_s", "_ts", "dataset_id"], ascending=[False, False, False, True])
        .drop_duplicates("independent_family")
        .drop(columns=["_q", "_s", "_ts"])
    )
    csr_fam_df = (
        df[df["is_native_csr_group"]]
        .assign(
            _q=lambda d: d["coverage_qualified"].eq(True).astype(int),
            _s=lambda d: (d["status"] == "scored").astype(int),
            _ts=lambda d: d["timestamps_scored"].fillna(-1.0),
        )
        .sort_values(["_q", "_s", "_ts", "dataset_id"], ascending=[False, False, False, True])
        .drop_duplicates("independent_family")
        .drop(columns=["_q", "_s", "_ts"])
    )

    # Summary cohorts across both degree-k (exact Eq. F.1) and degree-1 (legacy scorer)
    cohorts = [
        ("all_atlas_families", fam_df),
        ("umap_canonical_families", fam_df[fam_df["in_umap_481"]]),
        ("higher_order_families_k_ge_3", ho_fam_df),
        ("native_csr_group_families", csr_fam_df),
        ("dyadic_only_families", fam_df[~fam_df["is_higher_order"]]),
        ("legacy_164_rg_families", fam_df[fam_df["in_legacy_164_rg"]]),
        ("legacy_37_qualified_records", df[df["in_legacy_37_qualified"]]),
        ("all_evaluated_records", df),
    ]
    sum_rows = []
    for cname, cdf in cohorts:
        for mcol in ("degk_classification", "degk_coarse_classification", "deg1_classification"):
            for qcol in ("coverage_qualified", "strict_qualified"):
                sum_rows.append(summarize_cohort(cdf, cname, mcol, qcol))

    # Domain-stratified summary on all_atlas_families (primary degk & coverage_qualified)
    for dom, dgrp in fam_df.groupby("clean_domain"):
        if len(dgrp) >= 3:
            sum_rows.append(summarize_cohort(dgrp, f"domain:{dom}", "degk_classification", "coverage_qualified"))

    sum_df = pd.DataFrame(sum_rows)

    # Direct reconciliation on legacy 37 qualified records
    m_leg = g49[g49["coverage_qualified"] == True].merge(  # noqa: E712
        df[["dataset_id", "degk_tb_mean", "degk_classification", "deg1_tb_mean", "deg1_classification", "coverage_qualified", "candidate_coverage", "events_scored", "timestamps_scored"]],
        on="dataset_id",
        how="left",
        suffixes=("_legacy", "_new"),
    )
    leg_deg1_r = float(m_leg["timestamp_balanced_product_minus_additive"].corr(m_leg["deg1_tb_mean"])) if len(m_leg) >= 3 else float("nan")
    leg_degk_r = float(m_leg["timestamp_balanced_product_minus_additive"].corr(m_leg["degk_tb_mean"])) if len(m_leg) >= 3 else float("nan")
    leg_deg1_agree = float((m_leg["classification"].replace({"product": "multiplicative"}) == m_leg["deg1_classification"]).mean())
    leg_degk_agree = float((m_leg["classification"].replace({"product": "multiplicative"}) == m_leg["degk_classification"]).mean())
    # Agreement between degk and deg1 across ALL qualified Atlas families
    q_all = fam_df[(fam_df["status"] == "scored") & (fam_df["coverage_qualified"] == True)]  # noqa: E712
    degk_vs_deg1_agree = float((q_all["degk_classification"] == q_all["deg1_classification"]).mean()) if len(q_all) else float("nan")
    degk_vs_deg1_sign_agree = float((np.sign(q_all["degk_tb_mean"]) == np.sign(q_all["deg1_tb_mean"])).mean()) if len(q_all) else float("nan")

    # Exclusion reason census at family level
    status_counts = fam_df["status"].value_counts(dropna=False).to_dict()
    scored_unqual = int(((fam_df["status"] == "scored") & (fam_df["coverage_qualified"] != True)).sum())  # noqa: E712

    out_rec = paths.data_dir / "atlas_wide_group_propensity_records.csv"
    out_fam = paths.data_dir / "atlas_wide_group_propensity_families.csv"
    out_sum = paths.data_dir / "atlas_wide_group_propensity_summary.csv"
    out_man = paths.data_dir / "atlas_wide_group_propensity_manifest.json"

    df.to_csv(out_rec, index=False)
    fam_df.to_csv(out_fam, index=False)
    sum_df.to_csv(out_sum, index=False)

    manifest = {
        "elapsed_sec": round(time.time() - t0, 2),
        "max_contiguous_events": MAX_CONTIGUOUS_EVENTS,
        "max_candidates_cap": int(args.max_candidates),
        "min_group_recurrence": MIN_GROUP_RECURRENCE,
        "min_node_timestamps": MIN_NODE_TIMESTAMPS,
        "n_bootstrap": N_BOOTSTRAP,
        "qualification_primary": {"candidate_coverage": 0.005, "events_scored": 50, "timestamps_scored": 20},
        "qualification_strict": {"candidate_coverage": 0.02, "events_scored": 100, "timestamps_scored": 50},
        "n_records_evaluated": int(len(df)),
        "n_families_evaluated": int(len(fam_df)),
        "family_status_counts": {str(k): int(v) for k, v in status_counts.items()},
        "n_families_scored_failed_coverage": scored_unqual,
        "degk_vs_deg1_qualified_family_class_agreement": degk_vs_deg1_agree,
        "degk_vs_deg1_qualified_family_sign_agreement": degk_vs_deg1_sign_agree,
        "legacy_37_reconciliation": {
            "n_matched": int(m_leg["degk_tb_mean"].notna().sum()),
            "corr_legacy_vs_deg1": leg_deg1_r,
            "corr_legacy_vs_degk": leg_degk_r,
            "class_agree_legacy_vs_deg1": leg_deg1_agree,
            "class_agree_legacy_vs_degk": leg_degk_agree,
        },
        "headline_all_families_degk": summarize_cohort(fam_df, "all_atlas_families", "degk_classification", "coverage_qualified"),
        "headline_higher_order_families_degk": summarize_cohort(ho_fam_df, "higher_order_families_k_ge_3", "degk_classification", "coverage_qualified"),
        "headline_native_csr_families_degk": summarize_cohort(csr_fam_df, "native_csr_group_families", "degk_classification", "coverage_qualified"),
        "headline_all_families_deg1": summarize_cohort(fam_df, "all_atlas_families", "deg1_classification", "coverage_qualified"),
    }
    out_man.write_text(json.dumps(manifest, indent=2))

    print("\n=== ATLAS-WIDE GROUP PROPENSITY SUMMARY (primary qualification) ===")
    print(sum_df[(sum_df["qualification"] == "coverage_qualified") & (sum_df["model"].isin(["degk_classification", "deg1_classification"])) & (~sum_df["cohort"].str.startswith("domain:"))][["cohort", "model", "n_evaluated", "n_qualified", "n_multiplicative", "n_additive", "n_inconclusive", "n_ineligible", "median_tb_contrast"]].to_string(index=False))
    print(f"\nLegacy 37 reconciliation: deg1 r={leg_deg1_r:.4f} (agree={leg_deg1_agree:.1%}), degk r={leg_degk_r:.4f} (agree={leg_degk_agree:.1%})")
    print(f"All-family degk vs deg1 agreement: class={degk_vs_deg1_agree:.1%}, sign={degk_vs_deg1_sign_agree:.1%}")
    print(f"Saved outputs to {out_fam.parent} in {time.time()-t0:.1f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
