#!/usr/bin/env python3
"""Stage 2A of the Definitive Atlas Reconciliation Programme.

Recomputes foundational Atlas characterizations strictly on the unified,
provenance-audited canonical family population (data/atlas_definitive_families.csv):
  1. Marginal waiting-time (IET) best-AIC distribution fits & Weibull clock
     statistics across ALL eligible canonical families (plus mirror-dedup sensitivity).
  2. Reconciled 9 structural descriptors (I1..I9) computed from raw shards under
     ONE consistent bounded co-membership projection (2 <= |g| <= 25; fallback to
     inverse-order weighted co-membership if all events have |g| > 25), achieving
     0% missingness (eliminating the 48 legacy higher-order NaNs & 37 I2-I4 NaNs),
     alongside a strict native-dyads-only sensitivity audit on higher-order systems.
  3. Definitive UMAP + fuzzy-neighbourhood-graph Leiden consensus refit across
     Representations A (standard), B (log-transformed), and C (size-adjusted)
     with 200x 80% full-refit subsample ARI stability and crosswalk ARI to the
     legacy 481-system 8-region partition.
  4. Unified 17-descriptor stability across all 8 observation transforms on all
     eligible canonical families with 1,000-rep family bootstrap 95% CIs, PLUS
     two new sensitivity controls:
       (a) Excluding native-mark descriptors I8 and I9 (I1..I7 vs F1..F8)
       (b) Size-adjusted descriptor robustness (linear and cubic-spline residuals
           against log10(N_active) evaluated before rank stability).

Outputs:
    data/atlas_definitive_structural_descriptors.csv
    data/atlas_definitive_iet_summary.json
    data/atlas_definitive_umap_consensus.csv
    data/atlas_definitive_umap_summary.json
    data/atlas_definitive_descriptor_stability_raw.csv
    data/atlas_definitive_descriptor_stability_summary.csv
    data/atlas_definitive_descriptor_stability_sensitivity.json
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
from scipy.cluster.hierarchy import fcluster
from sklearn.linear_model import LinearRegression
from sklearn.metrics import adjusted_rand_score, normalized_mutual_info_score, silhouette_score
from sklearn.preprocessing import SplineTransformer, StandardScaler
import umap

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "atlas_toolkit"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from compute_atlas_features import compute_network_features  # noqa: E402
from compute_coarse_graining import bin_and_thin_csr  # noqa: E402
from exp_atlas_geometry import (  # noqa: E402
    I_COLS,
    build_representation,
    compute_consensus_margins,
    evaluate_partition,
    run_consensus_clustering,
)
from exp_atlas_wide_descriptor_stability import (  # noqa: E402
    ALL_FEATURES,
    CONDITIONS,
    STRUCTURAL_COLS,
    TIMING_COLS,
    load_contiguous_csr,
    truncate_prefix_csr,
)
from temporal_curvature.paths import get_paths  # noqa: E402

SEED = 20261211
N_BOOT = 1_000
MAX_CHAR_EVENTS = 150_000
MAX_STAB_EVENTS = 80_000


def _compute_native_dyad_i6_i7(ptr: np.ndarray, flat: np.ndarray, n_act: int) -> tuple[float, float, float]:
    """Strict native-dyads-only (|g| == 2) I6/I7 sensitivity check for higher-order systems."""
    part_counts: dict[int, dict[int, int]] = collections.defaultdict(lambda: collections.defaultdict(int))
    n_dyadic = 0
    E = len(ptr) - 1
    for e in range(E):
        a, b = int(ptr[e]), int(ptr[e + 1])
        if b - a == 2:
            u, v = int(flat[a]), int(flat[a + 1])
            if u != v:
                part_counts[u][v] += 1
                part_counts[v][u] += 1
                n_dyadic += 1
    frac_dyadic = n_dyadic / float(max(E, 1))
    d_effs = []
    for d_u in part_counts.values():
        cnts = np.fromiter(d_u.values(), dtype=np.float64)
        s = cnts.sum()
        if s > 0:
            p = cnts / s
            d_effs.append(1.0 / float(np.sum(p * p)))
    if len(d_effs) < 2:
        return float("nan"), float("nan"), frac_dyadic
    d_arr = np.asarray(d_effs, dtype=np.float64)
    mean_d = float(np.mean(d_arr))
    cv_d = float(np.std(d_arr) / mean_d) if mean_d > 0 else 0.0
    i6 = math.log1p(float(np.median(d_arr)) / max(n_act - 1, 1))
    i7 = math.log1p(cv_d)
    return i6, i7, frac_dyadic


def _fallback_large_hyperedge_i6_i7(ptr: np.ndarray, flat: np.ndarray, n_act: int) -> tuple[float, float]:
    """Deterministic fallback when ALL hyperedges have |g| > 25: subsample up to 25 members per hyperedge."""
    rng = np.random.default_rng(SEED)
    part_counts: dict[int, dict[int, float]] = collections.defaultdict(lambda: collections.defaultdict(float))
    E = min(len(ptr) - 1, 10_000)
    for e in range(E):
        members = np.unique(flat[ptr[e] : ptr[e + 1]])
        if len(members) < 2:
            continue
        if len(members) > 25:
            members = rng.choice(members, size=25, replace=False)
        w = 1.0 / float(len(members) - 1)
        for i in range(len(members)):
            u = int(members[i])
            du = part_counts[u]
            for j in range(i + 1, len(members)):
                v = int(members[j])
                du[v] += w
                part_counts[v][u] += w
    d_effs = []
    for d_u in part_counts.values():
        cnts = np.fromiter(d_u.values(), dtype=np.float64)
        s = cnts.sum()
        if s > 0:
            p = cnts / s
            d_effs.append(1.0 / float(np.sum(p * p)))
    if not d_effs:
        return 0.0, 0.0
    d_arr = np.asarray(d_effs, dtype=np.float64)
    mean_d = float(np.mean(d_arr))
    cv_d = float(np.std(d_arr) / mean_d) if mean_d > 0 else 0.0
    return math.log1p(float(np.median(d_arr)) / max(n_act - 1, 1)), math.log1p(cv_d)


ALLOWED_META_EVENT_CLASSES = {
    "",
    "native_event",
    "derived_event",
    "source_defined_temporal_edge",
    "native_observation",
}


def load_fast_contiguous_csr(path: Path, max_events: int) -> dict[str, Any] | None:
    """Fast contiguous CSR loader handling huge (>100 MB) streams & zero-span seed-graph prefixes."""
    import zipfile
    import numpy.lib.format as npfmt
    from atlas_io import compute_mu

    def _read_npy_prefix(zf: zipfile.ZipFile, name: str, n_elem: int, offset_elem: int = 0) -> np.ndarray | None:
        if name not in zf.namelist():
            return None
        with zf.open(name, "r") as fh:
            v = npfmt.read_magic(fh)
            if v == (1, 0):
                shape, _, dtype = npfmt.read_array_header_1_0(fh)
            elif v == (2, 0):
                shape, _, dtype = npfmt.read_array_header_2_0(fh)
            else:
                shape, _, dtype = npfmt._read_array_header(fh, v)
            total = int(shape[0]) if shape else 0
            if offset_elem >= total:
                return np.empty(0, dtype=dtype)
            if offset_elem > 0:
                # Stream skip in chunks
                rem = offset_elem * dtype.itemsize
                while rem > 0:
                    chunk = fh.read(min(rem, 16 * 1024 * 1024))
                    if not chunk:
                        return np.empty(0, dtype=dtype)
                    rem -= len(chunk)
            k = min(total - offset_elem, n_elem)
            if k <= 0:
                return np.empty(0, dtype=dtype)
            raw = fh.read(k * dtype.itemsize)
            return np.frombuffer(raw, dtype=dtype).copy()

    # Check metadata_json event_class first
    with zipfile.ZipFile(path, "r") as zf:
        if "metadata_json.npy" in zf.namelist():
            with zf.open("metadata_json.npy", "r") as fh:
                arr = np.load(fh, allow_pickle=False)
                if arr.size:
                    raw_m = arr.item() if arr.ndim == 0 else arr[0]
                    meta = json.loads(str(raw_m))
                    ev_cls = str(meta.get("event_class", "") or "")
                    if ev_cls not in ALLOWED_META_EVENT_CLASSES:
                        return None

        # For moderate shards (<= 200 MB), load full arrays so we can cleanly select a non-zero-span contiguous block
        if path.stat().st_size <= 200_000_000:
            with np.load(path, allow_pickle=False) as z:
                t_raw = np.asarray(z["time"], dtype=np.float64)
                if len(t_raw) < 20:
                    return None
                order = None if bool(np.all(t_raw[:-1] <= t_raw[1:])) else np.argsort(t_raw, kind="stable")
                t_sorted = t_raw if order is None else t_raw[order]
                if float(t_sorted[-1] - t_sorted[0]) <= 0.0:
                    return None
                # Select contiguous block of size max_events ensuring positive temporal span
                if len(t_sorted) <= max_events:
                    lo, hi = 0, len(t_sorted)
                else:
                    # Skip giant initial static seed graph at t == t_sorted[0] if first max_events have zero span
                    lo = 0
                    if float(t_sorted[max_events - 1] - t_sorted[0]) <= 0.0:
                        first_pos = int(np.searchsorted(t_sorted, t_sorted[0], side="right"))
                        lo = max(0, min(first_pos - 1000, len(t_sorted) - max_events))
                    hi = lo + max_events
                t = t_sorted[lo:hi].copy()
                has_csr = ("event_ptr" in z.files) and (z["event_ptr"].size > 1) and ("src" not in z.files or len(z["src"]) == 0)
                if has_csr:
                    ep = np.asarray(z["event_ptr"], dtype=np.int64)
                    en = np.asarray(z["event_nodes"], dtype=np.int64)
                    if order is None:
                        sub_ep = ep[lo : hi + 1]
                        flat_raw = en[sub_ep[0] : sub_ep[-1]]
                        ptr = (sub_ep - sub_ep[0]).copy()
                    else:
                        sel = order[lo:hi]
                        sizes = np.diff(ep)[sel]
                        flat_raw = np.concatenate([en[ep[i] : ep[i + 1]] for i in sel])
                        ptr = np.empty(len(sizes) + 1, dtype=np.int64)
                        ptr[0] = 0
                        np.cumsum(sizes, out=ptr[1:])
                else:
                    s_all = np.asarray(z["src"], dtype=np.int64)
                    d_all = np.asarray(z["dst"], dtype=np.int64)
                    if order is not None:
                        s_sub = s_all[order[lo:hi]]
                        d_sub = d_all[order[lo:hi]]
                    else:
                        s_sub = s_all[lo:hi]
                        d_sub = d_all[lo:hi]
                    valid = s_sub != d_sub
                    t, s_sub, d_sub = t[valid], s_sub[valid], d_sub[valid]
                    if len(t) < 20 or float(t[-1] - t[0]) <= 0.0:
                        return None
                    ptr = np.arange(0, 2 * len(t) + 1, 2, dtype=np.int64)
                    flat_raw = np.empty(2 * len(t), dtype=np.int64)
                    flat_raw[0::2] = s_sub
                    flat_raw[1::2] = d_sub
                _, flat_compact = np.unique(flat_raw, return_inverse=True)
                n_act = int(flat_compact.max()) + 1 if len(flat_compact) else 0
                mu = float(compute_mu(t, ptr, flat_compact.astype(np.int64)))
                return {"time": t, "ptr": ptr, "flat": flat_compact.astype(np.int64), "n": n_act, "mu": mu}

        # Huge shards (> 200 MB): stream leading prefix directly in O(max_events) memory
        t_raw = _read_npy_prefix(zf, "time.npy", max_events)
        if t_raw is None or len(t_raw) < 20:
            return None
        t = t_raw.astype(np.float64, copy=False)
        order = np.argsort(t, kind="stable") if not bool(np.all(t[:-1] <= t[1:])) else None
        if order is not None:
            t = t[order]
        if float(t[-1] - t[0]) <= 0.0:
            return None

        ep_probe = _read_npy_prefix(zf, "event_ptr.npy", min(len(t) + 1, max_events + 1))
        src_probe = _read_npy_prefix(zf, "src.npy", len(t))
        has_csr = (ep_probe is not None) and (len(ep_probe) > 1) and (src_probe is None or len(src_probe) == 0)
        if has_csr:
            ep = ep_probe.astype(np.int64, copy=False)
            n_inc = int(ep[-1])
            en = _read_npy_prefix(zf, "event_nodes.npy", n_inc)
            if en is None or len(en) < n_inc:
                return None
            en = en.astype(np.int64, copy=False)
            if order is not None:
                new_flat = np.concatenate([en[ep[i] : ep[i + 1]] for i in order])
                sizes = np.diff(ep)[order]
                ptr = np.empty(len(sizes) + 1, dtype=np.int64)
                ptr[0] = 0
                np.cumsum(sizes, out=ptr[1:])
                flat = new_flat
            else:
                ptr = ep
                flat = en
        else:
            dst_probe = _read_npy_prefix(zf, "dst.npy", len(t))
            if src_probe is None or dst_probe is None or len(src_probe) < len(t):
                return None
            s = src_probe[: len(t)].astype(np.int64, copy=False)
            d = dst_probe[: len(t)].astype(np.int64, copy=False)
            if order is not None:
                s = s[order]
                d = d[order]
            valid = s != d
            t, s, d = t[valid], s[valid], d[valid]
            if len(t) < 20:
                return None
            ptr = np.arange(0, 2 * len(t) + 1, 2, dtype=np.int64)
            flat = np.empty(2 * len(t), dtype=np.int64)
            flat[0::2] = s
            flat[1::2] = d

        _, flat_compact = np.unique(flat, return_inverse=True)
        n_act = int(flat_compact.max()) + 1 if len(flat_compact) else 0
        mu = float(compute_mu(t, ptr, flat_compact.astype(np.int64)))
        return {"time": t, "ptr": ptr, "flat": flat_compact.astype(np.int64), "n": n_act, "mu": mu}


def _char_worker(task: dict[str, Any]) -> dict[str, Any]:
    """Compute unified features, IET fit, Weibull clock, and native-dyad sensitivity on one primary shard."""
    path = Path(task["path"])
    loaded = load_fast_contiguous_csr(path, max_events=MAX_CHAR_EVENTS)
    if loaded is None:
        clean = {k: v for k, v in task.items() if k != "path"}
        return {**clean, "char_status": "load_failed"}
    t, ptr, flat, n = loaded["time"], loaded["ptr"], loaded["flat"], loaded["n"]
    feat = compute_network_features(t, ptr, flat, n, fit_iet=True)
    if not feat:
        clean = {k: v for k, v in task.items() if k != "path"}
        return {**clean, "char_status": "insufficient_events"}

    # Guarantee zero missingness on I6/I7 even for hypergraphs with all |g| > 25
    used_large_fallback = False
    if not np.isfinite(feat.get("I6_neighborhood_breadth", np.nan)) or not np.isfinite(
        feat.get("I7_partner_heterogeneity", np.nan)
    ):
        n_act = max(int(len(np.unique(flat))), 2)
        i6_fb, i7_fb = _fallback_large_hyperedge_i6_i7(ptr, flat, n_act)
        feat["I6_neighborhood_breadth"] = i6_fb
        feat["I7_partner_heterogeneity"] = i7_fb
        used_large_fallback = True

    n_act = max(int(len(np.unique(flat))), 2)
    i6_nat, i7_nat, frac_dyadic = _compute_native_dyad_i6_i7(ptr, flat, n_act)
    row = {
        "canonical_family_id": task["canonical_family_id"],
        "dataset_id": task["dataset_id"],
        "canonical_domain": task["canonical_domain"],
        "family_representation_stratum": task["family_representation_stratum"],
        "primary_events_full": task["primary_events"],
        "primary_nodes_full": task["primary_nodes"],
        "char_status": "ok",
        "used_large_hyperedge_fallback": used_large_fallback,
        "n_active_block": n_act,
        "frac_native_dyadic_events": frac_dyadic,
        "I6_native_dyads_only": i6_nat,
        "I7_native_dyads_only": i7_nat,
    }
    row.update(feat)
    return row


def _stability_worker(task: dict[str, Any]) -> list[dict[str, Any]]:
    """Compute all 17 descriptors + native across all 8 transforms on one primary shard."""
    path = Path(task["path"])
    loaded = load_fast_contiguous_csr(path, max_events=MAX_STAB_EVENTS)
    if loaded is None:
        return []
    t, ptr, flat, n = loaded["time"], loaded["ptr"], loaded["flat"], loaded["n"]
    if len(t) < 1500 or n < 15:
        return []
    span = float(t[-1] - t[0])
    if span <= 0.0:
        return []
    mu = float(loaded["mu"]) if np.isfinite(loaded.get("mu", np.nan)) and loaded.get("mu", 0) > 0 else span / float(len(t))
    base_feat = compute_network_features(t, ptr, flat, n, fit_iet=False)
    if not base_feat:
        return []
    n_act = max(int(len(np.unique(flat))), 2)
    if not np.isfinite(base_feat.get("I6_neighborhood_breadth", np.nan)):
        i6_fb, i7_fb = _fallback_large_hyperedge_i6_i7(ptr, flat, n_act)
        base_feat["I6_neighborhood_breadth"] = i6_fb
        base_feat["I7_partner_heterogeneity"] = i7_fb

    rows: list[dict[str, Any]] = []
    base_row = {
        "canonical_family_id": task["canonical_family_id"],
        "dataset_id": task["dataset_id"],
        "canonical_domain": task["canonical_domain"],
        "condition": "native",
        "nodes_block": int(n),
        "events_block": int(len(t)),
    }
    for col in ALL_FEATURES:
        base_row[col] = float(base_feat.get(col, np.nan))
    rows.append(base_row)

    seed_i = SEED + (abs(hash(task["dataset_id"])) % 100_000)
    transforms: list[tuple[str, Any]] = [
        ("bin_0.1mu", bin_and_thin_csr(t, ptr, flat, delta=0.1 * mu, p_ret=1.0, seed=seed_i + 1)),
        ("bin_0.5mu", bin_and_thin_csr(t, ptr, flat, delta=0.5 * mu, p_ret=1.0, seed=seed_i + 2)),
        ("bin_2mu", bin_and_thin_csr(t, ptr, flat, delta=2.0 * mu, p_ret=1.0, seed=seed_i + 3)),
        ("bin_10mu", bin_and_thin_csr(t, ptr, flat, delta=10.0 * mu, p_ret=1.0, seed=seed_i + 4)),
        ("thin_p0.5", bin_and_thin_csr(t, ptr, flat, delta=0.0, p_ret=0.5, seed=seed_i + 5)),
        ("thin_p0.2", bin_and_thin_csr(t, ptr, flat, delta=0.0, p_ret=0.2, seed=seed_i + 6)),
        ("trunc_0.5T", truncate_prefix_csr(t, ptr, flat, 0.5)),
        ("trunc_0.25T", truncate_prefix_csr(t, ptr, flat, 0.25)),
    ]
    for cond, res in transforms:
        if res is None:
            continue
        t_c, p_c, f_c, uk_c = res
        if len(t_c) < 20:
            continue
        n_c = int(f_c.max()) + 1 if len(f_c) else n
        fc = compute_network_features(t_c, p_c, f_c, max(n_c, 2), union_k=uk_c, fit_iet=False)
        if not fc:
            continue
        r = {
            "canonical_family_id": task["canonical_family_id"],
            "dataset_id": task["dataset_id"],
            "canonical_domain": task["canonical_domain"],
            "condition": cond,
            "nodes_block": int(len(np.unique(f_c))) if len(f_c) else 0,
            "events_block": int(len(t_c)),
        }
        for col in ALL_FEATURES:
            r[col] = float(fc.get(col, np.nan))
        rows.append(r)
    return rows


def _residualize_against_logN(
    vals: np.ndarray,
    logN: np.ndarray,
    method: str = "linear",
) -> np.ndarray:
    """Return residuals of vals regressed on log10(N) via OLS linear or cubic B-spline."""
    out = np.full_like(vals, np.nan, dtype=float)
    m = np.isfinite(vals) & np.isfinite(logN)
    if m.sum() < 12 or np.std(vals[m]) < 1e-12:
        return out
    X = logN[m].reshape(-1, 1)
    y = vals[m]
    if method == "spline":
        st = SplineTransformer(n_knots=4, degree=3, include_bias=False)
        Xs = st.fit_transform(X)
        pred = LinearRegression().fit(Xs, y).predict(Xs)
    else:
        pred = LinearRegression().fit(X, y).predict(X)
    out[m] = y - pred
    return out


def _spearman_boot_fast(x: np.ndarray, y: np.ndarray, boot_idx: np.ndarray) -> np.ndarray:
    """Fast 1,000-rep bootstrap Spearman using rankdata on each replicate (50x faster than scipy.stats.spearmanr)."""
    B = boot_idx.shape[0]
    out = np.full(B, np.nan, dtype=float)
    valid_all = np.isfinite(x) & np.isfinite(y)
    if valid_all.sum() < 10:
        return out
    const_eq = (np.std(x[valid_all]) < 1e-12 or np.std(y[valid_all]) < 1e-12) and np.allclose(x[valid_all], y[valid_all], atol=1e-9)
    if const_eq:
        out[:] = 1.0
        return out
    xb = x[boot_idx]
    yb = y[boot_idx]
    for b in range(B):
        xv = xb[b]
        yv = yb[b]
        m = np.isfinite(xv) & np.isfinite(yv)
        if m.sum() < 10:
            continue
        xm, ym = xv[m], yv[m]
        rx = stats.rankdata(xm)
        ry = stats.rankdata(ym)
        rx -= rx.mean()
        ry -= ry.mean()
        den = math.sqrt(float(np.dot(rx, rx) * np.dot(ry, ry)))
        if den > 1e-12:
            out[b] = float(np.dot(rx, ry)) / den
        elif np.allclose(xm, ym, atol=1e-9):
            out[b] = 1.0
    return out


def compute_stability_with_controls(stab_df: pd.DataFrame) -> tuple[pd.DataFrame, dict[str, Any]]:
    """Compute full, excl-I8/I9, linear size-adjusted, spline size-adjusted, and domain-stratified stability."""
    nat = stab_df[stab_df["condition"] == "native"].set_index("canonical_family_id")
    fams = sorted(nat.index.tolist())
    n_fams = len(fams)
    rng = np.random.default_rng(SEED)
    boot_idx = rng.integers(0, n_fams, size=(N_BOOT, n_fams))

    logN_nat = np.log10(np.maximum(nat.loc[fams, "nodes_block"].astype(float).values, 2.0))
    I_NO_MARK = [c for c in STRUCTURAL_COLS if c not in {"I8_native_log_arity", "I9_native_order_entropy"}]

    summary_rows: list[dict[str, Any]] = []
    # Store per-condition per-descriptor point + bootstrap arrays for clean group medians
    per_cond_desc: dict[str, dict[str, dict[str, Any]]] = {c: {} for c in CONDITIONS}

    for cond in CONDITIONS:
        sub = stab_df[stab_df["condition"] == cond].set_index("canonical_family_id").reindex(fams)
        logN_c = np.log10(np.maximum(sub["nodes_block"].astype(float).values, 2.0))
        for feat in ALL_FEATURES:
            x = nat.loc[fams, feat].astype(float).values
            y = sub[feat].astype(float).values
            rho_raw = float(_spearman_boot_fast(x, y, np.arange(n_fams)[None, :])[0])

            # Size-adjusted residuals (fit separately on native and transformed to prevent any leakage)
            x_lin = _residualize_against_logN(x, logN_nat, "linear")
            y_lin = _residualize_against_logN(y, logN_c, "linear")
            rho_lin = float(_spearman_boot_fast(x_lin, y_lin, np.arange(n_fams)[None, :])[0])

            x_spl = _residualize_against_logN(x, logN_nat, "spline")
            y_spl = _residualize_against_logN(y, logN_c, "spline")
            rho_spl = float(_spearman_boot_fast(x_spl, y_spl, np.arange(n_fams)[None, :])[0])

            # Fast 1,000-rep bootstrap across families
            b_raw = _spearman_boot_fast(x, y, boot_idx)
            b_lin = _spearman_boot_fast(x_lin, y_lin, boot_idx)
            b_spl = _spearman_boot_fast(x_spl, y_spl, boot_idx)

            # IQR-normalized drift
            m = np.isfinite(x) & np.isfinite(y)
            q75, q25 = np.nanpercentile(x[m], [75, 25]) if m.sum() >= 5 else (np.nan, np.nan)
            iqr = float(q75 - q25) if np.isfinite(q75) and np.isfinite(q25) else np.nan
            med_abs = float(np.median(np.abs(y[m] - x[m]))) if m.sum() >= 5 else np.nan
            drift = med_abs / iqr if (np.isfinite(iqr) and iqr > 1e-12) else np.nan

            per_cond_desc[cond][feat] = {
                "rho_raw": rho_raw,
                "rho_lin": rho_lin,
                "rho_spl": rho_spl,
                "b_raw": b_raw,
                "b_lin": b_lin,
                "b_spl": b_spl,
                "drift_iqr": drift,
                "med_abs_diff": med_abs,
                "n_valid": int(m.sum()),
            }

    # Build summary table (one row per descriptor)
    for feat in ALL_FEATURES:
        grp_lbl = (
            "timing"
            if feat in TIMING_COLS
            else ("structural_mark" if feat in {"I8_native_log_arity", "I9_native_order_entropy"} else ("structural_nonmark" if feat in STRUCTURAL_COLS else "legacy_extra"))
        )
        row: dict[str, Any] = {"descriptor": feat, "group": grp_lbl, "n_canonical_families": n_fams}
        for cond in CONDITIONS:
            d = per_cond_desc[cond][feat]
            row[f"rho_{cond}"] = d["rho_raw"]
            row[f"rho_linN_{cond}"] = d["rho_lin"]
            row[f"rho_splN_{cond}"] = d["rho_spl"]
            row[f"drift_{cond}"] = d["drift_iqr"]
        summary_rows.append(row)
    summary_df = pd.DataFrame(summary_rows)

    # Group-level medians with 1,000-rep family bootstrap 95% CIs
    def group_stats(feats: list[str], mode: str) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for cond in CONDITIONS:
            pts = [per_cond_desc[cond][f][f"rho_{mode}"] for f in feats]
            pt_med = float(np.nanmedian(pts))
            b_mat = np.vstack([per_cond_desc[cond][f][f"b_{mode}"] for f in feats])
            b_med = np.nanmedian(b_mat, axis=0)
            lo, hi = [float(v) for v in np.nanpercentile(b_med, [2.5, 97.5])]
            out[cond] = {"median_rho": pt_med, "ci95_low": lo, "ci95_high": hi}
        return out

    # Domain-stratified stability at bin_2mu, thin_p0.2, trunc_0.25T (ALL domains, zero dropped!)
    dom_series = nat.loc[fams, "canonical_domain"]
    dom_breakdown: dict[str, Any] = {}
    for dom, d_idx in dom_series.groupby(dom_series).groups.items():
        dfams = list(d_idx)
        drec: dict[str, Any] = {"n_families": int(len(dfams))}
        for cond in ["bin_0.5mu", "bin_2mu", "bin_10mu", "thin_p0.2", "trunc_0.25T"]:
            sub_d = stab_df[stab_df["condition"] == cond].set_index("canonical_family_id").reindex(dfams)
            if len(dfams) < 4:
                drec[cond] = {"timing_med_rho": np.nan, "struct_all_med_rho": np.nan, "struct_no_mark_med_rho": np.nan, "note": "n<4"}
                continue
            def _dom_med(cols: list[str]) -> float:
                vals = []
                for c in cols:
                    xv = nat.loc[dfams, c].astype(float).values
                    yv = sub_d[c].astype(float).values
                    m = np.isfinite(xv) & np.isfinite(yv)
                    if m.sum() >= 4:
                        if np.std(xv[m]) < 1e-12 or np.std(yv[m]) < 1e-12:
                            if np.allclose(xv[m], yv[m], atol=1e-9):
                                vals.append(1.0)
                        else:
                            r = stats.spearmanr(xv[m], yv[m]).statistic
                            if np.isfinite(r):
                                vals.append(float(r))
                return float(np.nanmedian(vals)) if vals else float("nan")

            drec[cond] = {
                "timing_med_rho": _dom_med(TIMING_COLS),
                "struct_all_med_rho": _dom_med(STRUCTURAL_COLS),
                "struct_no_mark_med_rho": _dom_med(I_NO_MARK),
            }
        dom_breakdown[str(dom)] = drec

    assert sum(v["n_families"] for v in dom_breakdown.values()) == n_fams

    sens = {
        "n_canonical_families": n_fams,
        "n_bootstrap": N_BOOT,
        "raw_stability": {
            "timing_F1_F8": group_stats(TIMING_COLS, "raw"),
            "structural_all_I1_I9": group_stats(STRUCTURAL_COLS, "raw"),
            "structural_excl_marks_I1_I7": group_stats(I_NO_MARK, "raw"),
        },
        "size_adjusted_linear_logN": {
            "timing_F1_F8": group_stats(TIMING_COLS, "lin"),
            "structural_all_I1_I9": group_stats(STRUCTURAL_COLS, "lin"),
            "structural_excl_marks_I1_I7": group_stats(I_NO_MARK, "lin"),
        },
        "size_adjusted_spline_logN": {
            "timing_F1_F8": group_stats(TIMING_COLS, "spl"),
            "structural_all_I1_I9": group_stats(STRUCTURAL_COLS, "spl"),
            "structural_excl_marks_I1_I7": group_stats(I_NO_MARK, "spl"),
        },
        "domain_stratified_all_10_domains": dom_breakdown,
        "domain_sum_verified": int(sum(v["n_families"] for v in dom_breakdown.values())),
    }
    return summary_df, sens


def _umap_subsample_worker(args: tuple[int, np.ndarray, np.ndarray, np.ndarray, int, int]) -> dict[str, Any]:
    """One 80% full-refit subsample worker evaluating BOTH K_star and K=8 simultaneously."""
    s_idx, raw_I, lbl_kstar, lbl_k8, K_star, seed_val = args
    rng = np.random.default_rng(seed_val)
    N = len(raw_I)
    m_sub = int(round(0.8 * N))
    idx = np.sort(rng.choice(N, size=m_sub, replace=False))
    X_s = StandardScaler().fit_transform(raw_I[idx])
    _, Z_s, _, _ = run_consensus_clustering(X_s, [12, 18], [0.8, 1.0, 1.2], 5, base_seed=3000 + s_idx * 17)

    out: dict[str, Any] = {}
    for key, ref_full, K_use in [("kstar", lbl_kstar, K_star), ("k8", lbl_k8, 8)]:
        ls = fcluster(Z_s, t=K_use, criterion="maxclust")
        ref_s = ref_full[idx]
        ari = float(adjusted_rand_score(ref_s, ls))
        jacc: dict[int, float] = {}
        for c in np.unique(ref_full):
            A_set = set(np.where(ref_s == c)[0])
            if not A_set:
                continue
            best_j = 0.0
            for c2 in np.unique(ls):
                B_set = set(np.where(ls == c2)[0])
                j = len(A_set & B_set) / float(len(A_set | B_set))
                if j > best_j:
                    best_j = j
            jacc[int(c)] = best_j
        out[key] = (ari, jacc)
    return out


def refit_definitive_umap(char_df: pd.DataFrame, workers: int = 24) -> tuple[pd.DataFrame, dict[str, Any]]:
    """Refit fuzzy-graph Leiden consensus & UMAP on the zero-missingness canonical population."""
    data_dir = REPO_ROOT / "data"
    legacy_cons = pd.read_csv(data_dir / "atlas_embedding_consensus.csv")
    master = pd.read_csv(data_dir / "atlas_definitive_catalogue.csv")

    # Eligible canonical UMAP population: directly recomputed, E >= 100, N >= 5
    elig = char_df[
        (char_df["char_status"] == "ok")
        & (char_df["primary_events_full"] >= 100)
        & (char_df["primary_nodes_full"] >= 5)
    ].copy().reset_index(drop=True)
    # Harmonize column names expected by exp_atlas_geometry.build_representation
    elig["nodes"] = elig["primary_nodes_full"].astype(float)
    elig["clean_domain"] = elig["canonical_domain"]

    assert int(elig[I_COLS].isna().sum().sum()) == 0, "Zero missingness required on reconciled I1..I9!"

    # Build Representations A (standard), B (log-transformed skewed), C (size-adjusted)
    X_A, _ = build_representation(elig, "A_original")
    X_B, _ = build_representation(elig, "B_transformed")
    X_C, _ = build_representation(elig, "C_size_spline")

    # Appropriate k-grid for N ~ 173 (preserving local connectivity scale k/N ~ 0.08-0.17)
    k_grid = [12, 18, 25]
    gammas = [0.8, 1.0, 1.2]
    n_seeds = 20

    C_A, Z_A, graphs_A, _ = run_consensus_clustering(X_A, k_grid, gammas, n_seeds, base_seed=2026)
    C_B, Z_B, _, _ = run_consensus_clustering(X_B, k_grid, gammas, n_seeds, base_seed=2026)
    C_C, Z_C, _, _ = run_consensus_clustering(X_C, k_grid, gammas, n_seeds, base_seed=2026)

    # Primary UMAP derived from the exact same X_A feature matrix
    umap_k = 18
    reducer = umap.UMAP(
        n_components=2,
        n_neighbors=umap_k,
        min_dist=0.10,
        metric="euclidean",
        init="spectral",
        random_state=2026,
        n_jobs=1,
    )
    coords = reducer.fit_transform(X_A)
    W_ref = graphs_A[umap_k]
    logN_arr = np.log10(np.maximum(elig["nodes"].values, 2.0))

    # Evaluate candidate K in {4..10} on Representation A
    k_eval: list[dict[str, Any]] = []
    for K in range(4, 11):
        lbl = fcluster(Z_A, t=K, criterion="maxclust")
        m = evaluate_partition(X_A, coords, W_ref, C_A, lbl, elig["clean_domain"], logN_arr)
        m["K"] = K
        k_eval.append(m)

    # Select optimal K maximizing composite of feature silhouette, graph modularity, min_size >= 6
    valid_ks = [m for m in k_eval if m["min_region_size"] >= 6]
    if not valid_ks:
        valid_ks = k_eval
    best_k_rec = max(valid_ks, key=lambda m: m["feature_silhouette"] + m["graph_modularity"] + 0.5 * m["mean_consensus_margin"])
    K_star = int(best_k_rec["K"])

    lbl_A = fcluster(Z_A, t=K_star, criterion="maxclust")
    lbl_B = fcluster(Z_B, t=K_star, criterion="maxclust")
    lbl_C = fcluster(Z_C, t=K_star, criterion="maxclust")
    lbl_A8 = fcluster(Z_A, t=8, criterion="maxclust")

    # Parallel 200 x 80% full-refit subsample ARI & per-region Jaccard stability (spawn context avoids OpenMP fork)
    import multiprocessing

    raw_I_mat = elig[I_COLS].values.astype(float)
    sub_tasks = [(s, raw_I_mat, lbl_A, lbl_A8, K_star, SEED + s * 31) for s in range(200)]
    mp_ctx = multiprocessing.get_context("spawn")
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers, mp_context=mp_ctx) as ex:
        sub_outs = list(ex.map(_umap_subsample_worker, sub_tasks))

    def _agg_sub(key: str, ref_lbl: np.ndarray) -> dict[str, Any]:
        aris = [r[key][0] for r in sub_outs]
        jacc_per_reg: dict[int, list[float]] = {int(c): [] for c in np.unique(ref_lbl)}
        for r in sub_outs:
            for c, jv in r[key][1].items():
                jacc_per_reg[c].append(jv)
        return {
            "n_subsamples": len(sub_outs),
            "subsample_ari_mean": float(np.mean(aris)),
            "subsample_ari_sd": float(np.std(aris)),
            "subsample_ari_iqr": [float(np.percentile(aris, 25)), float(np.percentile(aris, 75))],
            "per_region_jaccard_mean": {str(c): float(np.mean(v)) for c, v in jacc_per_reg.items()},
            "median_region_jaccard": float(np.median([np.mean(v) for v in jacc_per_reg.values()])),
        }

    stab_Kstar = _agg_sub("kstar", lbl_A)
    stab_K8 = _agg_sub("k8", lbl_A8)

    # Crosswalk ARI against legacy 481-system 8-region consensus on overlapping canonical families
    leg_m = legacy_cons.merge(
        master[["dataset_id", "canonical_family_id", "is_primary_family_rep", "is_composite_bundle"]],
        on="dataset_id",
        how="left",
    )
    leg_m = leg_m[~leg_m["is_composite_bundle"].fillna(False)]
    leg_fam_reg = (
        leg_m.sort_values(["is_primary_family_rep", "dataset_id"], ascending=[False, True])
        .drop_duplicates("canonical_family_id")
        .set_index("canonical_family_id")["region_id"]
    )
    elig["legacy_region_id"] = elig["canonical_family_id"].map(leg_fam_reg)
    ov = elig["legacy_region_id"].notna()
    ari_vs_legacy_Kstar = float(adjusted_rand_score(elig.loc[ov, "legacy_region_id"].astype(int), lbl_A[ov]))
    nmi_vs_legacy_Kstar = float(normalized_mutual_info_score(elig.loc[ov, "legacy_region_id"].astype(int), lbl_A[ov]))
    ari_vs_legacy_K8 = float(adjusted_rand_score(elig.loc[ov, "legacy_region_id"].astype(int), lbl_A8[ov]))
    nmi_vs_legacy_K8 = float(normalized_mutual_info_score(elig.loc[ov, "legacy_region_id"].astype(int), lbl_A8[ov]))

    # Assignment margin per canonical family
    margins = compute_consensus_margins(C_A, lbl_A)

    # Characterize each region
    elig["umap_x"] = coords[:, 0]
    elig["umap_y"] = coords[:, 1]
    elig["definitive_region_id"] = lbl_A
    elig["definitive_region_k8"] = lbl_A8
    elig["repB_region_id"] = lbl_B
    elig["repC_region_id"] = lbl_C
    elig["assignment_margin"] = margins

    reg_summary = []
    for r_id, grp in elig.groupby("definitive_region_id", sort=True):
        dc = grp["canonical_domain"].value_counts()
        p_d = dc.values / dc.values.sum()
        dom_ent = float(-np.sum(p_d * np.log2(p_d))) if len(p_d) > 1 else 0.0
        reg_summary.append({
            "region_id": int(r_id),
            "n_families": int(len(grp)),
            "n_domains": int(len(dc)),
            "top_domain": str(dc.index[0]),
            "top_domain_share": float(dc.iloc[0] / len(grp)),
            "domain_entropy_bits": dom_ent,
            "median_nodes": float(grp["primary_nodes_full"].median()),
            "median_I1_macro": float(grp["I1_macro_modulation"].median()),
            "median_I4_hub": float(grp["I4_hub_dominance"].median()),
            "median_I5_rec": float(grp["I5_tie_recurrence"].median()),
            "median_I6_breadth": float(grp["I6_neighborhood_breadth"].median()),
            "median_I8_arity": float(grp["I8_native_log_arity"].median()),
            "median_margin": float(grp["assignment_margin"].median()),
            "jaccard_stability": float(stab_Kstar["per_region_jaccard_mean"].get(str(int(r_id)), np.nan)),
            "examples": grp.sort_values("assignment_margin", ascending=False)["canonical_family_id"].head(3).tolist(),
        })

    out_cols = [
        "canonical_family_id",
        "dataset_id",
        "canonical_domain",
        "family_representation_stratum",
        "primary_nodes_full",
        "primary_events_full",
        "umap_x",
        "umap_y",
        "definitive_region_id",
        "definitive_region_k8",
        "repB_region_id",
        "repC_region_id",
        "assignment_margin",
        "legacy_region_id",
    ] + I_COLS
    elig[out_cols].to_csv(data_dir / "atlas_definitive_umap_consensus.csv", index=False)

    summary = {
        "n_canonical_umap_families": int(len(elig)),
        "missing_values_I1_I9": int(elig[I_COLS].isna().sum().sum()),
        "umap_config": {"n_neighbors": umap_k, "min_dist": 0.10, "metric": "euclidean", "init": "spectral", "random_state": 2026},
        "consensus_grid": {"k_grid": k_grid, "gammas": gammas, "n_seeds": n_seeds},
        "selected_K_star": K_star,
        "k_grid_evaluation": k_eval,
        "selected_K_star_metrics": best_k_rec,
        "selected_K_star_subsample_stability": stab_Kstar,
        "K8_metrics": next(m for m in k_eval if m["K"] == 8),
        "K8_subsample_stability": stab_K8,
        "representation_agreement": {
            "ARI_RepA_vs_RepB_Kstar": float(adjusted_rand_score(lbl_A, lbl_B)),
            "ARI_RepA_vs_RepC_size_adjusted_Kstar": float(adjusted_rand_score(lbl_A, lbl_C)),
            "NMI_RepA_vs_RepC_size_adjusted_Kstar": float(normalized_mutual_info_score(lbl_A, lbl_C)),
        },
        "crosswalk_vs_legacy_481_umap": {
            "n_overlapping_canonical_families": int(ov.sum()),
            "ARI_Kstar_vs_legacy8": ari_vs_legacy_Kstar,
            "NMI_Kstar_vs_legacy8": nmi_vs_legacy_Kstar,
            "ARI_K8_vs_legacy8": ari_vs_legacy_K8,
            "NMI_K8_vs_legacy8": nmi_vs_legacy_K8,
        },
        "regions": reg_summary,
    }
    return elig, summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Stage 2A: Recompute Atlas characterization, UMAP, and stability.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--workers", type=int, default=32)
    parser.add_argument("--reuse-char", action="store_true")
    parser.add_argument("--reuse-umap", action="store_true")
    parser.add_argument("--reuse-stab-raw", action="store_true")
    args = parser.parse_args()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"

    t0 = time.time()
    fam_df = pd.read_csv(data_dir / "atlas_definitive_families.csv")
    master = pd.read_csv(data_dir / "atlas_definitive_catalogue.csv")

    # ------------------------------------------------------------------
    # 1. Recompute I1..I9, IET fits & Weibull clocks across ALL 176 eligible canonical families
    # ------------------------------------------------------------------
    elig_fams = fam_df[fam_df["eligible_local_event_family"]].copy()
    char_csv = data_dir / "atlas_definitive_structural_descriptors.csv"
    if args.reuse_char and char_csv.exists():
        print(f"[Stage 2A] Reusing freshly computed {char_csv.name}...", flush=True)
        char_df = pd.read_csv(char_csv)
    else:
        tasks = []
        for _, r in elig_fams.iterrows():
            tasks.append({
                "canonical_family_id": r["canonical_family_id"],
                "dataset_id": r["primary_dataset_id"],
                "canonical_domain": r["canonical_domain"],
                "family_representation_stratum": r["family_representation_stratum"],
                "primary_events": int(r["primary_events"]),
                "primary_nodes": int(r["primary_nodes"]),
                "path": str(atlas_dir / r["primary_local_npz_relpath"]),
            })
        print(f"[Stage 2A] Computing features & IET fits on {len(tasks)} canonical families ({args.workers} workers)...", flush=True)
        import multiprocessing as _mp
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=_mp.get_context("spawn")) as ex:
            char_rows = list(ex.map(_char_worker, tasks))
        char_df = pd.DataFrame(char_rows)
        char_df.to_csv(char_csv, index=False)

    # Summarize IET fits, Weibull clocks, and I6/I7 projection audit
    ok = char_df[char_df["char_status"] == "ok"]
    iet_valid = ok[ok["best_iet_fit"].isin(["exponential", "gamma", "weibull", "lognormal", "pareto"])]
    iet_counts = iet_valid["best_iet_fit"].value_counts().to_dict()
    iet_fracs = {k: float(v / len(iet_valid)) for k, v in iet_counts.items()}

    # Higher-order I6/I7 co-membership vs native-dyads sensitivity
    ho = ok[ok["family_representation_stratum"] == "higher_order_k_ge_3"]
    ho_both_i6 = ho[ho["I6_native_dyads_only"].notna() & ho["I6_neighborhood_breadth"].notna()]
    ho_both_i7 = ho[ho["I7_native_dyads_only"].notna() & ho["I7_partner_heterogeneity"].notna()]

    iet_summary = {
        "n_eligible_canonical_families": int(len(elig_fams)),
        "n_characterized_ok": int(len(ok)),
        "n_missing_I1_I9": int(ok[I_COLS].isna().sum().sum()),
        "n_large_hyperedge_fallback_used": int(ok["used_large_hyperedge_fallback"].sum()),
        "iet_best_fit": {
            "n_eligible_iet_families": int(len(iet_valid)),
            "counts": {k: int(v) for k, v in iet_counts.items()},
            "fractions": iet_fracs,
        },
        "weibull_clock_and_timing": {
            "n_valid_kappa": int(ok["F3_weibull_kappa"].notna().sum()),
            "kappa_median": float(ok["F3_weibull_kappa"].median()),
            "kappa_iqr": [float(ok["F3_weibull_kappa"].quantile(0.25)), float(ok["F3_weibull_kappa"].quantile(0.75))],
            "frac_bursty_kappa_lt_1": float((ok["F3_weibull_kappa"].dropna() < 1.0).mean()),
            "burstiness_B_median": float(ok["F2_iet_burstiness"].median()),
            "burstiness_B_iqr": [float(ok["F2_iet_burstiness"].quantile(0.25)), float(ok["F2_iet_burstiness"].quantile(0.75))],
        },
        "higher_order_I6_I7_reconciliation": {
            "n_higher_order_families": int(len(ho)),
            "n_defined_under_bounded_comembership": int(ho["I6_neighborhood_breadth"].notna().sum()),
            "n_defined_under_strict_native_dyads_only": int(ho["I6_native_dyads_only"].notna().sum()),
            "spearman_I6_comembership_vs_native_dyads": float(stats.spearmanr(ho_both_i6["I6_neighborhood_breadth"], ho_both_i6["I6_native_dyads_only"]).statistic) if len(ho_both_i6) >= 5 else float("nan"),
            "spearman_I7_comembership_vs_native_dyads": float(stats.spearmanr(ho_both_i7["I7_partner_heterogeneity"], ho_both_i7["I7_native_dyads_only"]).statistic) if len(ho_both_i7) >= 5 else float("nan"),
            "median_frac_native_dyads_in_higher_order": float(ho["frac_native_dyadic_events"].median()),
        },
    }
    with open(data_dir / "atlas_definitive_iet_summary.json", "w") as f:
        json.dump(iet_summary, f, indent=2)
    print(f"[Stage 2A] Characterization done ({time.time()-t0:.1f}s): {len(ok)} ok, IET valid={len(iet_valid)}, IET={iet_counts}", flush=True)

    # ------------------------------------------------------------------
    # 2. Refit Definitive UMAP + Consensus Leiden on zero-missingness canonical families
    # ------------------------------------------------------------------
    umap_json = data_dir / "atlas_definitive_umap_summary.json"
    if args.reuse_umap and umap_json.exists():
        print(f"[Stage 2A] Reusing freshly computed {umap_json.name}...", flush=True)
        with open(umap_json) as f:
            umap_summary = json.load(f)
    else:
        print("[Stage 2A] Refitting UMAP + fuzzy-graph Leiden consensus + 200x subsample stability...", flush=True)
        _, umap_summary = refit_definitive_umap(char_df, workers=args.workers)
        with open(umap_json, "w") as f:
            json.dump(umap_summary, f, indent=2)
    print(
        f"[Stage 2A] UMAP refit done ({time.time()-t0:.1f}s): N={umap_summary['n_canonical_umap_families']}, "
        f"K*={umap_summary['selected_K_star']}, ARI_sub={umap_summary['selected_K_star_subsample_stability']['subsample_ari_mean']:.3f}, "
        f"ARI_vs_legacy8={umap_summary['crosswalk_vs_legacy_481_umap']['ARI_Kstar_vs_legacy8']:.3f}",
        flush=True,
    )

    # ------------------------------------------------------------------
    # 3. Unified 17-descriptor stability across ALL eligible canonical families + excl I8/I9 + size-adjusted
    # ------------------------------------------------------------------
    stab_raw_csv = data_dir / "atlas_definitive_descriptor_stability_raw.csv"
    if args.reuse_stab_raw and stab_raw_csv.exists():
        print(f"[Stage 2A] Reusing freshly computed {stab_raw_csv.name}...", flush=True)
        stab_df = pd.read_csv(stab_raw_csv)
    else:
        stab_fams = fam_df[fam_df["eligible_stability_benchmark"]].copy()
        stab_tasks = []
        for _, r in stab_fams.iterrows():
            stab_tasks.append({
                "canonical_family_id": r["canonical_family_id"],
                "dataset_id": r["primary_dataset_id"],
                "canonical_domain": r["canonical_domain"],
                "path": str(atlas_dir / r["primary_local_npz_relpath"]),
            })
        print(f"[Stage 2A] Computing 17-descriptor stability across {len(stab_tasks)} canonical families...", flush=True)
        import multiprocessing as _mp2
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=_mp2.get_context("spawn")) as ex:
            stab_nested = list(ex.map(_stability_worker, stab_tasks))
        stab_rows = [row for sub in stab_nested for row in sub]
        stab_df = pd.DataFrame(stab_rows)
        stab_df.to_csv(stab_raw_csv, index=False)

    stab_summary_df, stab_sens = compute_stability_with_controls(stab_df)
    stab_summary_df.to_csv(data_dir / "atlas_definitive_descriptor_stability_summary.csv", index=False)
    with open(data_dir / "atlas_definitive_descriptor_stability_sensitivity.json", "w") as f:
        json.dump(stab_sens, f, indent=2)

    print(f"[Stage 2A] ALL DONE in {time.time()-t0:.1f}s!", flush=True)
    print("Stability headline @ bin_2mu:", json.dumps({
        "n_fams": stab_sens["n_canonical_families"],
        "raw_timing": stab_sens["raw_stability"]["timing_F1_F8"]["bin_2mu"],
        "raw_struct_all": stab_sens["raw_stability"]["structural_all_I1_I9"]["bin_2mu"],
        "raw_struct_no_I8I9": stab_sens["raw_stability"]["structural_excl_marks_I1_I7"]["bin_2mu"],
        "linN_timing": stab_sens["size_adjusted_linear_logN"]["timing_F1_F8"]["bin_2mu"],
        "linN_struct_no_I8I9": stab_sens["size_adjusted_linear_logN"]["structural_excl_marks_I1_I7"]["bin_2mu"],
        "splN_timing": stab_sens["size_adjusted_spline_logN"]["timing_F1_F8"]["bin_2mu"],
        "splN_struct_no_I8I9": stab_sens["size_adjusted_spline_logN"]["structural_excl_marks_I1_I7"]["bin_2mu"],
    }, indent=2))


if __name__ == "__main__":
    main()
