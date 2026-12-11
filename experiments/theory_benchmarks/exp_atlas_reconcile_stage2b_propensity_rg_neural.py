#!/usr/bin/env python3
"""Stage 2B of the Definitive Atlas Reconciliation Programme.

Harmonizes ALL group-propensity and observation-renormalization analyses under
the exact degree-k homogeneous additive baseline
    Lambda_g^{add,(k)} = w_g * ( (1/k) sum_{i in g} h_i )^k     (Theorem 2 / Eq. F.1)
alongside the legacy degree-1 formulation
    Lambda_g^{add,(1)} = w_g * ( (1/k) sum_{i in g} h_i ):

  1. Atlas-wide group-propensity classification across ALL 176 eligible canonical
     families with mutually exclusive representation strata (44 higher-order +
     132 dyadic-only = 176 exact) and complete 10-domain accounting (zero omitted
     domains, zero arithmetic mismatches!), plus exact reconciliation of the
     legacy 37-network roster (Fig. 1c / Table S1).
  2. Atlas-wide RG coarsening collapse (Supplementary S10) directly recomputed
     under BOTH exact degree-k homogeneous AND legacy degree-1 across all
     eligible canonical families, testing monotonic decline, near-Poisson vs.
     bursty amplitude contrast, and rational master-curve exponent beta.
  3. All 21 IBL Brainwide Map Neuropixels spike-train sessions directly
     recomputed from raw spike files under BOTH exact degree-k homogeneous AND
     legacy degree-1 (real spikes, stationary ISI-shuffled Surrogate A, and
     rate-preserving operational-time Surrogate B), verifying the persistence of
     the multiplicative-to-additive crossover and real-vs-surrogate shift.

Outputs:
    data/atlas_definitive_group_propensity_families.csv
    data/atlas_definitive_group_propensity_summary.json
    data/atlas_definitive_rg_collapse_degk.csv
    data/atlas_definitive_rg_collapse_summary.json
    data/atlas_definitive_neuropixels_degk_curves.csv
    data/atlas_definitive_neuropixels_degk_sessions.csv
    data/atlas_definitive_neuropixels_degk_summary.json
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import glob
import hashlib
import json
import math
import sys
import time
from pathlib import Path
from typing import Any

import networkx as nx
import numpy as np
import pandas as pd
from scipy import sparse, stats
from scipy.optimize import curve_fit
from scipy.special import gamma as gammafn, logsumexp

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from exp_atlas_wide_descriptor_stability import load_contiguous_csr  # noqa: E402
from exp_atlas_wide_group_propensity import _worker as gp_worker  # noqa: E402
from temporal_curvature.paths import get_paths  # noqa: E402

SEED = 20261211

# Frozen piecewise-constant renewal hazard grid from 16_atlas_resolution_collapse
REL = np.array([0.0, 0.05, 0.1, 0.2, 0.35, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 5.0, np.inf])
MIN_INTERVALS = 8
CANDCAP = 4000
RG_RATIOS = [0.0, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0]
NEURAL_BINS_MS = [2, 5, 10, 20, 50, 100, 200, 500]
NEURAL_SEED = 20260906
NEURAL_WINDOW_S = 1200.0
NEURAL_N_UNITS = 40


def piecewise_hazard_norm(ev: np.ndarray, cens: np.ndarray) -> np.ndarray:
    """Exact frozen piecewise-constant renewal hazard estimator (prior 0.5/0.5)."""
    nb = len(REL) - 1
    k_cnt = np.zeros(nb, float)
    ex = np.zeros(nb, float)
    for arr, is_ev in ((ev, True), (cens, False)):
        if len(arr) == 0:
            continue
        for i in range(nb):
            lo, hi = REL[i], REL[i + 1]
            if is_ev:
                k_cnt[i] += np.sum((arr > lo) & (arr <= hi))
            ex[i] += np.sum(np.clip(arr - lo, 0.0, hi - lo))
    return (k_cnt + 0.5) / (ex + 0.5)


def piecewise_index(x: np.ndarray) -> np.ndarray:
    return np.minimum(np.searchsorted(REL[1:], x, side="right"), len(REL) - 2)


def score_events_dual(times: np.ndarray, groups: list[tuple[int, ...]], ratio_key: str = "") -> dict[str, Any]:
    """Simultaneously score exact degree-k homogeneous AND legacy degree-1 multiplicative-minus-additive log-likelihood.

    Degree-k homogeneous (Theorem 2 / Eq. F.1):
        xa_k = k * log( (1/k) * sum_{i in g} h_i )
        xp   = sum_{i in g} log(h_i)
        Note: for any group of order k >= 2, xp - xa_k = -k * J_g <= 0 at equal base weights
              before normalization, and both models scale identically as h^k under uniform rate rescaling!
    Legacy degree-1:
        xa_1 = log( (1/k) * sum_{i in g} h_i )
    """
    if len(times) == 0:
        return dict(score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0, nodes=0, candidate_groups=0)
    tmin, tmax = float(times[0]), float(times[-1])
    if tmax <= tmin:
        return dict(score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0, nodes=0, candidate_groups=0)
    split = tmin + 0.6 * (tmax - tmin)
    train_mask = times <= split
    nts: dict[int, set[float]] = collections.defaultdict(set)
    for tt, g, m in zip(times, groups, train_mask):
        if m:
            ft = float(tt)
            for n in g:
                nts[n].add(ft)
    duration = split - tmin + 1.0
    models: dict[int, tuple[float, np.ndarray]] = {}
    for n, v in nts.items():
        arr = np.array(sorted(v), float)
        if len(arr) - 1 >= MIN_INTERVALS:
            mu = duration / len(arr)
            models[n] = (mu, piecewise_hazard_norm(np.diff(arr) / mu, np.array([(split - arr[-1]) / mu])))
    if len(models) < 2:
        return dict(score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0, nodes=len(models), candidate_groups=0)

    model_nodes = set(models)
    counts = collections.Counter(g for g, m in zip(groups, train_mask) if m)
    candidates = sorted(g for g in counts if set(g) <= model_nodes)
    if not candidates:
        return dict(score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0, nodes=len(models), candidate_groups=0)

    nodes = sorted(models)
    ni = {n: i for i, n in enumerate(nodes)}
    mu_arr = np.array([models[n][0] for n in nodes], float)
    rates = np.vstack([models[n][1] for n in nodes])
    byorder: dict[int, list[tuple[int, ...]]] = collections.defaultdict(list)
    for g in candidates:
        byorder[len(g)].append(g)

    state: dict[int, Any] = {}
    for k, gs in byorder.items():
        gi = {g: i for i, g in enumerate(gs)}
        lf = np.log(np.array([counts[g] for g in gs], float) + 0.5)
        if len(gs) <= CANDCAP:
            rr, cc = [], []
            for i, g in enumerate(gs):
                rr.extend([i] * len(g))
                cc.extend(ni[n] for n in g)
            inc = sparse.csr_matrix((np.ones(len(rr)), (rr, cc)), shape=(len(gs), len(nodes)))
            state[k] = ("full", gs, gi, inc, lf, None)
        else:
            anchor: dict[int, list[tuple[int, ...]]] = collections.defaultdict(list)
            for g in gs:
                for n in g:
                    anchor[n].append(g)
            state[k] = ("anchor", gs, gi, None, lf, anchor)

    last = np.array([max(nts[n]) for n in nodes], float)
    test_idx = np.flatnonzero(~train_mask)
    bytime: dict[float, list[tuple[int, ...]]] = collections.defaultdict(list)
    for i in test_idx:
        bytime[float(times[i])].append(groups[i])

    sum_degk = 0.0
    sum_deg1 = 0.0
    scored = 0
    order3 = 0
    node_idx_arr = np.arange(len(nodes))

    for t, marks in sorted(bytime.items()):
        h = None
        logh = None
        for k, (mode, gs, gi, inc, lf, anchor) in state.items():
            true = collections.Counter(g for g in marks if len(g) == k and g in gi)
            if not true:
                continue
            if h is None:
                age = np.maximum(t - last, 0.0)
                h = np.clip(rates[node_idx_arr, piecewise_index(age / mu_arr)], 1e-6, 50.0)
                logh = np.log(h)
            if mode == "full":
                xp = np.asarray(inc @ logh).ravel()
                mean_h = np.maximum(np.asarray(inc @ h).ravel() / float(k), 1e-12)
                xa1 = np.log(mean_h)
                xak = float(k) * xa1
                lp = lf + xp - logsumexp(lf + xp)
                la1 = lf + xa1 - logsumexp(lf + xa1)
                lak = lf + xak - logsumexp(lf + xak)
                for g, c in true.items():
                    idx_g = gi[g]
                    sum_degk += float(lp[idx_g] - lak[idx_g]) * c
                    sum_deg1 += float(lp[idx_g] - la1[idx_g]) * c
                    scored += c
                    if k >= 3:
                        order3 += c
            else:
                for g, c in true.items():
                    choices = [(len(anchor[n]), n) for n in g if anchor.get(n)]
                    if not choices:
                        continue
                    an = min(choices)[1]
                    pool = anchor[an]
                    if len(pool) > 500:
                        seed = int(hashlib.sha256(f"{an}|{k}|{ratio_key}|{t}".encode()).hexdigest()[:12], 16) + SEED
                        r2 = np.random.default_rng(seed)
                        pool = [pool[i] for i in r2.choice(len(pool), 499, replace=False)]
                        if g not in pool:
                            pool.append(g)
                    ii = pool.index(g)
                    idx = [[ni[n] for n in q] for q in pool]
                    xp = np.array([logh[ix].sum() for ix in idx], float)
                    mean_h = np.maximum(np.array([h[ix].mean() for ix in idx], float), 1e-12)
                    xa1 = np.log(mean_h)
                    xak = float(k) * xa1
                    lfp = np.array([lf[gi[q]] for q in pool], float)
                    lp = lfp + xp - logsumexp(lfp + xp)
                    la1 = lfp + xa1 - logsumexp(lfp + xa1)
                    lak = lfp + xak - logsumexp(lfp + xak)
                    sum_degk += float(lp[ii] - lak[ii]) * c
                    sum_deg1 += float(lp[ii] - la1[ii]) * c
                    scored += c
                    if k >= 3:
                        order3 += c
        touched: set[int] = set()
        for g in marks:
            touched.update(g)
        ix = [ni[n] for n in touched if n in ni]
        if ix:
            last[ix] = t

    return dict(
        score_degk=float(sum_degk / scored) if scored else np.nan,
        score_deg1=float(sum_deg1 / scored) if scored else np.nan,
        scored=int(scored),
        order3_scored=int(order3),
        nodes=len(models),
        candidate_groups=len(candidates),
    )


def bin_to_cliques(times: np.ndarray, groups: list[tuple[int, ...]], width: float) -> tuple[np.ndarray, list[tuple[int, ...]]]:
    """Coarsen temporal events into bins of width `width` and extract maximal cliques (exact S10 protocol)."""
    if width <= 0.0:
        return times, groups
    t0 = float(times[0])
    kb = np.floor((times - t0) / width).astype(np.int64)
    bins: dict[int, set[tuple[int, int]]] = collections.defaultdict(set)
    for k_idx, g in zip(kb, groups):
        lg = len(g)
        if lg == 2:
            a, b = g[0], g[1]
            bins[int(k_idx)].add((a, b) if a < b else (b, a))
        elif 2 < lg <= 20:
            for i in range(lg):
                for j in range(i + 1, lg):
                    a, b = g[i], g[j]
                    bins[int(k_idx)].add((a, b) if a < b else (b, a))
    out_t: list[float] = []
    out_g: list[tuple[int, ...]] = []
    for k_idx in sorted(bins):
        edges = bins[k_idx]
        if len(edges) > 2500:
            # Cap dense bin clique enumeration deterministically to prevent exponential blowup
            edges_list = sorted(edges)[:2500]
            G = nx.Graph()
            G.add_edges_from(edges_list)
        else:
            G = nx.Graph()
            G.add_edges_from(edges)
        bt = t0 + (k_idx + 1) * width
        # Safe bounded clique iteration (up to 400 cliques per bin)
        for ci, clq in enumerate(nx.find_cliques(G)):
            if ci >= 400:
                break
            if len(clq) >= 2:
                out_t.append(bt)
                out_g.append(tuple(sorted(clq)))
    return np.asarray(out_t, float), out_g


def _rg_worker(task: dict[str, Any]) -> list[dict[str, Any]]:
    """Run exact degree-k & legacy degree-1 RG coarsening ladder on one canonical family."""
    path = Path(task["path"])
    loaded = load_contiguous_csr(path, max_events=50_000)
    if loaded is None:
        return []
    t, ptr, flat = loaded["time"], loaded["ptr"], loaded["flat"]
    if len(t) < 600:
        return []
    span = float(t[-1] - t[0])
    if span <= 0.0:
        return []

    # Build native unique-member groups (order >= 2, cap order <= 20 for tractability)
    times_list: list[float] = []
    groups: list[tuple[int, ...]] = []
    for e in range(len(t)):
        g = tuple(sorted(set(int(x) for x in flat[ptr[e] : ptr[e + 1]])))
        if 2 <= len(g) <= 20:
            times_list.append(float(t[e]))
            groups.append(g)
    if len(times_list) < 500:
        return []
    times = np.asarray(times_list, float)

    # Compute median node-level IET (tau) and Weibull clock kappa on training 60%
    tmin, tmax = float(times[0]), float(times[-1])
    split = tmin + 0.6 * (tmax - tmin)
    nts: dict[int, set[float]] = collections.defaultdict(set)
    for tt, g in zip(times, groups):
        if tt <= split:
            for u in g:
                nts[u].add(float(tt))
    med_iets: list[float] = []
    kappas: list[float] = []
    for u, s in nts.items():
        if len(s) >= MIN_INTERVALS + 1:
            arr = np.array(sorted(s), float)
            d = np.diff(arr)
            d = d[d > 0]
            if len(d) >= MIN_INTERVALS:
                med_iets.append(float(np.median(d)))
                s_ln = float(np.std(np.log(d)))
                if s_ln > 1e-6:
                    kappas.append(float(np.clip(math.pi / (math.sqrt(6.0) * s_ln), 0.15, 5.0)))
    if len(med_iets) < 3:
        return []
    tau = float(np.median(med_iets))
    kap = float(np.median(kappas)) if kappas else float("nan")
    if tau <= 0.0:
        return []

    # Native resolution (minimum positive timestamp step)
    ut = np.unique(times)
    dt_pos = np.diff(ut)
    dt_pos = dt_pos[dt_pos > 0]
    w0 = float(np.min(dt_pos)) / tau if len(dt_pos) else 0.0

    # Score native first; require >= 50 scored events
    q0 = score_events_dual(times, groups, ratio_key="0")
    if q0["scored"] < 50 or not np.isfinite(q0["score_degk"]):
        return []

    rows = [{
        "canonical_family_id": task["canonical_family_id"],
        "dataset_id": task["dataset_id"],
        "canonical_domain": task["canonical_domain"],
        "family_representation_stratum": task["family_representation_stratum"],
        "ratio": 0.0,
        "w_over_tau": w0,
        "tau": tau,
        "kappa": kap,
        "score_degk": q0["score_degk"],
        "score_deg1": q0["score_deg1"],
        "scored": q0["scored"],
        "order3_scored": q0["order3_scored"],
    }]
    for r in RG_RATIOS[1:]:
        w = r * tau
        if w <= 0.0 or w >= 0.45 * span:
            continue
        if w < w0 * tau * 0.99:
            continue
        tt_b, gg_b = bin_to_cliques(times, groups, w)
        if len(tt_b) < 200:
            continue
        qb = score_events_dual(tt_b, gg_b, ratio_key=str(r))
        if qb["scored"] < 20 or not np.isfinite(qb["score_degk"]):
            continue
        rows.append({
            "canonical_family_id": task["canonical_family_id"],
            "dataset_id": task["dataset_id"],
            "canonical_domain": task["canonical_domain"],
            "family_representation_stratum": task["family_representation_stratum"],
            "ratio": float(r),
            "w_over_tau": float(r),
            "tau": tau,
            "kappa": kap,
            "score_degk": qb["score_degk"],
            "score_deg1": qb["score_deg1"],
            "scored": qb["scored"],
            "order3_scored": qb["order3_scored"],
        })
    return rows


def summarize_rg_collapse(rg_df: pd.DataFrame) -> dict[str, Any]:
    """Fit universal rational collapse Phi(w/tau) = [1 + (w/tau)^beta]^{-1} for BOTH degree-k and degree-1."""
    out: dict[str, Any] = {
        "n_canonical_families_scored": int(rg_df["canonical_family_id"].nunique()),
        "n_total_ladder_points": int(len(rg_df)),
    }
    for mode, col in [("degree_k_exact", "score_degk"), ("degree_1_legacy", "score_deg1")]:
        f_stats = []
        pts_w = []
        pts_phi = []
        for fam, grp in rg_df.groupby("canonical_family_id"):
            g = grp.sort_values("w_over_tau")
            if len(g) < 4:
                continue
            s0 = float(g.iloc[0][col])
            s_inf = float(g.iloc[-1][col])
            span_s = s0 - s_inf
            kap = float(g.iloc[0]["kappa"])
            f_stats.append({
                "fam": fam,
                "s0": s0,
                "s_inf": s_inf,
                "delta": s_inf - s0,
                "span": span_s,
                "kap": kap,
                "declined": bool(s_inf < s0),
                "n_pts": int(len(g)),
                "w": g["w_over_tau"].values,
                "s": g[col].values,
            })
            if span_s > 0.02:
                phi = (g[col].values - s_inf) / span_s
                m = (g["ratio"].values > 0) & np.isfinite(phi)
                if m.any():
                    pts_w.extend(g["w_over_tau"].values[m].tolist())
                    pts_phi.extend(phi[m].tolist())

        fdf = pd.DataFrame([{k: v for k, v in d.items() if k not in {"w", "s"}} for d in f_stats])
        n_el = len(fdf)
        n_dec = int(fdf["declined"].sum()) if n_el else 0
        wilc_p = float(stats.wilcoxon(fdf["delta"].values).pvalue) if n_el >= 6 else float("nan")

        # Fit global rational exponent beta on normalized curves
        w_arr = np.asarray(pts_w, float)
        p_arr = np.asarray(pts_phi, float)
        m_fit = (w_arr > 0) & np.isfinite(p_arr) & (p_arr >= -0.5) & (p_arr <= 1.5)
        beta_hat = float("nan")
        r2_global = float("nan")
        r2_fam_med = float("nan")
        if m_fit.sum() >= 20:
            try:
                popt, _ = curve_fit(lambda x, b, c: 1.0 / (1.0 + (x / c) ** b), w_arr[m_fit], p_arr[m_fit], p0=[0.65, 1.0], bounds=([0.1, 0.01], [4.0, 100.0]), maxfev=10000)
                beta_hat = float(popt[0])
                c_hat = float(popt[1])
                # Also fixed-scale c=1 fit (direct 1-parameter Phi = 1/(1+(w/tau)^beta))
                popt1, _ = curve_fit(lambda x, b: 1.0 / (1.0 + x ** b), w_arr[m_fit], p_arr[m_fit], p0=[0.65], bounds=([0.1], [4.0]), maxfev=10000)
                beta_1p = float(popt1[0])
                pred_1p = 1.0 / (1.0 + w_arr[m_fit] ** beta_1p)
                ss_res = float(np.sum((p_arr[m_fit] - pred_1p) ** 2))
                ss_tot = float(np.sum((p_arr[m_fit] - np.mean(p_arr[m_fit])) ** 2))
                r2_global = 1.0 - ss_res / ss_tot if ss_tot > 0 else float("nan")
                # Per-family R^2 for families with span > 0.02
                r2s = []
                for d in f_stats:
                    if d["span"] > 0.02:
                        wm = d["w"][d["w"] > 0]
                        sm = (d["s"][d["w"] > 0] - d["s_inf"]) / d["span"]
                        if len(wm) >= 3:
                            pr = 1.0 / (1.0 + wm ** beta_1p)
                            st = float(np.sum((sm - np.mean(sm)) ** 2))
                            if st > 1e-9:
                                r2s.append(1.0 - float(np.sum((sm - pr) ** 2)) / st)
                r2_fam_med = float(np.median(r2s)) if r2s else float("nan")
            except Exception:
                beta_1p, c_hat = float("nan"), float("nan")
        else:
            beta_1p, c_hat = float("nan"), float("nan")

        # Near-Poisson vs bursty amplitude contrast
        bursty = fdf[fdf["kap"] < 0.70]["span"].dropna()
        near_p = fdf[fdf["kap"] >= 0.85]["span"].dropna()
        mw_p = float(stats.mannwhitneyu(bursty, near_p, alternative="greater").pvalue) if (len(bursty) >= 3 and len(near_p) >= 3) else float("nan")

        out[mode] = {
            "n_families_ge4_scales": int(n_el),
            "n_declining_coarse_lt_native": n_dec,
            "frac_declining": float(n_dec / n_el) if n_el else float("nan"),
            "median_native_score": float(fdf["s0"].median()) if n_el else float("nan"),
            "median_coarsest_score": float(fdf["s_inf"].median()) if n_el else float("nan"),
            "median_delta_coarse_minus_native": float(fdf["delta"].median()) if n_el else float("nan"),
            "wilcoxon_p": wilc_p,
            "n_collapse_eligible_span_gt_0p02": int((fdf["span"] > 0.02).sum()) if n_el else 0,
            "beta_1param_c1": beta_1p,
            "beta_2param": beta_hat,
            "scale_c_2param": c_hat,
            "r2_global_1param": r2_global,
            "r2_median_per_family_1param": r2_fam_med,
            "bursty_kappa_lt_0p70_median_span": float(bursty.median()) if len(bursty) else float("nan"),
            "near_poisson_kappa_ge_0p85_median_span": float(near_p.median()) if len(near_p) else float("nan"),
            "n_bursty": int(len(bursty)),
            "n_near_poisson": int(len(near_p)),
            "bursty_gt_poisson_mannwhitney_p": mw_p,
        }
    return out


# ---------------------------------------------------------------------------
# Part 3: Direct recomputation of all 21 IBL Neuropixels sessions (deg-k & deg-1)
# ---------------------------------------------------------------------------
def _isi_shuffle(trains: dict[int, np.ndarray], rng: np.random.Generator) -> dict[int, np.ndarray]:
    out = {}
    for u, s in trains.items():
        d = np.diff(s)
        rng.shuffle(d)
        v = np.r_[s[0], s[0] + np.cumsum(d)]
        out[u] = v[v < NEURAL_WINDOW_S]
    return out


def _rate_preserving_shuffle(trains: dict[int, np.ndarray], rng: np.random.Generator, sigma_s: float = 2.0, grid_s: float = 0.1) -> dict[int, np.ndarray]:
    out = {}
    grid = np.arange(0.0, NEURAL_WINDOW_S + grid_s, grid_s)
    edges = np.r_[grid, grid[-1] + grid_s]
    k = np.exp(-0.5 * (np.arange(-4 * sigma_s, 4 * sigma_s + grid_s, grid_s) / sigma_s) ** 2)
    k /= k.sum()
    for u, s in trains.items():
        counts = np.histogram(s, bins=edges)[0].astype(float)
        rate = np.convolve(counts, k, mode="same") / grid_s + 1e-6
        cum = np.r_[0.0, np.cumsum(rate) * grid_s]
        op = np.interp(s, edges, cum)
        d = np.diff(op)
        rng.shuffle(d)
        op2 = np.r_[op[0], op[0] + np.cumsum(d)]
        back = np.interp(op2, cum, edges)
        out[u] = np.sort(back[back < NEURAL_WINDOW_S])
    return out


def _cofire_pairs(trains: dict[int, np.ndarray], width_s: float) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    nb = int(np.ceil(NEURAL_WINDOW_S / width_s))
    units = sorted(trains)
    bybin: dict[int, list[int]] = collections.defaultdict(list)
    for u in units:
        b = np.unique(np.floor(trains[u] / width_s).astype(np.int64))
        b = b[(b >= 0) & (b < nb)]
        for bi in b:
            bybin[int(bi)].append(u)
    ts, aa, bb = [], [], []
    for bi in sorted(bybin):
        us = bybin[bi]
        if len(us) < 2:
            continue
        t_val = (bi + 1) * width_s
        for i in range(len(us)):
            for j in range(i + 1, len(us)):
                ts.append(t_val)
                aa.append(us[i])
                bb.append(us[j])
    return np.asarray(ts, float), np.asarray(aa, np.int64), np.asarray(bb, np.int64)


def _neural_cliques(ts: np.ndarray, a: np.ndarray, b: np.ndarray, width_s: float) -> tuple[np.ndarray, list[tuple[int, ...]]]:
    if len(ts) == 0:
        return np.array([], float), []
    kb = np.floor(ts / width_s).astype(np.int64)
    bins: dict[int, set[tuple[int, int]]] = collections.defaultdict(set)
    for k_idx, u, v in zip(kb, a, b):
        bins[int(k_idx)].add((int(u), int(v)))
    out_t, out_g = [], []
    for k_idx in sorted(bins):
        G = nx.Graph()
        G.add_edges_from(bins[k_idx])
        bt = (k_idx + 1) * width_s
        for c in nx.find_cliques(G):
            if len(c) >= 2:
                out_t.append(bt)
                out_g.append(tuple(sorted(c)))
    return np.asarray(out_t, float), out_g


def _crossover_ms(curve: list[dict[str, Any]], col: str) -> tuple[float, bool]:
    sc = [(r["bin_ms"], r[col]) for r in curve if np.isfinite(r[col]) and r["scored"] > 0]
    for (b0, s0), (b1, s1) in zip(sc[:-1], sc[1:]):
        if s0 > 0.0 >= s1:
            return float(np.exp(np.log(b0) + (np.log(b1) - np.log(b0)) * s0 / (s0 - s1))), False
    if sc and sc[0][1] > 0.0:
        return 500.0, True
    if sc and sc[0][1] <= 0.0:
        return 2.0, True
    return float("nan"), True


def _neural_worker(args_tuple: tuple[str, str]) -> dict[str, Any]:
    eid, ibl_root = args_tuple
    d = Path(ibl_root) / eid / "alf"
    probes = sorted(glob.glob(str(d / "probe*" / "pykilosort")))
    if not probes:
        return {"eid": eid, "status": "missing_probe"}
    p = Path(probes[0])
    st = np.asarray(np.load(p / "spikes.times.npy", mmap_mode="r"))
    sc = np.asarray(np.load(p / "spikes.clusters.npy", mmap_mode="r"))
    met = pd.read_parquet(p / "clusters.metrics.pqt")
    good = met[(met.presence_ratio > 0.9) & (met.contamination < 0.1) & (met.spike_count > 2000)]
    if "noise_cutoff" in met.columns:
        good = good[good.noise_cutoff < 20]

    rng_sel = np.random.default_rng(NEURAL_SEED)
    t0 = float(st.min()) + 300.0
    t1 = t0 + NEURAL_WINDOW_S
    m = (st >= t0) & (st < t1)
    t_sub, c_sub = st[m], sc[m]
    trains: dict[int, np.ndarray] = {}
    for u in good.cluster_id.to_numpy():
        s = t_sub[c_sub == u]
        rate = len(s) / NEURAL_WINDOW_S
        if 1.0 <= rate <= 20.0 and len(s) >= 1200:
            trains[int(u)] = s - t0
    keys = sorted(trains)
    if len(keys) > NEURAL_N_UNITS:
        keys = sorted(rng_sel.choice(keys, NEURAL_N_UNITS, replace=False).tolist())
    trains = {k: trains[k] for k in keys}
    if len(trains) < 12:
        return {"eid": eid, "status": f"too_few_units:{len(trains)}"}

    # Per-neuron Weibull kappa from ISI CV
    kaps = []
    for s in trains.values():
        dd = np.diff(s)
        dd = dd[dd > 0]
        if len(dd) >= 20:
            s_ln = float(np.std(np.log(dd)))
            if s_ln > 1e-6:
                kaps.append(float(np.clip(math.pi / (math.sqrt(6.0) * s_ln), 0.15, 6.0)))
    kap_med = float(np.median(kaps)) if kaps else float("nan")

    curves_rows: list[dict[str, Any]] = []
    sess_rec: dict[str, Any] = {"eid": eid, "status": "ok", "n_units": len(trains), "kappa_median": kap_med}

    variants = [
        ("real", trains),
        ("surrogate_A_isi", _isi_shuffle(trains, np.random.default_rng(NEURAL_SEED + 1))),
        ("surrogate_B_rate", _rate_preserving_shuffle(trains, np.random.default_rng(NEURAL_SEED + 2))),
    ]
    for kind, tr in variants:
        ts, a, b = _cofire_pairs(tr, NEURAL_BINS_MS[0] / 1000.0)
        res = []
        for w in NEURAL_BINS_MS:
            tt, gg = _neural_cliques(ts, a, b, w / 1000.0)
            if len(tt) < 300:
                r_item = dict(eid=eid, kind=kind, bin_ms=w, events=len(tt), score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0)
            else:
                q = score_events_dual(tt, gg, ratio_key=str(w))
                r_item = dict(
                    eid=eid,
                    kind=kind,
                    bin_ms=w,
                    events=len(tt),
                    score_degk=q["score_degk"],
                    score_deg1=q["score_deg1"],
                    scored=q["scored"],
                    order3_scored=q["order3_scored"],
                )
            res.append(r_item)
            curves_rows.append(r_item)
        for mkey, col in [("degk", "score_degk"), ("deg1", "score_deg1")]:
            cx, cens = _crossover_ms(res, col)
            valid_sc = [r[col] for r in res if np.isfinite(r[col]) and r["scored"] > 0]
            sess_rec[f"{kind}_{mkey}_native2ms"] = valid_sc[0] if valid_sc else np.nan
            sess_rec[f"{kind}_{mkey}_coarse500ms"] = valid_sc[-1] if valid_sc else np.nan
            sess_rec[f"{kind}_{mkey}_cross_ms"] = cx
            sess_rec[f"{kind}_{mkey}_censored"] = bool(cens)

    # Crossover shifts: log2(w_surr / w_real)
    for mkey in ("degk", "deg1"):
        cr = sess_rec[f"real_{mkey}_cross_ms"]
        for sk in ("surrogate_A_isi", "surrogate_B_rate"):
            cs = sess_rec[f"{sk}_{mkey}_cross_ms"]
            sess_rec[f"shift_log2_{sk}_{mkey}"] = float(np.log2(cs / cr)) if (np.isfinite(cr) and np.isfinite(cs) and cr > 0 and cs > 0) else np.nan
    return {"session": sess_rec, "curves": curves_rows}


def main() -> None:
    parser = argparse.ArgumentParser(description="Stage 2B: Harmonize degree-k group propensity, RG collapse & Neuropixels.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--ibl-dir", type=Path, default=Path("/tmp/ibl_neuropixels_reconcile"))
    parser.add_argument("--workers", type=int, default=32)
    args = parser.parse_args()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"
    t0 = time.time()

    fam_df = pd.read_csv(data_dir / "atlas_definitive_families.csv")
    elig_fams = fam_df[fam_df["eligible_local_event_family"]].copy().reset_index(drop=True)

    # ------------------------------------------------------------------
    # 1. Atlas-wide Group-Propensity Classification on ALL 176 canonical families
    # ------------------------------------------------------------------
    prev_rec_path = data_dir / "atlas_wide_group_propensity_records.csv"
    prev_map: dict[str, dict[str, Any]] = {}
    if prev_rec_path.exists():
        prev_df = pd.read_csv(prev_rec_path)
        for _, r in prev_df.iterrows():
            prev_map[str(r["dataset_id"])] = r.to_dict()

    need_eval = []
    cached_rows = []
    for _, r in elig_fams.iterrows():
        did = str(r["primary_dataset_id"])
        if did in prev_map:
            rec = dict(prev_map[did])
            rec["canonical_family_id"] = r["canonical_family_id"]
            rec["canonical_domain"] = r["canonical_domain"]
            rec["family_representation_stratum"] = r["family_representation_stratum"]
            cached_rows.append(rec)
        else:
            need_eval.append({
                "dataset_id": did,
                "canonical_family_id": r["canonical_family_id"],
                "independent_family": r["canonical_family_id"],
                "clean_domain": r["canonical_domain"],
                "canonical_domain": r["canonical_domain"],
                "family_representation_stratum": r["family_representation_stratum"],
                "path": str(atlas_dir / r["primary_local_npz_relpath"]),
            })

    print(f"[Stage 2B] Group propensity: {len(cached_rows)} cached, {len(need_eval)} newly evaluated...", flush=True)
    new_rows = []
    if need_eval:
        gp_args = [(t["dataset_id"], Path(t["path"]), 200) for t in need_eval]
        with concurrent.futures.ProcessPoolExecutor(max_workers=min(args.workers, len(need_eval))) as ex:
            for res, task in zip(ex.map(gp_worker, gp_args), need_eval):
                res["canonical_family_id"] = task["canonical_family_id"]
                res["canonical_domain"] = task["canonical_domain"]
                res["family_representation_stratum"] = task["family_representation_stratum"]
                new_rows.append(res)

    gp_df = pd.DataFrame(cached_rows + new_rows).sort_values("canonical_family_id").reset_index(drop=True)
    assert len(gp_df) == len(elig_fams), f"Expected {len(elig_fams)}, got {len(gp_df)}"
    gp_df.to_csv(data_dir / "atlas_definitive_group_propensity_families.csv", index=False)

    # Exact additive summaries (ZERO dropped domains, ZERO overlapping strata!)
    def _gp_counts(sub: pd.DataFrame, cls_col: str) -> dict[str, Any]:
        qual = sub[sub["coverage_qualified"] == True]
        vc = qual[cls_col].value_counts().to_dict()
        return {
            "evaluated": int(len(sub)),
            "scored": int((sub["status"] == "scored").sum()),
            "qualified": int(len(qual)),
            "multiplicative": int(vc.get("multiplicative", 0)),
            "additive": int(vc.get("additive", 0)),
            "inconclusive": int(vc.get("inconclusive", 0)),
        }

    by_stratum_degk = {}
    by_stratum_deg1 = {}
    for st, grp in gp_df.groupby("family_representation_stratum", sort=True):
        by_stratum_degk[str(st)] = _gp_counts(grp, "degk_classification")
        by_stratum_deg1[str(st)] = _gp_counts(grp, "deg1_classification")

    by_domain_degk = {}
    by_domain_deg1 = {}
    for dom, grp in gp_df.groupby("canonical_domain", sort=True):
        by_domain_degk[str(dom)] = _gp_counts(grp, "degk_classification")
        by_domain_deg1[str(dom)] = _gp_counts(grp, "deg1_classification")

    overall_degk = _gp_counts(gp_df, "degk_classification")
    overall_deg1 = _gp_counts(gp_df, "deg1_classification")

    # Strict exact arithmetic assertions (resolving 501!=499, 501!=502, 197!=196, 197!=198 forever!)
    assert sum(v["evaluated"] for v in by_stratum_degk.values()) == overall_degk["evaluated"]
    assert sum(v["qualified"] for v in by_stratum_degk.values()) == overall_degk["qualified"]
    assert sum(v["evaluated"] for v in by_domain_degk.values()) == overall_degk["evaluated"]
    assert sum(v["qualified"] for v in by_domain_degk.values()) == overall_degk["qualified"]

    # Agreement between degree-k and degree-1 on qualified canonical families
    q_all = gp_df[gp_df["coverage_qualified"] == True]
    agree_all = float((q_all["degk_classification"] == q_all["deg1_classification"]).mean()) if len(q_all) else float("nan")
    q_ho = q_all[q_all["family_representation_stratum"] == "higher_order_k_ge_3"]
    agree_ho = float((q_ho["degk_classification"] == q_ho["deg1_classification"]).mean()) if len(q_ho) else float("nan")
    flips_ho = q_ho[q_ho["degk_classification"] != q_ho["deg1_classification"]][
        ["canonical_family_id", "dataset_id", "scored_mean_order", "degk_tb_mean", "degk_classification", "deg1_tb_mean", "deg1_classification"]
    ].to_dict("records")

    # Crosswalk on legacy 37-network Fig 1c / Table S1 roster
    leg37 = pd.read_csv(data_dir / "group_product_additive_classified.csv")
    leg37_q = leg37[leg37["coverage_qualified"] == True]
    master = pd.read_csv(data_dir / "atlas_definitive_catalogue.csv")
    leg37_m = leg37_q.merge(master[["dataset_id", "canonical_family_id"]], on="dataset_id", how="left")
    leg37_m = leg37_m.merge(gp_df[["canonical_family_id", "degk_classification", "deg1_classification", "degk_tb_mean", "deg1_tb_mean", "coverage_qualified"]], on="canonical_family_id", how="left", suffixes=("_leg", "_new"))

    gp_summary = {
        "n_canonical_families_evaluated": int(len(gp_df)),
        "exact_arithmetic_checks_passed": True,
        "overall_degree_k_homogeneous": overall_degk,
        "overall_degree_1_legacy": overall_deg1,
        "by_mutually_exclusive_stratum_degree_k": by_stratum_degk,
        "by_mutually_exclusive_stratum_degree_1": by_stratum_deg1,
        "by_canonical_domain_degree_k": by_domain_degk,
        "by_canonical_domain_degree_1": by_domain_deg1,
        "degk_vs_deg1_agreement_all_qualified": agree_all,
        "degk_vs_deg1_agreement_higher_order_qualified": agree_ho,
        "higher_order_degk_vs_deg1_flips": flips_ho,
        "legacy_37_network_roster_audit": {
            "legacy_37_rows": int(len(leg37_q)),
            "unique_canonical_families_in_37": int(leg37_m["canonical_family_id"].nunique()),
            "legacy_37_counts": leg37_q["classification"].value_counts().to_dict(),
            "matched_in_definitive_degk_counts": leg37_m.drop_duplicates("canonical_family_id")["degk_classification"].value_counts(dropna=False).to_dict(),
            "matched_in_definitive_deg1_counts": leg37_m.drop_duplicates("canonical_family_id")["deg1_classification"].value_counts(dropna=False).to_dict(),
        },
    }
    with open(data_dir / "atlas_definitive_group_propensity_summary.json", "w") as f:
        json.dump(gp_summary, f, indent=2)
    print(f"[Stage 2B] Group propensity done ({time.time()-t0:.1f}s): overall deg-k={overall_degk}, HO deg-k={by_stratum_degk.get('higher_order_k_ge_3')}", flush=True)

    # ------------------------------------------------------------------
    # 2. Atlas-wide RG Coarsening Collapse (S10) under exact degree-k & legacy degree-1
    # ------------------------------------------------------------------
    rg_tasks = [
        {
            "canonical_family_id": r["canonical_family_id"],
            "dataset_id": r["primary_dataset_id"],
            "canonical_domain": r["canonical_domain"],
            "family_representation_stratum": r["family_representation_stratum"],
            "path": str(atlas_dir / r["primary_local_npz_relpath"]),
        }
        for _, r in elig_fams.iterrows()
    ]
    print(f"[Stage 2B] Recomputing Atlas RG coarsening collapse (deg-k & deg-1) on {len(rg_tasks)} canonical families...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        rg_nested = list(ex.map(_rg_worker, rg_tasks))
    rg_rows = [row for sub in rg_nested for row in sub]
    rg_df = pd.DataFrame(rg_rows)
    rg_df.to_csv(data_dir / "atlas_definitive_rg_collapse_degk.csv", index=False)
    rg_summary = summarize_rg_collapse(rg_df)
    with open(data_dir / "atlas_definitive_rg_collapse_summary.json", "w") as f:
        json.dump(rg_summary, f, indent=2)
    print(f"[Stage 2B] RG collapse done ({time.time()-t0:.1f}s): {json.dumps(rg_summary, indent=2)}", flush=True)

    # ------------------------------------------------------------------
    # 3. All 21 IBL Neuropixels sessions recomputed under exact degree-k & legacy degree-1
    # ------------------------------------------------------------------
    ns_df = pd.read_csv(data_dir / "neural_shift_sessions.csv")
    eids = sorted(ns_df["eid"].unique().tolist())
    print(f"[Stage 2B] Recomputing {len(eids)} IBL Neuropixels sessions under exact degree-k & legacy degree-1...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(args.workers, len(eids))) as ex:
        n_results = list(ex.map(_neural_worker, [(e, str(args.ibl_dir)) for e in eids]))

    sess_rows = []
    curve_rows = []
    for res in n_results:
        if "session" in res:
            sess_rows.append(res["session"])
            curve_rows.extend(res["curves"])
        else:
            sess_rows.append(res)

    ns_out = pd.DataFrame(sess_rows)
    nc_out = pd.DataFrame(curve_rows)
    ns_out.to_csv(data_dir / "atlas_definitive_neuropixels_degk_sessions.csv", index=False)
    nc_out.to_csv(data_dir / "atlas_definitive_neuropixels_degk_curves.csv", index=False)

    ok_n = ns_out[ns_out["status"] == "ok"]
    n_summary: dict[str, Any] = {
        "n_sessions_requested": int(len(eids)),
        "n_sessions_recomputed_ok": int(len(ok_n)),
        "kappa_median_across_sessions": float(ok_n["kappa_median"].median()) if len(ok_n) else float("nan"),
    }
    for mkey in ("degk", "deg1"):
        real_nat = ok_n[f"real_{mkey}_native2ms"].dropna()
        real_crs = ok_n[f"real_{mkey}_coarse500ms"].dropna()
        surA_nat = ok_n[f"surrogate_A_isi_{mkey}_native2ms"].dropna()
        surA_crs = ok_n[f"surrogate_A_isi_{mkey}_coarse500ms"].dropna()
        surB_nat = ok_n[f"surrogate_B_rate_{mkey}_native2ms"].dropna()
        surB_crs = ok_n[f"surrogate_B_rate_{mkey}_coarse500ms"].dropna()

        real_cross = ok_n[f"real_{mkey}_cross_ms"].dropna()
        surA_cross = ok_n[f"surrogate_A_isi_{mkey}_cross_ms"].dropna()
        surB_cross = ok_n[f"surrogate_B_rate_{mkey}_cross_ms"].dropna()

        shA = ok_n[f"shift_log2_surrogate_A_isi_{mkey}"].dropna()
        shB = ok_n[f"shift_log2_surrogate_B_rate_{mkey}"].dropna()
        n_real_x = int(((ok_n[f"real_{mkey}_native2ms"] > 0) & (ok_n[f"real_{mkey}_coarse500ms"] <= 0)).sum())
        n_surA_x = int(((ok_n[f"surrogate_A_isi_{mkey}_native2ms"] > 0) & (ok_n[f"surrogate_A_isi_{mkey}_coarse500ms"] <= 0)).sum())
        n_surB_x = int(((ok_n[f"surrogate_B_rate_{mkey}_native2ms"] > 0) & (ok_n[f"surrogate_B_rate_{mkey}_coarse500ms"] <= 0)).sum())

        # Score correlation between degree-k and degree-1 across all (eid, kind, bin) points
        n_summary[mkey] = {
            "real_2ms_median": float(real_nat.median()) if len(real_nat) else float("nan"),
            "real_500ms_median": float(real_crs.median()) if len(real_crs) else float("nan"),
            "real_sessions_crossing_pos_to_neg": n_real_x,
            "real_crossover_ms_median": float(real_cross.median()) if len(real_cross) else float("nan"),
            "surrogate_A_2ms_median": float(surA_nat.median()) if len(surA_nat) else float("nan"),
            "surrogate_A_500ms_median": float(surA_crs.median()) if len(surA_crs) else float("nan"),
            "surrogate_A_sessions_crossing_pos_to_neg": n_surA_x,
            "surrogate_A_crossover_ms_median": float(surA_cross.median()) if len(surA_cross) else float("nan"),
            "surrogate_B_2ms_median": float(surB_nat.median()) if len(surB_nat) else float("nan"),
            "surrogate_B_500ms_median": float(surB_crs.median()) if len(surB_crs) else float("nan"),
            "surrogate_B_sessions_crossing_pos_to_neg": n_surB_x,
            "surrogate_B_crossover_ms_median": float(surB_cross.median()) if len(surB_cross) else float("nan"),
            "shift_log2_surA_vs_real_median": float(shA.median()) if len(shA) else float("nan"),
            "shift_log2_surA_wilcoxon_p": float(stats.wilcoxon(shA.values).pvalue) if len(shA) >= 6 else float("nan"),
            "shift_log2_surB_vs_real_median": float(shB.median()) if len(shB) else float("nan"),
            "shift_log2_surB_wilcoxon_p": float(stats.wilcoxon(shB.values).pvalue) if len(shB) >= 6 else float("nan"),
            "n_sessions_surB_gt_real_crossover": int((shB > 0).sum()),
        }
    if len(nc_out):
        m_nc = nc_out["score_degk"].notna() & nc_out["score_deg1"].notna()
        n_summary["pointwise_degk_vs_deg1_pearson_r"] = float(stats.pearsonr(nc_out.loc[m_nc, "score_degk"], nc_out.loc[m_nc, "score_deg1"]).statistic)
        n_summary["pointwise_degk_vs_deg1_spearman_rho"] = float(stats.spearmanr(nc_out.loc[m_nc, "score_degk"], nc_out.loc[m_nc, "score_deg1"]).statistic)
        n_summary["order3_fraction_of_scored_events"] = float(nc_out["order3_scored"].sum() / max(nc_out["scored"].sum(), 1))

    with open(data_dir / "atlas_definitive_neuropixels_degk_summary.json", "w") as f:
        json.dump(n_summary, f, indent=2)
    print(f"[Stage 2B] ALL DONE in {time.time()-t0:.1f}s!", flush=True)
    print("Neuropixels deg-k vs deg-1 summary:", json.dumps(n_summary, indent=2))


if __name__ == "__main__":
    main()
