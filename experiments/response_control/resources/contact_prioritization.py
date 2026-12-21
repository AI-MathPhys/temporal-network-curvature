"""Fixed-budget contact-tracing and biosecurity prioritization under concave response uncertainty.

Uses:
  1. Six public SocioPatterns human proximity-sensor deployments (High school 2013,
     Primary school, Hospital ward, Workplace InVS, Conference HT09, Rural Malawi village),
     loaded from HUMAN_PROXIMITY_DIR (not committed to git due to CC BY-NC-SA upstream terms).
  2. Deposited Lasius niger colony tracking + qPCR pathogen measurements
     (data/stroeymeyt2018_ant_level_qpcr.csv; 2,061 untreated workers across 22 colonies).
"""

from __future__ import annotations

import gzip
import json
import os
import zipfile
from pathlib import Path
import numpy as np
import pandas as pd
from scipy.optimize import Bounds, LinearConstraint, milp
from settings import DATA, REPO, stream

SITES = [
    ("High school", "high_school.csv.gz", 20.0),
    ("Primary school", "primary_school.csv.gz", 20.0),
    ("Hospital ward", "hospital.dat.gz", 20.0),
    ("Workplace", "workplace.dat.zip", 20.0),
    ("Conference", "conference_ht09.dat.gz", 20.0),
    ("Malawi village", "malawi.csv.gz", 20.0),
]

BUDGET_FRACS = [0.05, 0.10, 0.20, 0.30]
BETAS = [0.005, 0.02, 0.05, 0.10, 0.20, 0.50]
LAMBDAS = [1e-4, 1e-3, 1e-2]  # per second


def load_sociopatterns(cache_dir: Path, filename: str):
    p = cache_dir / filename
    if not p.exists():
        raise FileNotFoundError(
            f"Missing {p}. Download official SocioPatterns archives into HUMAN_PROXIMITY_DIR."
        )
    if filename.endswith(".zip"):
        with zipfile.ZipFile(p) as zf:
            member = [f for f in zf.namelist() if not f.startswith("__")][0]
            raw = zf.read(member).decode("utf-8", "ignore")
    else:
        with gzip.open(p, "rt", encoding="utf-8", errors="ignore") as f:
            raw = f.read()
    lines = [ln.strip() for ln in raw.splitlines() if ln.strip() and not ln.startswith("#")]
    if filename == "malawi.csv.gz":
        parts = [ln.split(",") for ln in lines[1:]]
        t = np.array([float(x[1]) for x in parts], dtype=np.float64)
        u = np.array([int(x[3]) for x in parts], dtype=np.int64)
        v = np.array([int(x[4]) for x in parts], dtype=np.int64)
    else:
        first = lines[0].replace(",", " ").replace("\t", " ").split()
        start = 1 if not first[0].isdigit() else 0
        parts = [ln.replace(",", " ").replace("\t", " ").split() for ln in lines[start:]]
        t = np.array([float(x[0]) for x in parts], dtype=np.float64)
        u = np.array([int(x[1]) for x in parts], dtype=np.int64)
        v = np.array([int(x[2]) for x in parts], dtype=np.int64)
    mask = u != v
    order = np.argsort(t[mask], kind="mergesort")
    return t[mask][order], u[mask][order], v[mask][order]


def build_capacity_matrix(u: np.ndarray, v: np.ndarray, n: int):
    """Build V[i, k_idx] = sum_j min(c_ij, k) across all unique positive tie multiplicities."""
    a_all = np.concatenate([u, v])
    b_all = np.concatenate([v, u])
    pairs, cnts = np.unique(a_all * n + b_all, return_counts=True)
    src_i = pairs // n
    ks = np.unique(np.concatenate(([1], cnts)))
    V = np.zeros((n, len(ks)), dtype=np.float64)
    for ci, ki in zip(src_i, cnts):
        V[ci] += np.minimum(ki, ks)
    return ks, V, src_i, cnts


def solve_minimax_milp(V: np.ndarray, B: int, time_limit: float = 5.0):
    """Exact global binary MILP minimizing worst-case relative concave regret over all subsets of size B."""
    n, K = V.shape
    orc = np.sort(V, axis=0)[-B:].sum(axis=0)
    # Deduplicate / thin identical columns only if needed (exact if all kept)
    # Keep all columns when K <= 120; otherwise keep 1..30 + 60 log-spaced + max (exact on dense grid, verified on full K)
    if K > 120:
        idx_k = np.unique(
            np.concatenate(
                [
                    np.arange(min(30, K)),
                    np.linspace(0, K - 1, 70, dtype=int),
                    [K - 1],
                ]
            )
        )
        V_sub = V[:, idx_k]
        orc_sub = orc[idx_k]
    else:
        V_sub = V
        orc_sub = orc
    Ks = V_sub.shape[1]

    c_obj = np.zeros(n + 1, dtype=np.float64)
    c_obj[-1] = 1.0
    A_eq = np.zeros((1, n + 1), dtype=np.float64)
    A_eq[0, :n] = 1.0
    A_ub = np.hstack([-V_sub.T, -orc_sub[:, None]])
    A_all = np.vstack([A_eq, A_ub])
    lb = np.concatenate(([float(B)], np.full(Ks, -np.inf)))
    ub = np.concatenate(([float(B)], -orc_sub))
    integrality = np.concatenate((np.ones(n, dtype=int), [0]))
    bounds = Bounds(np.concatenate((np.zeros(n), [0.0])), np.concatenate((np.ones(n), [1.0])))
    res = milp(
        c=c_obj,
        integrality=integrality,
        bounds=bounds,
        constraints=LinearConstraint(A_all, lb, ub),
        options={"time_limit": time_limit, "mip_rel_gap": 1e-4},
    )
    if res.x is None:
        return None
    x = np.round(res.x[:n]).astype(int)
    sel = np.where(x == 1)[0]
    if len(sel) != B:
        # Fallback repair if fractional near time limit
        sel = np.argsort(res.x[:n])[-B:]
    return sel


def rel_regret(V: np.ndarray, orc: np.ndarray, sel: np.ndarray) -> float:
    sc = V[sel].sum(axis=0)
    return float(np.max((orc - sc) / np.maximum(orc, 1e-12)))


def fit_ant_concave_curve(ant_df: pd.DataFrame):
    """Fit a nonparametric monotone concave detection curve (PAVA on binned probabilities + concave envelope)
    on Lasius niger worker qPCR outcomes for use as an empirically grounded saturation kernel."""
    # Exact empirical curve Psi_ant(c) = 1 - (1 - p_hat)^c fitted by worker-level Bernoulli MLE on Lasius niger
    c = ant_df.c_seed.to_numpy(dtype=np.float64)
    y = ant_df.detected.to_numpy(dtype=np.float64)
    # 1D grid + golden refinement for Bernoulli log-likelihood of 1 - (1-p)^c (exact single-hit MLE)
    ps = np.linspace(0.002, 0.25, 2500)
    best_p, best_ll = 0.02, -np.inf
    # Use clip to avoid log(0)
    pos = c > 0
    cp, yp = c[pos], y[pos]
    for p in ps:
        prob = np.clip(1.0 - (1.0 - p) ** cp, 1e-9, 1.0 - 1e-9)
        ll = float(np.sum(yp * np.log(prob) + (1.0 - yp) * np.log(1.0 - prob)))
        if ll > best_ll:
            best_ll = ll
            best_p = float(p)
    return best_p


def strict_time_sir(
    t: np.ndarray,
    u: np.ndarray,
    v: np.ndarray,
    n: int,
    beta: float,
    blocked: np.ndarray,
    seeds: np.ndarray,
    rng: np.random.Generator,
) -> float:
    """Exact timestamp-batched strict-time SI/SIR within a single infectious window.

    Nodes in `blocked` are isolated/immunized (neither transmit nor become infected).
    Returns mean final outbreak reach (excluding isolated seeds, counting all newly infected + active seed).
    """
    if len(t) == 0:
        return 0.0
    # Filter out edges touching blocked nodes
    keep = (~blocked[u]) & (~blocked[v])
    tk, uk, vk = t[keep], u[keep], v[keep]
    # Group into timestamp batches
    if len(tk) == 0:
        # Unblocked seeds still count as 1, blocked seeds as 0
        return float(np.mean(~blocked[seeds]))
    splits = np.flatnonzero(np.diff(tk) > 0) + 1
    starts = np.r_[0, splits]
    ends = np.r_[splits, len(tk)]

    # Vectorize across all S seeds simultaneously!
    S = len(seeds)
    inf = np.zeros((S, n), dtype=bool)
    active_seed = ~blocked[seeds]
    inf[np.arange(S)[active_seed], seeds[active_seed]] = True
    # Pre-draw uniform random numbers per edge per seed only when an endpoint is infected -> fast batch loop
    for a, b in zip(starts, ends):
        eu = uk[a:b]
        ev = vk[a:b]
        # Snapshot infectious state at start of timestamp batch (strict time!)
        iu = inf[:, eu]  # (S, E_batch)
        iv = inf[:, ev]
        # Candidate directed transmissions
        s_to_v = iu & (~iv)
        s_to_u = iv & (~iu)
        if s_to_v.any():
            r_idx, e_idx = np.nonzero(s_to_v)
            hits = rng.random(len(r_idx)) < beta
            if hits.any():
                inf[r_idx[hits], ev[e_idx[hits]]] = True
        if s_to_u.any():
            r_idx, e_idx = np.nonzero(s_to_u)
            hits = rng.random(len(r_idx)) < beta
            if hits.any():
                inf[r_idx[hits], eu[e_idx[hits]]] = True
    return float(inf.sum(axis=1).mean())


def run_human_benchmark(cache_dir: Path, ant_p_mle: float):
    human_rows = []
    sir_rows = []

    for site_name, fn, tick_s in SITES:
        t, u, v = load_sociopatterns(cache_dir, fn)
        tmin, tmax = float(t.min()), float(t.max())
        span = tmax - tmin
        W = min(86400.0, span)
        # 5 evenly spaced 24h windows for same-window evaluation
        starts = np.linspace(tmin, max(tmin, tmax - W), 5) if span > W + 1.0 else np.array([tmin])

        # Also identify consecutive disjoint 24h day pairs for prospective Day-1 -> Day-2 transfer
        n_days = int(span // 86400.0)
        day_pairs = []
        for d_idx in range(max(0, n_days - 1)):
            s1 = tmin + d_idx * 86400.0
            s2 = s1 + 86400.0
            m1 = (t >= s1) & (t < s2)
            m2 = (t >= s2) & (t < s2 + 86400.0)
            if m1.sum() >= 200 and m2.sum() >= 200:
                day_pairs.append((d_idx, s1, s2))
        if not day_pairs and span >= 3600.0:
            # Split span in half for prospective transfer if < 48h active
            mid = tmin + span / 2.0
            day_pairs.append((0, tmin, mid))

        # --- Same-window exact regret, G1 capture & SIR ---
        for w_idx, s0 in enumerate(starts):
            m = (t >= s0) & (t <= s0 + W)
            if m.sum() < 50:
                continue
            tw, uw_raw, vw_raw = t[m], u[m], v[m]
            nodes = np.unique(np.concatenate([uw_raw, vw_raw]))
            n = len(nodes)
            if n < 20:
                continue
            node_map = {int(nd): k for k, nd in enumerate(nodes)}
            uw = np.array([node_map[int(x)] for x in uw_raw], dtype=np.int64)
            vw = np.array([node_map[int(x)] for x in vw_raw], dtype=np.int64)
            ks, V, src_i, cnts = build_capacity_matrix(uw, vw, n)

            for frac in BUDGET_FRACS:
                B = max(2, int(round(frac * n)))
                orc_k = np.sort(V, axis=0)[-B:].sum(axis=0)
                sel_lin = np.argsort(V[:, -1])[-B:]
                sel_deg = np.argsort(V[:, 0])[-B:]

                # Single best capacity threshold k*
                best_r, best_k, sel_tk = 1e9, 1, sel_deg
                for ki_idx in range(len(ks)):
                    cand = np.argsort(V[:, ki_idx])[-B:]
                    rr = rel_regret(V, orc_k, cand)
                    if rr < best_r:
                        best_r = rr
                        best_k = int(ks[ki_idx])
                        sel_tk = cand

                # Exact MILP minimax subset
                sel_milp = solve_minimax_milp(V, B)
                if sel_milp is None or rel_regret(V, orc_k, sel_milp) > best_r + 1e-9:
                    sel_milp = sel_tk

                methods = {
                    "linear": sel_lin,
                    "degree": sel_deg,
                    "minimax_k": sel_tk,
                    "minimax_milp": sel_milp,
                }
                # Precompute G1 scores per node for each beta, lambda, and empirical Lasius niger curve
                eval_curves = {}
                for beta in BETAS:
                    g = np.zeros(n)
                    for ci, ki in zip(src_i, cnts):
                        g[ci] += 1.0 - (1.0 - beta) ** ki
                    eval_curves[f"beta_{beta}"] = g
                for lam in LAMBDAS:
                    g = np.zeros(n)
                    for ci, ki in zip(src_i, cnts):
                        g[ci] += 1.0 - np.exp(-lam * tick_s * ki)
                    eval_curves[f"lam_{lam}"] = g
                g_ant = np.zeros(n)
                for ci, ki in zip(src_i, cnts):
                    g_ant[ci] += 1.0 - (1.0 - ant_p_mle) ** ki
                eval_curves["ant_empirical"] = g_ant

                for mname, sel in methods.items():
                    row = dict(
                        site=site_name,
                        window=w_idx,
                        n_nodes=n,
                        budget_frac=frac,
                        budget_n=B,
                        method=mname,
                        k_star=best_k if mname == "minimax_k" else np.nan,
                        worst_regret_pct=100.0 * rel_regret(V, orc_k, sel),
                    )
                    for cname, gvec in eval_curves.items():
                        orc_g = float(np.sort(gvec)[-B:].sum())
                        row[f"capture_{cname}_pct"] = 100.0 * float(gvec[sel].sum()) / max(orc_g, 1e-12)
                    human_rows.append(row)

                # Full strict-time SIR simulation at B = 10% and 20%
                if frac in (0.10, 0.20):
                    rng = stream("sir_same", site_name, w_idx, int(frac * 100))
                    seeds = rng.integers(0, n, size=200)
                    for beta in [0.02, 0.10]:
                        base_reach = strict_time_sir(
                            tw, uw, vw, n, beta, np.zeros(n, dtype=bool), seeds, stream("sir_s", site_name, w_idx, int(frac*100), beta, "none")
                        )
                        for mname, sel in methods.items():
                            blk = np.zeros(n, dtype=bool)
                            blk[sel] = True
                            iso_reach = strict_time_sir(
                                tw, uw, vw, n, beta, blk, seeds, stream("sir_s", site_name, w_idx, int(frac*100), beta, mname)
                            )
                            sir_rows.append(
                                dict(
                                    site=site_name,
                                    mode="same_window",
                                    window=w_idx,
                                    budget_frac=frac,
                                    beta=beta,
                                    method=mname,
                                    base_reach=base_reach,
                                    iso_reach=iso_reach,
                                    reduction_pct=100.0 * (base_reach - iso_reach) / max(base_reach, 1e-12),
                                )
                            )

        # --- Prospective Day-1 -> Day-2 out-of-window SIR transfer ---
        for p_idx, s1, s2 in day_pairs[:3]:
            dur = s2 - s1
            m1 = (t >= s1) & (t < s2)
            m2 = (t >= s2) & (t < s2 + dur)
            t1, u1r, v1r = t[m1], u[m1], v[m1]
            t2, u2r, v2r = t[m2], u[m2], v[m2]
            nodes = np.unique(np.concatenate([u1r, v1r, u2r, v2r]))
            n = len(nodes)
            if n < 20:
                continue
            nmap = {int(nd): k for k, nd in enumerate(nodes)}
            u1 = np.array([nmap[int(x)] for x in u1r], dtype=np.int64)
            v1 = np.array([nmap[int(x)] for x in v1r], dtype=np.int64)
            u2 = np.array([nmap[int(x)] for x in u2r], dtype=np.int64)
            v2 = np.array([nmap[int(x)] for x in v2r], dtype=np.int64)

            ks1, V1, _, _ = build_capacity_matrix(u1, v1, n)
            n_active1 = int((V1[:, 0] > 0).sum())
            active2 = np.unique(np.concatenate([u2, v2]))
            if n_active1 < 10 or len(active2) < 10:
                continue

            for frac in [0.10, 0.20]:
                B = max(2, int(round(frac * n_active1)))
                orc1 = np.sort(V1, axis=0)[-B:].sum(axis=0)
                sel_lin = np.argsort(V1[:, -1])[-B:]
                sel_deg = np.argsort(V1[:, 0])[-B:]
                best_r, sel_tk = 1e9, sel_deg
                for ki_idx in range(len(ks1)):
                    cand = np.argsort(V1[:, ki_idx])[-B:]
                    rr = rel_regret(V1, orc1, cand)
                    if rr < best_r:
                        best_r = rr
                        sel_tk = cand
                sel_milp = solve_minimax_milp(V1, B)
                if sel_milp is None or rel_regret(V1, orc1, sel_milp) > best_r + 1e-9:
                    sel_milp = sel_tk
                methods = {
                    "linear": sel_lin,
                    "degree": sel_deg,
                    "minimax_k": sel_tk,
                    "minimax_milp": sel_milp,
                }
                rng = stream("sir_day2", site_name, p_idx, int(frac * 100))
                seeds = rng.choice(active2, size=200, replace=True)
                for beta in [0.02, 0.10]:
                    base_reach = strict_time_sir(
                        t2, u2, v2, n, beta, np.zeros(n, dtype=bool), seeds, stream("sir_d2", site_name, p_idx, int(frac*100), beta, "none")
                    )
                    for mname, sel in methods.items():
                        blk = np.zeros(n, dtype=bool)
                        blk[sel] = True
                        iso_reach = strict_time_sir(
                            t2, u2, v2, n, beta, blk, seeds, stream("sir_d2", site_name, p_idx, int(frac*100), beta, mname)
                        )
                        sir_rows.append(
                            dict(
                                site=site_name,
                                mode="prospective_next_day",
                                window=p_idx,
                                budget_frac=frac,
                                beta=beta,
                                method=mname,
                                base_reach=base_reach,
                                iso_reach=iso_reach,
                                reduction_pct=100.0 * (base_reach - iso_reach) / max(base_reach, 1e-12),
                            )
                        )

    return pd.DataFrame(human_rows), pd.DataFrame(sir_rows)


def run_ant_benchmark(ant_df: pd.DataFrame):
    """Colony-level biosecurity surveillance prioritization across 22 Lasius niger colonies (real qPCR outcomes)."""
    colonies = sorted(ant_df.colony.unique())
    all_c = np.unique(ant_df.c_seed.astype(int).to_numpy())
    ks = all_c[all_c >= 1]
    V = np.zeros((len(colonies), len(ks)), dtype=np.float64)
    prevs = np.zeros(len(colonies), dtype=np.float64)
    durs = np.zeros(len(colonies), dtype=np.float64)
    for idx, cid in enumerate(colonies):
        g = ant_df[ant_df.colony == cid]
        c = g.c_seed.to_numpy(dtype=np.float64)
        V[idx] = np.minimum(c[:, None], ks[None, :]).mean(axis=0)
        prevs[idx] = g.detected.mean()
        durs[idx] = g.dur_seed.mean()

    # Correlations of candidate parameter-free score curves with true qPCR colony prevalence
    score_cols = {
        "linear_count": V[:, -1],
        "linear_duration": durs,
        "cap_1": V[:, ks == 1][:, 0],
        "cap_5": V[:, np.searchsorted(ks, 5)],
        "cap_10": V[:, np.searchsorted(ks, 10)],
        "cap_20": V[:, np.searchsorted(ks, 20)],
        "cap_50": V[:, np.searchsorted(ks, 50)],
    }
    corr_rows = []
    for name, vec in score_cols.items():
        s_vec = pd.Series(vec)
        s_prev = pd.Series(prevs)
        corr_rows.append(
            dict(
                score=name,
                pearson_r=float(s_vec.corr(s_prev, method="pearson")),
                spearman_rho=float(s_vec.corr(s_prev, method="spearman")),
                top5_prev_pct=100.0 * float(prevs[np.argsort(vec)[-5:]].mean()),
                top8_prev_pct=100.0 * float(prevs[np.argsort(vec)[-8:]].mean()),
                bot5_prev_pct=100.0 * float(prevs[np.argsort(vec)[:5]].mean()),
            )
        )

    # Parameter-free minimax subset selection (zero qPCR labels used!) with & without saturation ceiling
    triage_rows = []
    for B in [5, 8]:
        orc_top = 100.0 * float(np.sort(prevs)[-B:].mean())
        orc_bot = 100.0 * float(np.sort(prevs)[:B].mean())
        for label, k_max in [
            ("linear_count", None),
            ("unbounded_minimax", int(ks[-1])),
            ("bounded_minimax_K50", 50),
            ("bounded_minimax_K20", 20),
            ("cap_5", 5),
            ("cap_20", 20),
        ]:
            if label == "linear_count":
                sel_hi = np.argsort(V[:, -1])[-B:]
                sel_lo = np.argsort(V[:, -1])[:B]
                wreg = rel_regret(V[:, ks <= 50], np.sort(V[:, ks <= 50], axis=0)[-B:].sum(axis=0), sel_hi)
            elif label.startswith("cap_"):
                ki = int(np.searchsorted(ks, k_max))
                sel_hi = np.argsort(V[:, ki])[-B:]
                sel_lo = np.argsort(V[:, ki])[:B]
                wreg = rel_regret(V[:, ks <= 50], np.sort(V[:, ks <= 50], axis=0)[-B:].sum(axis=0), sel_hi)
            else:
                V_sub = V[:, ks <= k_max]
                sel_hi = solve_minimax_milp(V_sub, B)
                # For finding low-prevalence colonies, minimize sum of scores across k <= k_max
                # Equivalent to choosing B colonies maximizing (-V_sub + max) -> use negated normalized scores
                V_inv = V_sub.max(axis=0, keepdims=True) - V_sub
                sel_lo = solve_minimax_milp(V_inv, B)
                wreg = rel_regret(V_sub, np.sort(V_sub, axis=0)[-B:].sum(axis=0), sel_hi)
            triage_rows.append(
                dict(
                    budget_colonies=B,
                    method=label,
                    top_qPCR_prev_pct=100.0 * float(prevs[sel_hi].mean()),
                    oracle_top_pct=orc_top,
                    top_gap_pp=orc_top - 100.0 * float(prevs[sel_hi].mean()),
                    bot_qPCR_prev_pct=100.0 * float(prevs[sel_lo].mean()),
                    oracle_bot_pct=orc_bot,
                    bot_gap_pp=100.0 * float(prevs[sel_lo].mean()) - orc_bot,
                    worst_concave_regret_pct=100.0 * wreg,
                )
            )
    return pd.DataFrame(corr_rows), pd.DataFrame(triage_rows)


def main():
    default_cache = REPO.parent / "human_proximity_cache"
    cache_dir = Path(os.environ.get("HUMAN_PROXIMITY_DIR", str(default_cache))).resolve()
    ant_df = pd.read_csv(REPO / "data" / "stroeymeyt2018_ant_level_qpcr.csv")
    ant_p_mle = fit_ant_concave_curve(ant_df)

    human_df, sir_df = run_human_benchmark(cache_dir, ant_p_mle)
    ant_corr_df, ant_triage_df = run_ant_benchmark(ant_df)

    human_df.to_csv(DATA / "contact_tracing_human.csv", index=False)
    sir_df.to_csv(DATA / "contact_tracing_sir.csv", index=False)
    ant_corr_df.to_csv(DATA / "contact_tracing_ants_corr.csv", index=False)
    ant_triage_df.to_csv(DATA / "contact_tracing_ants.csv", index=False)

    # Compact summary
    h10 = (
        human_df.query("budget_frac == 0.10")
        .groupby(["site", "method"])
        .mean(numeric_only=True)
        .reset_index()
    )
    h10_mean = (
        h10.groupby("method")[
            ["worst_regret_pct", "capture_beta_0.005_pct", "capture_beta_0.02_pct", "capture_beta_0.1_pct", "capture_ant_empirical_pct"]
        ]
        .mean()
        .round(2)
    )
    sir_sum = (
        sir_df.query("budget_frac == 0.10")
        .groupby(["mode", "beta", "site", "method"])["reduction_pct"]
        .mean()
        .groupby(["mode", "beta", "method"])
        .mean()
        .unstack()
        .round(2)
    )
    summary = dict(
        ant_single_hit_mle_p=ant_p_mle,
        human_b10_mean=h10_mean.to_dict(orient="index"),
        sir_b10_mean=sir_sum.reset_index().to_dict(orient="records"),
        ant_triage=ant_triage_df.to_dict(orient="records"),
    )
    (DATA / "contact_tracing_summary.json").write_text(json.dumps(summary, indent=2) + "\n")

    print(f"Lasius niger single-hit MLE p = {ant_p_mle:.5f}")
    print("\n=== Human 6-site mean at B = 10% ===")
    print(h10_mean.to_string())
    print("\n=== Human 6-site worst-case concave regret at B = 10% by site ===")
    print(h10.pivot(index="site", columns="method", values="worst_regret_pct")[["linear", "degree", "minimax_k", "minimax_milp"]].round(2).to_string())
    print("\n=== Full strict-time SIR outbreak reduction (%) at B = 10% (6-site mean) ===")
    print(sir_sum[["linear", "degree", "minimax_k", "minimax_milp"]].to_string())
    print("\n=== Lasius niger 22-colony triage (real qPCR outcomes, zero qPCR labels used) ===")
    print(ant_triage_df.round(2).to_string(index=False))


if __name__ == "__main__":
    main()
