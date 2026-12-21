"""Operational extensions to fixed-budget contact-tracing prioritization:
  1. Reactive post-exposure contact tracing (CDC/WHO linear cumulative duration vs.
     curvature-minimax after a cluster of m index cases tests positive).
  2. Multi-day rolling contact histories (n = 1..7 prior active days -> held-out next day)
     bridging schedule drift (H5) and proactive containment (H7), especially in Malawi.
  3. Exact isolation / testing budget-substitution curves (headcount saved vs. linear).
  4. Pre-outbreak facility audit linking rank-tail concentration L(k) to linear tracing regret.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import numpy as np
import pandas as pd
from scipy import stats
from scipy.optimize import linprog
from settings import DATA, REPO, stream
from contact_prioritization import (
    SITES,
    build_capacity_matrix,
    load_sociopatterns,
    rel_regret,
    solve_minimax_milp,
    strict_time_sir,
)


def split_active_days(t: np.ndarray, u: np.ndarray, v: np.ndarray, min_edges: int = 500):
    """Split a temporal contact stream into consecutive active 24-hour day slices."""
    tmin = float(t.min())
    day_idx = ((t - tmin) // 86400.0).astype(int)
    days = []
    for d in np.unique(day_idx):
        m = day_idx == d
        if int(m.sum()) >= min_edges:
            days.append((int(d), t[m], u[m], v[m]))
    return days


def solve_minimax_lp_round(V: np.ndarray, B: int):
    """Fast continuous LP relaxation of the minimax subset problem + top-B rounding."""
    n, K = V.shape
    orc = np.sort(V, axis=0)[-B:].sum(axis=0)
    if K > 80:
        idx_k = np.unique(np.concatenate([np.arange(min(25, K)), np.linspace(0, K - 1, 50, dtype=int), [K - 1]]))
        V_sub = V[:, idx_k]
        orc_sub = orc[idx_k]
    else:
        V_sub = V
        orc_sub = orc
    c_obj = np.zeros(n + 1, dtype=np.float64)
    c_obj[-1] = 1.0
    A_eq = np.zeros((1, n + 1), dtype=np.float64)
    A_eq[0, :n] = 1.0
    A_ub = np.hstack([-V_sub.T, -orc_sub[:, None]])
    b_ub = -orc_sub
    bounds = [(0.0, 1.0)] * n + [(0.0, 1.0)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[float(B)], bounds=bounds, method="highs")
    if not res.success or res.x is None:
        return None
    return np.argsort(res.x[:n], kind="mergesort")[-B:]


def select_rules(V: np.ndarray, ks: np.ndarray, B: int, use_milp: bool = True, fast_lp: bool = False):
    """Return dict of {linear, degree, minimax_k, minimax_milp} top-B index arrays."""
    orc = np.sort(V, axis=0)[-B:].sum(axis=0)
    sel_lin = np.argsort(V[:, -1], kind="mergesort")[-B:]
    sel_deg = np.argsort(V[:, 0], kind="mergesort")[-B:]
    best_r, best_k, sel_tk = 1e9, int(ks[0]), sel_deg
    for ki in range(len(ks)):
        cand = np.argsort(V[:, ki], kind="mergesort")[-B:]
        rr = rel_regret(V, orc, cand)
        if rr < best_r:
            best_r = rr
            best_k = int(ks[ki])
            sel_tk = cand
    if use_milp and best_r > 1e-6 and len(ks) > 1:
        try:
            sel_milp = solve_minimax_lp_round(V, B) if fast_lp else solve_minimax_milp(V, B, time_limit=0.5)
        except Exception:
            sel_milp = None
        if sel_milp is None or rel_regret(V, orc, sel_milp) > best_r + 1e-9:
            sel_milp = sel_tk
    else:
        sel_milp = sel_tk
    return (
        {
            "linear": sel_lin,
            "degree": sel_deg,
            "minimax_k": sel_tk,
            "minimax_milp": sel_milp,
        },
        orc,
        best_k,
    )


def strict_time_sir_batch(
    t: np.ndarray,
    u: np.ndarray,
    v: np.ndarray,
    n: int,
    beta: float,
    init_infected: np.ndarray,
    blocked: np.ndarray,
    rng: np.random.Generator,
) -> np.ndarray:
    """Vectorized strict-time propagation across S realizations simultaneously.
    init_infected, blocked: boolean arrays of shape (S, n).
    Returns array of shape (S,) with count of NEW infections in each realization."""
    inf = init_infected & (~blocked)
    n0 = inf.sum(axis=1)
    if len(t) == 0 or not inf.any():
        return np.zeros(len(n0), dtype=np.float64)
    splits = np.flatnonzero(np.diff(t) > 0) + 1
    starts = np.r_[0, splits]
    ends = np.r_[splits, len(t)]
    not_blk = ~blocked
    for a, b in zip(starts, ends):
        eu, ev = u[a:b], v[a:b]
        iu = inf[:, eu]
        iv = inf[:, ev]
        # Only transmit if target is susceptible AND not quarantined (source is already unblocked)
        m1 = iu & (~iv) & not_blk[:, ev]
        m2 = iv & (~iu) & not_blk[:, eu]
        if m1.any():
            r_idx, e_idx = np.nonzero(m1)
            hits = rng.random(len(r_idx)) < beta
            if hits.any():
                inf[r_idx[hits], ev[e_idx[hits]]] = True
        if m2.any():
            r_idx, e_idx = np.nonzero(m2)
            hits = rng.random(len(r_idx)) < beta
            if hits.any():
                inf[r_idx[hits], eu[e_idx[hits]]] = True
    return (inf.sum(axis=1) - n0).astype(np.float64)


def run_reactive_tracing(site_days: dict):
    """Experiment 1: Reactive post-exposure contact tracing after m index cases test positive."""
    method_order = ["linear", "degree", "minimax_k", "minimax_milp"]
    rows = []
    for site_name, days in site_days.items():
        pairs = [(days[k], days[k + 1]) for k in range(len(days) - 1)]
        if len(pairs) > 3:
            idx = np.linspace(0, len(pairs) - 1, 3, dtype=int)
            pairs = [pairs[k] for k in idx]

        for p_idx, ((d1, t1, u1r, v1r), (d2, t2, u2r, v2r)) in enumerate(pairs):
            nodes = np.unique(np.concatenate([u1r, v1r, u2r, v2r]))
            n = len(nodes)
            nmap = {int(nd): i for i, nd in enumerate(nodes)}
            u1 = np.array([nmap[int(x)] for x in u1r], dtype=np.int64)
            v1 = np.array([nmap[int(x)] for x in v1r], dtype=np.int64)
            u2 = np.array([nmap[int(x)] for x in u2r], dtype=np.int64)
            v2 = np.array([nmap[int(x)] for x in v2r], dtype=np.int64)

            a_all = np.concatenate([u1, v1])
            b_all = np.concatenate([v1, u1])
            ekeys, ecnts = np.unique(a_all * n + b_all, return_counts=True)
            esrc, edst = ekeys // n, ekeys % n
            active1 = np.unique(a_all)
            if len(active1) < 25:
                continue

            C1 = np.zeros((n, n), dtype=np.int32)
            C1[esrc, edst] = ecnts

            for m_cases in [5, 10]:
                if m_cases >= len(active1) // 3:
                    continue
                rng = stream("reactive", site_name, p_idx, m_cases)
                n_outbreaks = 40
                # Precompute outbreaks and priority sets across budgets
                outbreak_data = []
                for o_idx in range(n_outbreaks):
                    cases = rng.choice(active1, size=m_cases, replace=False)
                    case_mask = np.zeros(n, dtype=bool)
                    case_mask[cases] = True
                    subC = C1[:, cases].copy()
                    subC[case_mask] = 0
                    exposed = np.flatnonzero(subC.sum(axis=1) > 0)
                    if len(exposed) < 10:
                        continue
                    E_mat = subC[exposed]
                    ks = np.unique(np.concatenate(([1], E_mat[E_mat > 0])))
                    V_exp = np.minimum(E_mat[:, :, None], ks[None, None, :]).sum(axis=1).astype(np.float64)
                    outbreak_data.append((case_mask, exposed, E_mat, ks, V_exp))
                if not outbreak_data:
                    continue

                for frac in [0.10, 0.20, 0.30]:
                    # Pre-select methods for all valid outbreaks
                    valid = []
                    for case_mask, exposed, E_mat, ks, V_exp in outbreak_data:
                        B = max(2, int(round(frac * len(exposed))))
                        if B >= len(exposed):
                            continue
                        methods, orc_k, _ = select_rules(V_exp, ks, B, use_milp=True, fast_lp=True)
                        wregs = {m: 100.0 * rel_regret(V_exp, orc_k, methods[m]) for m in method_order}
                        valid.append((case_mask, exposed, E_mat, B, methods, wregs))
                    if not valid:
                        continue
                    M = len(valid)
                    reps = 4
                    for beta in [0.02, 0.05, 0.10, 0.20]:
                        # Build batched (5 * M * reps, n) arrays for ONE single vectorized pass over Day 2!
                        rb = stream("react_batch", site_name, p_idx, m_cases, int(frac * 100), beta)
                        init_list = []
                        blk_list = []
                        recalls = {m: [] for m in method_order}
                        wreg_acc = {m: [] for m in method_order}

                        for case_mask, exposed, E_mat, B, methods, wregs in valid:
                            p_per_source = 0.5 * (1.0 - (1.0 - beta) ** E_mat)
                            prob_het = 1.0 - np.prod(1.0 - p_per_source, axis=1)
                            orc_het = float(np.sort(prob_het)[-B:].sum())
                            for m in method_order:
                                recalls[m].append(100.0 * float(prob_het[methods[m]].sum()) / max(orc_het, 1e-12))
                                wreg_acc[m].append(wregs[m])

                            # Sample `reps` Day-1 secondary infection realizations
                            for _ in range(reps):
                                active_src = rb.random(m_cases) < 0.5
                                if not active_src.any():
                                    active_src[0] = True
                                trans = rb.random(E_mat.shape) < (1.0 - (1.0 - beta) ** E_mat)
                                inf_exp = (trans & active_src[None, :]).any(axis=1)
                                init_d2 = np.zeros(n, dtype=bool)
                                init_d2[exposed[inf_exp]] = True
                                # Arm 0: baseline (only index cases quarantined)
                                init_list.append(init_d2)
                                blk_list.append(case_mask)
                                # Arms 1..4: each prioritization rule
                                for m in method_order:
                                    init_list.append(init_d2)
                                    blk = case_mask.copy()
                                    blk[exposed[methods[m]]] = True
                                    blk_list.append(blk)

                        init_mat = np.stack(init_list)
                        blk_mat = np.stack(blk_list)
                        new_inf = strict_time_sir_batch(
                            t2, u2, v2, n, beta, init_mat, blk_mat,
                            stream("react_d2_sim", site_name, p_idx, m_cases, int(frac * 100), beta),
                        )
                        # Reshape (M * reps, 5)
                        res_mat = new_inf.reshape(M, reps, 5).mean(axis=1)
                        base_new = res_mat[:, 0]
                        for j_m, m in enumerate(method_order):
                            prev_new = base_new - res_mat[:, j_m + 1]
                            rows.append(
                                dict(
                                    site=site_name,
                                    pair_idx=p_idx,
                                    m_cases=m_cases,
                                    budget_frac=frac,
                                    beta=beta,
                                    method=m,
                                    worst_regret_pct=float(np.mean(wreg_acc[m])),
                                    recall_oracle_pct=float(np.mean(recalls[m])),
                                    base_day2_new=float(base_new.mean()),
                                    prevented_day2_new=float(prev_new.mean()),
                                    prevented_day2_pct=100.0 * float(prev_new.sum()) / max(float(base_new.sum()), 1e-12),
                                )
                            )
        print(f"  Exp 1 done: {site_name}", flush=True)
    return pd.DataFrame(rows)


def run_multiday_rolling(site_days: dict):
    """Experiment 2: Multi-day rolling contact histories (n=1..7 prior active days -> fixed target days)."""
    specs = [
        ("Malawi village", [1, 2, 3, 5, 7], 7),
        ("Workplace", [1, 2, 3, 5], 5),
        ("High school", [1, 2, 3], 3),
        ("Hospital ward", [1, 2, 3], 3),
    ]
    rows = []
    for site_name, n_list, start_target in specs:
        days = site_days[site_name]
        # Fixed target days from start_target to len(days)-1
        target_indices = list(range(start_target, len(days)))
        # Build global node mapping over the site
        all_u = np.concatenate([d[2] for d in days])
        all_v = np.concatenate([d[3] for d in days])
        nodes = np.unique(np.concatenate([all_u, all_v]))
        n_tot = len(nodes)
        nmap = {int(nd): i for i, nd in enumerate(nodes)}

        mapped_days = []
        for d_id, td, ud, vd in days:
            mapped_days.append(
                (
                    d_id,
                    td,
                    np.array([nmap[int(x)] for x in ud], dtype=np.int64),
                    np.array([nmap[int(x)] for x in vd], dtype=np.int64),
                )
            )

        for tgt in target_indices:
            _, t_tgt, u_tgt, v_tgt = mapped_days[tgt]
            active_tgt = np.unique(np.concatenate([u_tgt, v_tgt]))
            if len(active_tgt) < 15:
                continue
            for n_hist in n_list:
                # Pool the preceding n_hist active days
                u_tr = np.concatenate([mapped_days[k][2] for k in range(tgt - n_hist, tgt)])
                v_tr = np.concatenate([mapped_days[k][3] for k in range(tgt - n_hist, tgt)])
                ks, V_tr, _, _ = build_capacity_matrix(u_tr, v_tr, n_tot)
                n_act_tr = int((V_tr[:, 0] > 0).sum())
                for frac in [0.10, 0.20]:
                    B = max(2, int(round(frac * n_act_tr)))
                    methods, _, _ = select_rules(V_tr, ks, B, use_milp=True)
                    rng = stream("roll_seeds", site_name, tgt, int(frac * 100))
                    seeds = rng.choice(active_tgt, size=200, replace=True)
                    for beta in [0.02, 0.10]:
                        base_reach = strict_time_sir(
                            t_tgt, u_tgt, v_tgt, n_tot, beta,
                            np.zeros(n_tot, dtype=bool), seeds,
                            stream("roll_sir", site_name, tgt, int(frac * 100), beta, "none"),
                        )
                        for mname, sel in methods.items():
                            blk = np.zeros(n_tot, dtype=bool)
                            blk[sel] = True
                            iso_reach = strict_time_sir(
                                t_tgt, u_tgt, v_tgt, n_tot, beta,
                                blk, seeds,
                                stream("roll_sir", site_name, tgt, int(frac * 100), beta, mname),
                            )
                            rows.append(
                                dict(
                                    site=site_name,
                                    target_day=tgt,
                                    n_hist=n_hist,
                                    budget_frac=frac,
                                    beta=beta,
                                    method=mname,
                                    base_reach=base_reach,
                                    iso_reach=iso_reach,
                                    reduction_pct=100.0 * (base_reach - iso_reach) / max(base_reach, 1e-12),
                                )
                            )
    return pd.DataFrame(rows)


def run_budget_substitution(site_days: dict):
    """Experiment 3: Exact isolation/testing budget-substitution curves across all six human sites."""
    budgets = [0.02, 0.04, 0.06, 0.08, 0.10, 0.12, 0.14, 0.16, 0.18, 0.20, 0.25, 0.30]
    curve_rows = []
    for site_name, days in site_days.items():
        # Evaluate on up to 4 evenly spaced active days per site
        idx = np.linspace(0, len(days) - 1, min(4, len(days)), dtype=int)
        for d_pos in idx:
            d_id, td, udr, vdr = days[d_pos]
            nodes = np.unique(np.concatenate([udr, vdr]))
            n = len(nodes)
            nmap = {int(nd): i for i, nd in enumerate(nodes)}
            ud = np.array([nmap[int(x)] for x in udr], dtype=np.int64)
            vd = np.array([nmap[int(x)] for x in vdr], dtype=np.int64)
            ks, V, src_i, cnts = build_capacity_matrix(ud, vd, n)

            g1_02 = np.zeros(n)
            g1_10 = np.zeros(n)
            for ci, ki in zip(src_i, cnts):
                g1_02[ci] += 1.0 - (1.0 - 0.02) ** ki
                g1_10[ci] += 1.0 - (1.0 - 0.10) ** ki
            tot_g1_02 = float(g1_02.sum())
            tot_g1_10 = float(g1_10.sum())

            seeds = stream("bsub_seeds", site_name, d_id).integers(0, n, size=150)
            base_02 = strict_time_sir(td, ud, vd, n, 0.02, np.zeros(n, dtype=bool), seeds, stream("bsub", site_name, d_id, 2, "none"))
            base_10 = strict_time_sir(td, ud, vd, n, 0.10, np.zeros(n, dtype=bool), seeds, stream("bsub", site_name, d_id, 10, "none"))

            for frac in budgets:
                B = max(1, int(round(frac * n)))
                # Use minimax_k + exact MILP + linear + degree
                methods, _, _ = select_rules(V, ks, B, use_milp=True)
                for mname, sel in methods.items():
                    blk = np.zeros(n, dtype=bool)
                    blk[sel] = True
                    r02 = strict_time_sir(td, ud, vd, n, 0.02, blk, seeds, stream("bsub", site_name, d_id, 2, mname))
                    r10 = strict_time_sir(td, ud, vd, n, 0.10, blk, seeds, stream("bsub", site_name, d_id, 10, mname))
                    curve_rows.append(
                        dict(
                            site=site_name,
                            day=d_id,
                            budget_frac=frac,
                            method=mname,
                            g1_share_02_pct=100.0 * float(g1_02[sel].sum()) / max(tot_g1_02, 1e-12),
                            g1_share_10_pct=100.0 * float(g1_10[sel].sum()) / max(tot_g1_10, 1e-12),
                            sir_red_02_pct=100.0 * (base_02 - r02) / max(base_02, 1e-12),
                            sir_red_10_pct=100.0 * (base_10 - r10) / max(base_10, 1e-12),
                        )
                    )
    cdf = pd.DataFrame(curve_rows)

    # Invert monotone site-mean curves to find exact budget B_mm matching linear at B_lin in {10%, 20%}
    sav_rows = []
    mean_c = cdf.groupby(["site", "method", "budget_frac"]).mean(numeric_only=True).reset_index()
    for site_name in mean_c.site.unique():
        sub = mean_c[mean_c.site == site_name]
        for metric in ["g1_share_02_pct", "g1_share_10_pct", "sir_red_02_pct", "sir_red_10_pct"]:
            lin = sub[sub.method == "linear"].sort_values("budget_frac")
            for mname in ["minimax_k", "minimax_milp"]:
                mm = sub[sub.method == mname].sort_values("budget_frac")
                xs = mm.budget_frac.to_numpy()
                ys = np.maximum.accumulate(mm[metric].to_numpy())
                for b_lin in [0.10, 0.20]:
                    target = float(lin.loc[np.isclose(lin.budget_frac, b_lin), metric].iloc[0])
                    if target <= ys[0]:
                        b_eq = float(xs[0])
                    elif target >= ys[-1]:
                        b_eq = float(xs[-1])
                    else:
                        b_eq = float(np.interp(target, ys, xs))
                    sav_rows.append(
                        dict(
                            site=site_name,
                            metric=metric,
                            method=mname,
                            linear_budget_pct=b_lin * 100.0,
                            linear_value_pct=target,
                            matched_budget_pct=b_eq * 100.0,
                            budget_saved_pct=100.0 * (1.0 - b_eq / b_lin),
                        )
                    )
    return cdf, pd.DataFrame(sav_rows)


def run_facility_audit(site_days: dict):
    """Experiment 4: Pre-outbreak facility audit linking rank-tail concentration L(k) to linear tracing regret."""
    rows = []
    for site_name, days in site_days.items():
        for d_id, td, udr, vdr in days:
            nodes = np.unique(np.concatenate([udr, vdr]))
            n = len(nodes)
            if n < 20:
                continue
            nmap = {int(nd): i for i, nd in enumerate(nodes)}
            ud = np.array([nmap[int(x)] for x in udr], dtype=np.int64)
            vd = np.array([nmap[int(x)] for x in vdr], dtype=np.int64)
            ks, V, _, cnts = build_capacity_matrix(ud, vd, n)
            M = float(cnts.sum())
            L1 = float(np.maximum(cnts - 1, 0).sum() / M)
            L5 = float(np.maximum(cnts - 5, 0).sum() / M)
            L10 = float(np.maximum(cnts - 10, 0).sum() / M)
            mean_mult = float(cnts.mean())
            cv_mult = float(cnts.std() / max(mean_mult, 1e-12))
            # Gini of dyad multiplicities
            sc = np.sort(cnts.astype(np.float64))
            idx_g = np.arange(1, len(sc) + 1)
            gini = float((2.0 * np.sum(idx_g * sc) / (len(sc) * sc.sum())) - (len(sc) + 1.0) / len(sc))
            # Node-level rank divergence between linear volume and distinct degree
            rho_ld = float(stats.spearmanr(V[:, -1], V[:, 0]).statistic)
            rank_div = 1.0 - rho_ld

            B10 = max(2, int(round(0.10 * n)))
            orc10 = np.sort(V, axis=0)[-B10:].sum(axis=0)
            sel_lin = np.argsort(V[:, -1])[-B10:]
            sel_deg = np.argsort(V[:, 0])[-B10:]
            lin_reg10 = 100.0 * rel_regret(V, orc10, sel_lin)
            deg_reg10 = 100.0 * rel_regret(V, orc10, sel_deg)
            best_r = min(rel_regret(V, orc10, np.argsort(V[:, ki])[-B10:]) for ki in range(len(ks)))
            rows.append(
                dict(
                    site=site_name,
                    day=d_id,
                    n_nodes=n,
                    n_dyads=len(cnts),
                    mean_mult=mean_mult,
                    cv_mult=cv_mult,
                    gini_mult=gini,
                    L1=L1,
                    L5=L5,
                    L10=L10,
                    rank_div=rank_div,
                    linear_regret10_pct=lin_reg10,
                    degree_regret10_pct=deg_reg10,
                    minimax_k_regret10_pct=100.0 * best_r,
                )
            )
    return pd.DataFrame(rows)


def main():
    default_cache = REPO.parent / "human_proximity_cache"
    cache_dir = Path(os.environ.get("HUMAN_PROXIMITY_DIR", str(default_cache))).resolve()
    site_days = {}
    for site_name, fn, _ in SITES:
        t, u, v = load_sociopatterns(cache_dir, fn)
        site_days[site_name] = split_active_days(t, u, v, min_edges=500)

    print("Running Exp 1: Reactive post-exposure contact tracing...", flush=True)
    react_df = run_reactive_tracing(site_days)
    react_df.to_csv(DATA / "reactive_tracing.csv", index=False)

    print("Running Exp 2: Multi-day rolling contact histories...", flush=True)
    roll_df = run_multiday_rolling(site_days)
    roll_df.to_csv(DATA / "multiday_rolling.csv", index=False)

    print("Running Exp 3: Isolation budget-substitution curves...", flush=True)
    bcurve_df, bsav_df = run_budget_substitution(site_days)
    bcurve_df.to_csv(DATA / "budget_substitution.csv", index=False)
    bsav_df.to_csv(DATA / "budget_savings.csv", index=False)

    print("Running Exp 4: Pre-outbreak facility audit...", flush=True)
    audit_df = run_facility_audit(site_days)
    audit_df.to_csv(DATA / "facility_audit.csv", index=False)

    # Print crisp summaries
    print("\n=== EXP 1: Reactive Contact Tracing (m=10 cases, B=20% exposed, equal-site mean) ===")
    r_sub = react_df.query("m_cases == 10 and budget_frac == 0.20")
    r_agg = (
        r_sub.groupby(["beta", "site", "method"])[["worst_regret_pct", "recall_oracle_pct", "prevented_day2_new"]]
        .mean()
        .groupby(["beta", "method"])
        .mean()
        .round(2)
    )
    print(r_agg.to_string())

    print("\n=== EXP 2: Multi-day rolling history (B=10%, beta=0.10, fixed held-out target days) ===")
    m_sub = roll_df.query("budget_frac == 0.10 and beta == 0.10")
    print(
        m_sub.groupby(["site", "n_hist", "method"])["reduction_pct"]
        .mean()
        .unstack()[["linear", "degree", "minimax_k", "minimax_milp"]]
        .round(2)
        .to_string()
    )

    print("\n=== EXP 3: Budget saved (%) by MILP vs Linear at B_lin = 20% ===")
    bs20 = bsav_df.query("method == 'minimax_milp' and linear_budget_pct == 20.0")
    print(bs20.pivot(index="site", columns="metric", values="budget_saved_pct").round(1).to_string())

    print("\n=== EXP 4: Pre-outbreak facility audit (site means & day-level Pearson r with linear regret) ===")
    asite = audit_df.groupby("site")[["L1", "L5", "L10", "gini_mult", "rank_div", "linear_regret10_pct", "minimax_k_regret10_pct"]].mean().sort_values("linear_regret10_pct", ascending=False)
    print(asite.round(3).to_string())
    corrs = {}
    for col in ["L1", "L5", "L10", "gini_mult", "rank_div", "mean_mult"]:
        r_day = float(audit_df[col].corr(audit_df["linear_regret10_pct"]))
        r_site = float(asite[col].corr(asite["linear_regret10_pct"])) if col in asite.columns else np.nan
        corrs[col] = dict(day_r=round(r_day, 3), site_r=round(r_site, 3) if np.isfinite(r_site) else None)
    print("Correlations with linear worst-case regret:", corrs)

    summary = dict(
        reactive_m10_b20=r_agg.reset_index().to_dict(orient="records"),
        budget_saved_b20_milp=bs20.pivot(index="site", columns="metric", values="budget_saved_pct").round(2).to_dict(),
        audit_site_means=asite.round(4).reset_index().to_dict(orient="records"),
        audit_correlations=corrs,
    )
    (DATA / "contact_tracing_operational_summary.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
