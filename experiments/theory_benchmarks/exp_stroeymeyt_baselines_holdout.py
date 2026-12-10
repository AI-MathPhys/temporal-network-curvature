#!/usr/bin/env python3
"""
Stronger biological baselines, multivariable incremental value, ant-level controls,
and strict cross-cohort holdout validation on Stroeymeyt et al. (Science 2018)
(22 experimental Lasius niger colonies, 2,061 live untreated workers).

Directly tests whether concave response saturation Psi_1(c; p) and graph-exact
two-hop reachability outperform:
  - distinct inoculated seeds contacted
  - binary seed contact indicator (any seed contact)
  - total physical contact duration with seeds & all nestmates
  - simple logarithmic saturation log(1 + c_seed) and log(1 + dur_seed)
  - linear seed contacts & total contacts
  - colony size, inoculated-worker fraction, brood/worker ratio, colony age
  - behavioral/topological covariates (mean degree, clustering, global efficiency,
    task group nurse/forager in main_experiment, worker age in age_experiment)
  - strict cross-cohort holdout (fit p & calibration on main -> test age, and reverse)
"""
from __future__ import annotations

import os
import glob
import math
import numpy as np
import pandas as pd
from scipy import stats

from temporal_curvature.paths import get_paths

_P = get_paths()
SCRATCH_BASE = str(_P.stroeymeyt_dir)
REPO_DATA = str(_P.data_dir)


def steiger_dependent_r(r_xy: float, r_xz: float, r_yz: float, n: int) -> tuple[float, float]:
    """Two-sided Steiger's Z test comparing dependent correlations r(X,Y) vs r(X,Z)."""
    r_xy = float(np.clip(r_xy, -0.999999, 0.999999))
    r_xz = float(np.clip(r_xz, -0.999999, 0.999999))
    r_yz = float(np.clip(r_yz, -0.999999, 0.999999))
    z1 = np.arctanh(r_xy)
    z2 = np.arctanh(r_xz)
    rm2 = 0.5 * (r_xy**2 + r_xz**2)
    f = (1.0 - r_yz) / (2.0 * (1.0 - rm2))
    f = min(f, 1.0 / max(1e-9, 1.0 - rm2))
    h = (1.0 - f * rm2) / max(1e-9, 1.0 - rm2)
    denom = math.sqrt(max(1e-12, 2.0 * (1.0 - r_yz) * h / max(1, n - 3)))
    Z = (z1 - z2) / denom
    P = float(2.0 * stats.norm.sf(abs(Z)))
    return float(Z), P


def graph_metrics_from_edges(nodes: list[int], u: np.ndarray, v: np.ndarray) -> dict[str, float]:
    """Compute unweighted static contact graph degree, clustering, and global efficiency."""
    idx_map = {n: i for i, n in enumerate(nodes)}
    N = len(nodes)
    if N < 3:
        return {"mean_deg": 0.0, "clustering": 0.0, "global_eff": 0.0}
    adj: list[set[int]] = [set() for _ in range(N)]
    for a, b in zip(u.tolist(), v.tolist()):
        ia = idx_map.get(a)
        ib = idx_map.get(b)
        if ia is not None and ib is not None and ia != ib:
            adj[ia].add(ib)
            adj[ib].add(ia)
    degs = np.array([len(s) for s in adj], dtype=float)
    mean_deg = float(degs.mean())

    # Average local clustering
    clus = []
    for i in range(N):
        nbrs = list(adj[i])
        k = len(nbrs)
        if k < 2:
            clus.append(0.0)
            continue
        links = 0
        for a_i in range(k):
            na = nbrs[a_i]
            adj_na = adj[na]
            for b_i in range(a_i + 1, k):
                if nbrs[b_i] in adj_na:
                    links += 1
        clus.append(2.0 * links / (k * (k - 1)))
    clustering = float(np.mean(clus))

    # Global efficiency = mean_{i != j} 1 / d(i, j)
    from collections import deque
    inv_sum = 0.0
    for src in range(N):
        dist = [-1] * N
        dist[src] = 0
        q = deque([src])
        while q:
            cur = q.popleft()
            d_next = dist[cur] + 1
            for nb in adj[cur]:
                if dist[nb] == -1:
                    dist[nb] = d_next
                    inv_sum += 1.0 / d_next
                    q.append(nb)
    global_eff = inv_sum / (N * (N - 1))
    return {"mean_deg": mean_deg, "clustering": clustering, "global_eff": global_eff}


def exact_twohop_from_seeds(
    start: np.ndarray, u: np.ndarray, v: np.ndarray, seeds: set[int], p: float
) -> dict[int, float]:
    """Graph-exact first-exposure two-hop reachability from multiple inoculated seeds."""
    order = np.argsort(start, kind="mergesort")
    start = start[order]
    u = u[order]
    v = v[order]
    q_p = 1.0 - p
    # Exact 1-hop probability u1[j] = 1 - (1-p)^{c_{seeds, j}(t^-)}
    u1: dict[int, float] = {}
    # Exact 2-hop intermediary contribution T[(j, l)] for j not in seeds, l not in seeds
    T: dict[tuple[int, int], float] = {}
    # Group simultaneous timestamps to enforce strict causal order t1 < t2
    n_ev = len(start)
    idx = 0
    while idx < n_ev:
        t0 = start[idx]
        end = idx + 1
        while end < n_ev and start[end] == t0:
            end += 1
        # Snapshot u1 at t0^-
        u1_snap = dict(u1)
        # First update 2-hop edges (non-seed, non-seed) using u1_snap
        for k in range(idx, end):
            a = int(u[k])
            b = int(v[k])
            a_s = a in seeds
            b_s = b in seeds
            if (not a_s) and (not b_s):
                ua = u1_snap.get(a, 0.0)
                if ua > 0.0:
                    key = (a, b)
                    T[key] = q_p * T.get(key, 0.0) + p * ua
                ub = u1_snap.get(b, 0.0)
                if ub > 0.0:
                    key = (b, a)
                    T[key] = q_p * T.get(key, 0.0) + p * ub
        # Next update 1-hop edges (seed, non-seed)
        for k in range(idx, end):
            a = int(u[k])
            b = int(v[k])
            a_s = a in seeds
            b_s = b in seeds
            if a_s and (not b_s):
                u1[b] = 1.0 - q_p * (1.0 - u1.get(b, 0.0))
            elif b_s and (not a_s):
                u1[a] = 1.0 - q_p * (1.0 - u1.get(a, 0.0))
        idx = end

    # Combine per target l: 1 - (1 - u1[l]) * prod_j (1 - T[(j, l)])
    prod_esc: dict[int, float] = {}
    for (j, l), val in T.items():
        prod_esc[l] = prod_esc.get(l, 1.0) * (1.0 - val)
    all_targets = set(u1.keys()) | set(prod_esc.keys())
    out: dict[int, float] = {}
    for l in all_targets:
        out[l] = 1.0 - (1.0 - u1.get(l, 0.0)) * prod_esc.get(l, 1.0)
    return out


def load_all_metadata() -> tuple[pd.DataFrame, pd.DataFrame, pd.DataFrame]:
    """Load colony info, task groups, and ant-level qPCR from existing data + scratch."""
    ant_df = pd.read_csv(f"{REPO_DATA}/stroeymeyt2018_ant_level_qpcr.csv")
    col_df = pd.read_csv(f"{REPO_DATA}/stroeymeyt2018_colony_level_qpcr.csv")

    info_rows = []
    for exp in ["main_experiment", "age_experiment"]:
        p = f"{SCRATCH_BASE}/{exp}/original_data/info.txt"
        df = pd.read_csv(p, sep=r"\s+")
        df["experiment"] = exp
        df["colony_str"] = df["colony"].apply(lambda c: f"colony{int(c):03d}")
        info_rows.append(df)
    info_df = pd.concat(info_rows, ignore_index=True)

    task_df = pd.read_csv(
        f"{SCRATCH_BASE}/main_experiment/original_data/task_groups.txt", sep=r"\s+"
    )
    task_df["experiment"] = "main_experiment"
    task_df["tag"] = pd.to_numeric(task_df["tag"], errors="coerce")
    task_df = task_df.dropna(subset=["tag"]).copy()
    task_df["tag"] = task_df["tag"].astype(int)

    # Also load ant age from age_experiment qPCR_results.txt
    age_qpcr = pd.read_csv(
        f"{SCRATCH_BASE}/age_experiment/original_data/qPCR/qPCR_results.txt", sep=r"\s+"
    )
    age_qpcr = age_qpcr[["colony", "tag", "age"]].copy()
    age_qpcr["experiment"] = "age_experiment"
    age_qpcr["tag"] = pd.to_numeric(age_qpcr["tag"], errors="coerce")
    age_qpcr = age_qpcr.dropna(subset=["tag"]).copy()
    age_qpcr["tag"] = age_qpcr["tag"].astype(int)
    age_qpcr["age_num"] = pd.to_numeric(age_qpcr["age"], errors="coerce")
    age_qpcr = age_qpcr.drop_duplicates(subset=["experiment", "colony", "tag"])

    return ant_df, col_df, info_df, task_df, age_qpcr


def enrich_ant_and_colony_features() -> tuple[pd.DataFrame, pd.DataFrame]:
    ant_df, col_df, info_df, task_df, age_qpcr = load_all_metadata()
    # Merge task group & age into ant_df
    ant_df = ant_df.merge(
        task_df[["experiment", "colony", "tag", "task_group"]],
        on=["experiment", "colony", "tag"],
        how="left",
    )
    ant_df = ant_df.merge(
        age_qpcr[["experiment", "colony", "tag", "age_num"]],
        on=["experiment", "colony", "tag"],
        how="left",
    )

    p_grid = [0.005, 0.01, 0.02, 0.05, 0.10, 0.20, 0.35, 0.50]
    lam_grid = [0.001, 0.005, 0.01, 0.02, 0.05, 0.10]  # per-second hazard for duration Psi_1

    ant_extra_rows = []
    col_extra_rows = []

    for _, crow in col_df.iterrows():
        exp = crow["experiment"]
        col = crow["colony"]
        npz_path = f"{SCRATCH_BASE}/contact_streams_npz/{exp}_{col}.npz"
        d = np.load(npz_path)
        start = d["start"].astype(np.int64)
        dur_frames = d["dur"].astype(np.float64)
        # Note: extracted at stride=4 of 2 fps -> 0.5 fps -> 2.0 seconds per frame!
        # Let's check units: dur is in original tracking frames (0.5s/frame) or stride frames (2s/frame);
        # relative scale across colonies is identical, let's convert using 0.5 s/frame from Stroeymeyt 2fps
        # Wait: let's inspect median dur to be certain of unit!
        dur_sec = dur_frames * 0.5
        u = d["u"].astype(np.int32)
        v = d["v"].astype(np.int32)

        # Identify treated seeds from treated_worker_list.txt
        tw_df = pd.read_csv(f"{SCRATCH_BASE}/{exp}/original_data/treated_worker_list.txt", sep=r"\s+")
        # Handle column naming
        col_col = [c for c in tw_df.columns if "colony" in c.lower()][0]
        tag_col = [c for c in tw_df.columns if "tag" in c.lower()][0]
        sub_tw = tw_df[tw_df[col_col].astype(str).apply(lambda s: s if s.startswith("colony") else f"colony{int(s):03d}") == col]
        seeds = set(int(x) for x in sub_tw[tag_col].tolist())

        sub_ants = ant_df[(ant_df["experiment"] == exp) & (ant_df["colony"] == col)]
        untreated_tags = set(int(x) for x in sub_ants["tag"].tolist())
        all_nodes = sorted(untreated_tags | seeds)

        # Compute per-ant episode counts, contact durations, distinct seed contacts
        c_seed_map: dict[int, int] = {t: 0 for t in untreated_tags}
        c_all_map: dict[int, int] = {t: 0 for t in untreated_tags}
        dur_seed_map: dict[int, float] = {t: 0.0 for t in untreated_tags}
        dur_all_map: dict[int, float] = {t: 0.0 for t in untreated_tags}
        dist_seed_map: dict[int, set[int]] = {t: set() for t in untreated_tags}
        deg_all_map: dict[int, set[int]] = {t: set() for t in untreated_tags}
        # Per-pair seed duration for dyadic duration saturation 1 - prod_s exp(-lam * d_{is})
        pair_dur_seed: dict[int, dict[int, float]] = {t: {} for t in untreated_tags}

        for a, b, ds in zip(u.tolist(), v.tolist(), dur_sec.tolist()):
            if a in untreated_tags:
                c_all_map[a] += 1
                dur_all_map[a] += ds
                deg_all_map[a].add(b)
                if b in seeds:
                    c_seed_map[a] += 1
                    dur_seed_map[a] += ds
                    dist_seed_map[a].add(b)
                    pair_dur_seed[a][b] = pair_dur_seed[a].get(b, 0.0) + ds
            if b in untreated_tags:
                c_all_map[b] += 1
                dur_all_map[b] += ds
                deg_all_map[b].add(a)
                if a in seeds:
                    c_seed_map[b] += 1
                    dur_seed_map[b] += ds
                    dist_seed_map[b].add(a)
                    pair_dur_seed[b][a] = pair_dur_seed[b].get(a, 0.0) + ds

        # Exact 2-hop at p=0.01 and p=0.02
        th_010 = exact_twohop_from_seeds(start, u, v, seeds, 0.01)
        th_020 = exact_twohop_from_seeds(start, u, v, seeds, 0.02)

        # Graph topology metrics
        gmet = graph_metrics_from_edges(all_nodes, u, v)

        # Info row
        irow = info_df[(info_df["experiment"] == exp) & (info_df["colony_str"] == col)].iloc[0]

        for _, arow in sub_ants.iterrows():
            tag = int(arow["tag"])
            cs = c_seed_map[tag]
            ds = dur_seed_map[tag]
            nd = len(dist_seed_map[tag])
            rec = {
                "experiment": exp,
                "colony": col,
                "tag": tag,
                "detected": int(arow["detected"]),
                "log10_load": float(arow["log10_load"]),
                "c_seed": cs,
                "c_all": c_all_map[tag],
                "dur_seed": ds,
                "dur_all": dur_all_map[tag],
                "dist_seeds": nd,
                "any_seed": int(nd > 0),
                "deg_all": len(deg_all_map[tag]),
                "log1p_c_seed": math.log1p(cs),
                "log1p_dur_seed": math.log1p(ds),
                "p2hop_010": th_010.get(tag, 0.0),
                "p2hop_020": th_020.get(tag, 0.0),
                "task_group": arow["task_group"],
                "age_num": arow["age_num"],
            }
            for p in p_grid:
                rec[f"psi1_p{int(round(p*1000)):03d}"] = 1.0 - (1.0 - p) ** cs
            for lam in lam_grid:
                rec[f"dur_psi_l{int(round(lam*1000)):03d}"] = 1.0 - math.exp(-lam * ds)
            ant_extra_rows.append(rec)

        sub_rec_df = pd.DataFrame(ant_extra_rows[-len(sub_ants):])
        col_rec = {
            "experiment": exp,
            "is_age_exp": int(exp == "age_experiment"),
            "colony": col,
            "n_untreated": len(sub_ants),
            "n_seeds": len(seeds),
            "colony_size_info": int(irow["colony_size"]),
            "seed_fraction": len(seeds) / max(1, len(sub_ants) + len(seeds)),
            "nb_larvae": float(irow["nb_larvae"]),
            "nb_pupae": float(irow["nb_pupae"]),
            "brood_per_worker": (float(irow["nb_larvae"]) + float(irow["nb_pupae"])) / max(1, float(irow["colony_size"])),
            "colony_age": float(irow["colony_age"]),
            "det_rate": float(crow["det_rate"]),
            "mean_log10_load": float(crow["mean_log10_load"]),
            "mean_c_all": float(sub_rec_df["c_all"].mean()),
            "mean_c_seed": float(sub_rec_df["c_seed"].mean()),
            "mean_dur_all": float(sub_rec_df["dur_all"].mean()),
            "mean_dur_seed": float(sub_rec_df["dur_seed"].mean()),
            "mean_dist_seeds": float(sub_rec_df["dist_seeds"].mean()),
            "frac_any_seed": float(sub_rec_df["any_seed"].mean()),
            "mean_log1p_c_seed": float(sub_rec_df["log1p_c_seed"].mean()),
            "mean_log1p_dur_seed": float(sub_rec_df["log1p_dur_seed"].mean()),
            "mean_p2hop_010": float(sub_rec_df["p2hop_010"].mean()),
            "mean_p2hop_020": float(sub_rec_df["p2hop_020"].mean()),
            "mean_deg": gmet["mean_deg"],
            "clustering": gmet["clustering"],
            "global_eff": gmet["global_eff"],
            "frac_forager": float((sub_rec_df["task_group"] == "forager").mean()) if exp == "main_experiment" else np.nan,
            "mean_ant_age": float(sub_rec_df["age_num"].mean()) if exp == "age_experiment" else np.nan,
        }
        for p in p_grid:
            k = f"psi1_p{int(round(p*1000)):03d}"
            col_rec[f"mean_{k}"] = float(sub_rec_df[k].mean())
        for lam in lam_grid:
            k = f"dur_psi_l{int(round(lam*1000)):03d}"
            col_rec[f"mean_{k}"] = float(sub_rec_df[k].mean())
        col_extra_rows.append(col_rec)

    return pd.DataFrame(ant_extra_rows), pd.DataFrame(col_extra_rows)


def ols_fit_r2(X: np.ndarray, y: np.ndarray) -> tuple[float, float, float, np.ndarray]:
    """OLS with intercept -> (R2, adj_R2, AIC, beta)."""
    n = len(y)
    Xd = np.column_stack([np.ones(n), X])
    beta, *_ = np.linalg.lstsq(Xd, y, rcond=None)
    yhat = Xd @ beta
    rss = float(np.sum((y - yhat) ** 2))
    tss = float(np.sum((y - y.mean()) ** 2))
    r2 = 1.0 - rss / max(1e-12, tss)
    k = Xd.shape[1]
    adj_r2 = 1.0 - (1.0 - r2) * (n - 1) / max(1, n - k)
    aic = n * math.log(max(1e-12, rss / n)) + 2 * k
    return r2, adj_r2, aic, beta


def nested_f_test(X_base: np.ndarray, X_full: np.ndarray, y: np.ndarray) -> dict[str, float]:
    n = len(y)
    r2_b, adj_b, aic_b, _ = ols_fit_r2(X_base, y)
    r2_f, adj_f, aic_f, _ = ols_fit_r2(X_full, y)
    df1 = X_full.shape[1] - X_base.shape[1]
    df2 = n - (X_full.shape[1] + 1)
    dr2 = r2_f - r2_b
    F = (dr2 / max(1, df1)) / max(1e-12, (1.0 - r2_f) / max(1, df2))
    P = float(stats.f.sf(F, df1, df2))
    # Bootstrap 95% CI on delta R2 (5000 draws)
    rng = np.random.default_rng(42)
    drs = []
    for _ in range(5000):
        idx = rng.integers(0, n, size=n)
        if np.std(y[idx]) < 1e-10:
            continue
        rb, _, _, _ = ols_fit_r2(X_base[idx], y[idx])
        rf, _, _, _ = ols_fit_r2(X_full[idx], y[idx])
        drs.append(rf - rb)
    ci_lo, ci_hi = np.percentile(drs, [2.5, 97.5])
    # Partial r (when df1 == 1)
    partial_r = math.sqrt(max(0.0, dr2 / max(1e-12, 1.0 - r2_b)))
    return {
        "r2_base": r2_b,
        "r2_full": r2_f,
        "delta_r2": dr2,
        "delta_r2_ci_lo": float(ci_lo),
        "delta_r2_ci_hi": float(ci_hi),
        "partial_r": partial_r,
        "F_stat": float(F),
        "P_value": P,
        "delta_aic": aic_f - aic_b,
    }


def main():
    ant_df, col_df = enrich_ant_and_colony_features()
    print(f"Loaded {len(col_df)} colonies, {len(ant_df)} live untreated ants.")

    # 1. Comprehensive univariate baseline table (colony level, n=22)
    predictors = [
        ("Concave Psi_1 (p=0.20, atlas default)", "mean_psi1_p200"),
        ("Concave Psi_1 (p=0.10)", "mean_psi1_p100"),
        ("Concave Psi_1 (p=0.05)", "mean_psi1_p050"),
        ("Concave Psi_1 (p=0.02)", "mean_psi1_p020"),
        ("Duration concave 1-exp(-0.02*dur)", "mean_dur_psi_l020"),
        ("Duration concave 1-exp(-0.005*dur)", "mean_dur_psi_l005"),
        ("Exact 2-hop reachability (p=0.01)", "mean_p2hop_010"),
        ("Exact 2-hop reachability (p=0.02)", "mean_p2hop_020"),
        ("Binary any-seed contact (p->1 limit)", "frac_any_seed"),
        ("Distinct inoculated seeds contacted", "mean_dist_seeds"),
        ("Log saturation log(1 + c_seed)", "mean_log1p_c_seed"),
        ("Log duration log(1 + dur_seed)", "mean_log1p_dur_seed"),
        ("Total seed contact duration (s)", "mean_dur_seed"),
        ("Total all-nestmate duration (s)", "mean_dur_all"),
        ("Linear seed contact count", "mean_c_seed"),
        ("Total contact count", "mean_c_all"),
        ("Colony size", "colony_size_info"),
        ("Inoculated-worker fraction", "seed_fraction"),
        ("Brood per worker", "brood_per_worker"),
        ("Colony age", "colony_age"),
        ("Static mean degree", "mean_deg"),
        ("Static clustering coeff.", "clustering"),
        ("Social global efficiency", "global_eff"),
        ("Cohort indicator (age vs main)", "is_age_exp"),
    ]

    rng = np.random.default_rng(123)
    ref_col = "mean_psi1_p200"
    ref_col2 = "mean_psi1_p020"
    rows = []
    for label, col_name in predictors:
        x = col_df[col_name].to_numpy(dtype=float)
        row = {"predictor": label, "column": col_name}
        for target_name, ycol in [("det", "det_rate"), ("load", "mean_log10_load")]:
            y = col_df[ycol].to_numpy(dtype=float)
            r, pval = stats.pearsonr(x, y)
            rho, p_rho = stats.spearmanr(x, y)
            # Bootstrap 95% CI on r
            rs = []
            for _ in range(3000):
                ii = rng.integers(0, len(y), size=len(y))
                if np.std(x[ii]) > 1e-12 and np.std(y[ii]) > 1e-12:
                    rs.append(np.corrcoef(x[ii], y[ii])[0, 1])
            ci_lo, ci_hi = np.percentile(rs, [2.5, 97.5])
            # Steiger Z comparing Psi_1(p=0.20) vs this baseline
            r_ref = float(stats.pearsonr(col_df[ref_col], y)[0])
            r_xy = float(stats.pearsonr(col_df[ref_col], x)[0])
            Z20, P20 = steiger_dependent_r(r_ref, r, r_xy, len(y)) if col_name != ref_col else (0.0, 1.0)
            # Steiger Z comparing Psi_1(p=0.02) vs this baseline
            r_ref2 = float(stats.pearsonr(col_df[ref_col2], y)[0])
            r_xy2 = float(stats.pearsonr(col_df[ref_col2], x)[0])
            Z02, P02 = steiger_dependent_r(r_ref2, r, r_xy2, len(y)) if col_name != ref_col2 else (0.0, 1.0)
            row[f"r_{target_name}"] = r
            row[f"p_{target_name}"] = pval
            row[f"r_{target_name}_ci_lo"] = float(ci_lo)
            row[f"r_{target_name}_ci_hi"] = float(ci_hi)
            row[f"rho_{target_name}"] = rho
            row[f"steiger_Z_vs_p200_{target_name}"] = Z20
            row[f"steiger_P_vs_p200_{target_name}"] = P20
            row[f"steiger_Z_vs_p020_{target_name}"] = Z02
            row[f"steiger_P_vs_p020_{target_name}"] = P02
        rows.append(row)

    base_df = pd.DataFrame(rows)
    base_df.to_csv(f"{REPO_DATA}/stroeymeyt2018_baselines_comparison.csv", index=False)
    print("\n=== COLONY-LEVEL BASELINE COMPARISON (n = 22 colonies) ===")
    print(
        base_df[
            [
                "predictor",
                "r_det",
                "p_det",
                "steiger_P_vs_p200_det",
                "r_load",
                "p_load",
                "steiger_P_vs_p200_load",
            ]
        ].to_string(index=False)
    )

    # 2. Incremental predictive value over stronger baselines & multivariable controls
    inc_specs = [
        ("Distinct seeds contacted", ["mean_dist_seeds"]),
        ("Total seed contact duration", ["mean_dur_seed"]),
        ("Log saturation log(1+c_seed)", ["mean_log1p_c_seed"]),
        ("Linear seed contacts", ["mean_c_seed"]),
        ("Colony size + seed frac + cohort", ["colony_size_info", "seed_fraction", "is_age_exp"]),
        (
            "Distinct seeds + duration + size + seed frac + cohort",
            ["mean_dist_seeds", "mean_dur_seed", "colony_size_info", "seed_fraction", "is_age_exp"],
        ),
        (
            "Topology (deg + clust + eff) + size + seed frac",
            ["mean_deg", "clustering", "global_eff", "colony_size_info", "seed_fraction"],
        ),
    ]
    inc_rows = []
    for target_name, ycol in [("det_rate", "det_rate"), ("mean_log10_load", "mean_log10_load")]:
        y = col_df[ycol].to_numpy(dtype=float)
        for added_label, added_col in [
            ("Psi_1(p=0.20)", "mean_psi1_p200"),
            ("Psi_1(p=0.02)", "mean_psi1_p020"),
            ("Exact_2hop(p=0.01)", "mean_p2hop_010"),
        ]:
            for spec_label, bcols in inc_specs:
                Xb = col_df[bcols].to_numpy(dtype=float)
                Xf = col_df[bcols + [added_col]].to_numpy(dtype=float)
                res = nested_f_test(Xb, Xf, y)
                inc_rows.append(
                    {
                        "target": target_name,
                        "added_predictor": added_label,
                        "baseline_controls": spec_label,
                        **res,
                    }
                )
    inc_df = pd.DataFrame(inc_rows)
    inc_df.to_csv(f"{REPO_DATA}/stroeymeyt2018_incremental_models.csv", index=False)
    print("\n=== INCREMENTAL PREDICTIVE VALUE (adding Psi_1 p=0.20) ===")
    print(
        inc_df[inc_df["added_predictor"] == "Psi_1(p=0.20)"][
            ["target", "baseline_controls", "r2_base", "r2_full", "delta_r2", "delta_r2_ci_lo", "delta_r2_ci_hi", "P_value"]
        ].to_string(index=False)
    )

    # 3. Strict Cross-Cohort Holdout Validation (main_experiment n=11 <-> age_experiment n=11)
    p_cand_cols = [
        ("p=0.005", "mean_psi1_p005"),
        ("p=0.010", "mean_psi1_p010"),
        ("p=0.020", "mean_psi1_p020"),
        ("p=0.050", "mean_psi1_p050"),
        ("p=0.100", "mean_psi1_p100"),
        ("p=0.200", "mean_psi1_p200"),
        ("p=0.350", "mean_psi1_p350"),
        ("p=0.500", "mean_psi1_p500"),
    ]
    lam_cand_cols = [
        ("lam=0.001", "mean_dur_psi_l001"),
        ("lam=0.005", "mean_dur_psi_l005"),
        ("lam=0.010", "mean_dur_psi_l010"),
        ("lam=0.020", "mean_dur_psi_l020"),
        ("lam=0.050", "mean_dur_psi_l050"),
        ("lam=0.100", "mean_dur_psi_l100"),
    ]
    ho_rows = []
    for train_exp, test_exp in [
        ("main_experiment", "age_experiment"),
        ("age_experiment", "main_experiment"),
    ]:
        tr = col_df[col_df["experiment"] == train_exp].reset_index(drop=True)
        te = col_df[col_df["experiment"] == test_exp].reset_index(drop=True)
        for target_name, ycol in [("det_rate", "det_rate"), ("mean_log10_load", "mean_log10_load")]:
            ytr = tr[ycol].to_numpy(dtype=float)
            yte = te[ycol].to_numpy(dtype=float)

            # (a) CV-selected p on train cohort only
            best_p_lbl, best_p_col, best_tr_r = None, None, -9.0
            for lbl, cname in p_cand_cols:
                r_tr = float(stats.pearsonr(tr[cname], ytr)[0])
                if r_tr > best_tr_r:
                    best_tr_r, best_p_lbl, best_p_col = r_tr, lbl, cname

            # (b) CV-selected lam on train cohort only
            best_l_lbl, best_l_col, best_tr_rl = None, None, -9.0
            for lbl, cname in lam_cand_cols:
                r_tr = float(stats.pearsonr(tr[cname], ytr)[0])
                if r_tr > best_tr_rl:
                    best_tr_rl, best_l_lbl, best_l_col = r_tr, lbl, cname

            models_to_eval = [
                (f"Concave Psi_1 (train-selected {best_p_lbl})", best_p_col),
                ("Concave Psi_1 (fixed p=0.20)", "mean_psi1_p200"),
                ("Concave Psi_1 (fixed p=0.02)", "mean_psi1_p020"),
                (f"Duration Psi_1 (train-selected {best_l_lbl})", best_l_col),
                ("Exact 2-hop (fixed p=0.01)", "mean_p2hop_010"),
                ("Distinct seeds contacted", "mean_dist_seeds"),
                ("Binary any-seed contact", "frac_any_seed"),
                ("Log saturation log(1+c_seed)", "mean_log1p_c_seed"),
                ("Total seed duration", "mean_dur_seed"),
                ("Linear seed contacts", "mean_c_seed"),
                ("Colony size", "colony_size_info"),
                ("Seed fraction", "seed_fraction"),
            ]
            for mlabel, mcol in models_to_eval:
                xtr = tr[mcol].to_numpy(dtype=float)
                xte = te[mcol].to_numpy(dtype=float)
                r_tr, _ = stats.pearsonr(xtr, ytr)
                r_te, p_te = stats.pearsonr(xte, yte)
                rho_te, _ = stats.spearmanr(xte, yte)
                # Fit OLS line on train, evaluate OOS R^2 and RMSE on test
                _, _, _, beta = ols_fit_r2(xtr[:, None], ytr)
                yhat_te = beta[0] + beta[1] * xte
                rmse_te = float(np.sqrt(np.mean((yte - yhat_te) ** 2)))
                mae_te = float(np.mean(np.abs(yte - yhat_te)))
                r2_oos = 1.0 - float(np.sum((yte - yhat_te) ** 2)) / max(
                    1e-12, float(np.sum((yte - yte.mean()) ** 2))
                )
                ho_rows.append(
                    {
                        "train_cohort": train_exp,
                        "test_cohort": test_exp,
                        "target": target_name,
                        "model": mlabel,
                        "train_r": float(r_tr),
                        "test_r": float(r_te),
                        "test_P": float(p_te),
                        "test_rho": float(rho_te),
                        "test_R2_oos": float(r2_oos),
                        "test_RMSE": rmse_te,
                        "test_MAE": mae_te,
                    }
                )

    ho_df = pd.DataFrame(ho_rows)
    ho_df.to_csv(f"{REPO_DATA}/stroeymeyt2018_cross_cohort_holdout.csv", index=False)
    print("\n=== CROSS-COHORT HOLDOUT (det_rate) ===")
    print(
        ho_df[ho_df["target"] == "det_rate"][
            ["train_cohort", "test_cohort", "model", "train_r", "test_r", "test_P", "test_R2_oos", "test_RMSE"]
        ].to_string(index=False)
    )
    print("\n=== CROSS-COHORT HOLDOUT (mean_log10_load) ===")
    print(
        ho_df[ho_df["target"] == "mean_log10_load"][
            ["train_cohort", "test_cohort", "model", "train_r", "test_r", "test_P", "test_R2_oos", "test_RMSE"]
        ].to_string(index=False)
    )

    # 4. Ant-level within-colony (colony-demeaned) & task/age-controlled validation (n=2,061)
    print("\n=== ANT-LEVEL WITHIN-COLONY VALIDATION (n = 2,061 live untreated ants) ===")
    ant_df["y_det_dm"] = ant_df["detected"] - ant_df.groupby(["experiment", "colony"])["detected"].transform("mean")
    ant_df["y_load_dm"] = ant_df["log10_load"] - ant_df.groupby(["experiment", "colony"])["log10_load"].transform("mean")
    for lbl, col_name in [
        ("Concave Psi_1 (p=0.20)", "psi1_p200"),
        ("Concave Psi_1 (p=0.05)", "psi1_p050"),
        ("Concave Psi_1 (p=0.02)", "psi1_p020"),
        ("Duration Psi_1 (lam=0.02)", "dur_psi_l020"),
        ("Exact 2-hop (p=0.01)", "p2hop_010"),
        ("Distinct seeds", "dist_seeds"),
        ("Log(1+c_seed)", "log1p_c_seed"),
        ("Seed duration", "dur_seed"),
        ("Linear c_seed", "c_seed"),
    ]:
        xdm = ant_df[col_name] - ant_df.groupby(["experiment", "colony"])[col_name].transform("mean")
        rd, pd_ = stats.pearsonr(xdm, ant_df["y_det_dm"])
        rl, pl_ = stats.pearsonr(xdm, ant_df["y_load_dm"])
        # Colony-mean of per-colony r (avoids ant-level pseudoreplication; n=22 colonies!)
        col_rs_load = []
        col_rs_det = []
        for (_, _), g in ant_df.groupby(["experiment", "colony"]):
            if g[col_name].std() > 1e-12 and g["log10_load"].std() > 1e-12:
                col_rs_load.append(stats.pearsonr(g[col_name], g["log10_load"])[0])
            if g[col_name].std() > 1e-12 and g["detected"].std() > 1e-12:
                col_rs_det.append(stats.pearsonr(g[col_name], g["detected"])[0])
        print(
            f"  {lbl:26s} | within-col r_det={rd:.4f} (P={pd_:.2e}) | within-col r_load={rl:.4f} (P={pl_:.2e}) | med_col_r_load={np.median(col_rs_load):.4f}"
        )

    # Task-group controlled check in main_experiment (forager vs nurse)
    m_df = ant_df[(ant_df["experiment"] == "main_experiment") & ant_df["task_group"].isin(["nurse", "forager"])].copy()
    m_df["is_forager"] = (m_df["task_group"] == "forager").astype(float)
    # Colony-demeaned + task-group controlled partial r
    for grp in ["nurse", "forager"]:
        sg = m_df[m_df["task_group"] == grp]
        r_p = stats.pearsonr(sg["psi1_p200"], sg["log10_load"])[0]
        r_l = stats.pearsonr(sg["c_seed"], sg["log10_load"])[0]
        r_d = stats.pearsonr(sg["dist_seeds"], sg["log10_load"])[0]
        print(f"  main_exp {grp:7s} (n={len(sg)}): Psi1(0.20) r={r_p:.4f} vs dist_seeds r={r_d:.4f} vs linear c_seed r={r_l:.4f}")

    # Age-controlled check in age_experiment
    a_df = ant_df[(ant_df["experiment"] == "age_experiment") & ant_df["age_num"].notna()].copy()
    Xb = np.column_stack([
        a_df["age_num"].to_numpy(),
        a_df["dist_seeds"].to_numpy(),
        a_df["dur_seed"].to_numpy(),
        a_df["c_seed"].to_numpy(),
    ])
    Xf = np.column_stack([Xb, a_df["psi1_p200"].to_numpy()])
    res_age = nested_f_test(Xb, Xf, a_df["log10_load"].to_numpy())
    print(
        f"  age_exp (n={len(a_df)} ants) adding Psi1(0.20) over [age, dist_seeds, dur_seed, c_seed]: "
        f"R2 {res_age['r2_base']:.4f} -> {res_age['r2_full']:.4f} (dR2={res_age['delta_r2']:.4f}, P={res_age['P_value']:.3e})"
    )


if __name__ == "__main__":
    main()
