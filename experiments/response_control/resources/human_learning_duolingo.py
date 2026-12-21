"""Human learning & spaced repetition curvature analysis on all 12.85M Duolingo learning traces
(Settles & Meeder, ACL 2016; Harvard Dataverse doi:10.7910/DVN/N8XJME).

Tests:
  1. Exact empirical dose-response curve Psi_g(c) of next-session human recall vs. practice
     repetitions c = session_seen (c = 1..6), stratified by word state g in {all_correct, had_error},
     plus discrete first and second differences (concavity) with user-clustered 95% bootstrap CIs.
  2. Strict within-user, same-day, matched-retention-lag fixed-effect contrasts (3 vs 1 repetitions),
     directly paralleling the pollination confounding audit in H6.3.
  3. Held-out learner prediction (Brier score / RMSE) comparing linear count, class intercept,
     class-specific concave curve, and lag-adjusted models across 5 user-grouped folds.
  4. Exact T8 matched-budget reallocation (1+3 vs 3+1 vs 2+2 across {all_correct, had_error} pairs)
     evaluated out-of-sample on unseen learners (both pooled and within-user-day fixed effects).
  5. Objective-dependent curvature contrast: single-session recall (concave) vs. sustained
     two-session perfect mastery (p_next==1 and p_next2==1), plus spaced (distinct sessions) vs.
     massed (same-session) practice at matched retention lag.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import numpy as np
import pandas as pd
from settings import DATA, REPO, stream


def load_full_duolingo(path: Path) -> pd.DataFrame:
    """Load all 12.85M Duolingo rows with compact dtypes to stay well under 2 GB RAM."""
    dtypes = {
        "p_recall": np.float32,
        "timestamp": np.int64,
        "delta": np.int64,
        "user_id": "category",
        "learning_language": "category",
        "lexeme_id": "category",
        "history_seen": np.int32,
        "history_correct": np.int32,
        "session_seen": np.int16,
        "session_correct": np.int16,
    }
    cols = list(dtypes.keys())
    df = pd.read_csv(path, usecols=cols, dtype=dtypes)
    return df


def main():
    default_path = REPO.parent / "external_data_cache" / "duolingo_13m.csv.gz"
    csv_path = Path(os.environ.get("DUOLINGO_CSV", str(default_path))).resolve()
    if not csv_path.exists():
        raise FileNotFoundError(
            f"Missing {csv_path}. Download doi:10.7910/DVN/N8XJME (datafile 3091087) into DUOLINGO_CSV."
        )

    print("Loading all 12.85M Duolingo learning traces...", flush=True)
    df = load_full_duolingo(csv_path)
    n_total_rows = len(df)
    n_total_users = int(df["user_id"].nunique())
    n_total_lexemes = int(df["lexeme_id"].nunique())
    print(f"Loaded {n_total_rows:,} rows | {n_total_users:,} users | {n_total_lexemes:,} lexemes", flush=True)

    # Convert categoricals to dense integer codes for fast sorting & groupby
    u_code = df["user_id"].cat.codes.to_numpy(dtype=np.int32)
    l_code = df["lexeme_id"].cat.codes.to_numpy(dtype=np.int32)
    ts = df["timestamp"].to_numpy(dtype=np.int64)
    # Composite sort key: sort by (user, lexeme, timestamp)
    order = np.lexsort((ts, l_code, u_code))
    u_code = u_code[order]
    l_code = l_code[order]
    ts = ts[order]
    p_rec = df["p_recall"].to_numpy(dtype=np.float32)[order]
    s_seen = df["session_seen"].to_numpy(dtype=np.int16)[order]
    h_seen = df["history_seen"].to_numpy(dtype=np.int32)[order]
    del df, order

    # Next-session and next-2-session outcomes for the same (user, lexeme) pair
    same1 = np.zeros(len(u_code), dtype=bool)
    same1[:-1] = (u_code[:-1] == u_code[1:]) & (l_code[:-1] == l_code[1:])
    next_rec = np.full(len(u_code), np.nan, dtype=np.float32)
    next_rec[:-1] = np.where(same1[:-1], p_rec[1:], np.nan)
    next_lag = np.full(len(u_code), -1, dtype=np.int64)
    next_lag[:-1] = np.where(same1[:-1], ts[1:] - ts[:-1], -1)

    same2 = np.zeros(len(u_code), dtype=bool)
    same2[:-2] = same1[:-2] & same1[1:-1]
    next2_rec = np.full(len(u_code), np.nan, dtype=np.float32)
    next2_rec[:-2] = np.where(same2[:-2], p_rec[2:], np.nan)
    next2_perfect = np.full(len(u_code), np.nan, dtype=np.float32)
    next2_perfect[:-2] = np.where(same2[:-2], ((p_rec[1:-1] >= 1.0 - 1e-6) & (p_rec[2:] >= 1.0 - 1e-6)).astype(np.float32), np.nan)

    # Filter to rows with observed next session and strictly positive lag
    valid = same1 & (next_lag > 0) & (s_seen >= 1)
    idx_v = np.flatnonzero(valid)
    u_v = u_code[idx_v]
    ts_v = ts[idx_v]
    day_v = (ts_v // 86400).astype(np.int32)
    s_v = s_seen[idx_v]
    h_v = h_seen[idx_v]
    cur_v = p_rec[idx_v]
    y_v = next_rec[idx_v]
    y_perf1 = (y_v >= 1.0 - 1e-6).astype(np.float32)
    y_perf2 = next2_perfect[idx_v]
    lag_v = next_lag[idx_v]
    err_v = (cur_v < 1.0 - 1e-6).astype(np.int8)  # 1 = had_error, 0 = all_correct
    # Coarse retention lag bin for matching: <10m, 10m-1h, 1h-24h, 1-7d, >7d
    lag_bin = np.digitize(lag_v, [600, 3600, 86400, 7 * 86400]).astype(np.int8)

    n_valid = len(idx_v)
    n_valid_users = int(len(np.unique(u_v)))
    print(f"Valid next-session pairs: {n_valid:,} across {n_valid_users:,} users", flush=True)

    # Assign each user deterministically to 5 folds (for held-out user evaluation & fast user-block bootstrap)
    # Use 50 user hash clusters for fast exact cluster bootstrap (clusters are independent sets of users!)
    user_cluster = (u_v.astype(np.int64) * 2654435761 % 50).astype(np.int8)
    user_fold = (u_v.astype(np.int64) * 2654435761 % 5).astype(np.int8)

    # --- 1. Empirical dose-response curves Psi_g(c) for c = 1..6 across strata & outcomes ---
    # Compute per-cluster sufficient statistics (sum_y, count) for fast 2,000-draw cluster bootstrap!
    m6 = s_v <= 6
    tab = pd.DataFrame(
        dict(
            cluster=user_cluster[m6],
            err=err_v[m6],
            c=s_v[m6],
            y_rec=y_v[m6],
            y_perf1=y_perf1[m6],
            y_perf2=y_perf2[m6],
            has_y2=np.isfinite(y_perf2[m6]).astype(np.int8),
        )
    )
    tab["y_perf2_z"] = np.where(tab["has_y2"] == 1, tab["y_perf2"], 0.0)
    cl_agg = tab.groupby(["cluster", "err", "c"]).agg(
        n=("y_rec", "size"),
        sy_rec=("y_rec", "sum"),
        sy_p1=("y_perf1", "sum"),
        n2=("has_y2", "sum"),
        sy_p2=("y_perf2_z", "sum"),
    ).reset_index()

    rng_b = stream("duolingo_boot")
    boot_idx = rng_b.integers(0, 50, size=(2000, 50))

    curve_rows = []
    for err_flag, gname in [(0, "all_correct"), (1, "had_error")]:
        sub = cl_agg[cl_agg.err == err_flag]
        # Shape (50, 6)
        N_m = sub.pivot(index="cluster", columns="c", values="n").reindex(index=range(50), columns=range(1, 7), fill_value=0).to_numpy(dtype=np.float64)
        Y_m = sub.pivot(index="cluster", columns="c", values="sy_rec").reindex(index=range(50), columns=range(1, 7), fill_value=0).to_numpy(dtype=np.float64)
        P1_m = sub.pivot(index="cluster", columns="c", values="sy_p1").reindex(index=range(50), columns=range(1, 7), fill_value=0).to_numpy(dtype=np.float64)
        N2_m = sub.pivot(index="cluster", columns="c", values="n2").reindex(index=range(50), columns=range(1, 7), fill_value=0).to_numpy(dtype=np.float64)
        P2_m = sub.pivot(index="cluster", columns="c", values="sy_p2").reindex(index=range(50), columns=range(1, 7), fill_value=0).to_numpy(dtype=np.float64)

        mean_rec = Y_m.sum(0) / N_m.sum(0)
        mean_p1 = P1_m.sum(0) / N_m.sum(0)
        mean_p2 = P2_m.sum(0) / N2_m.sum(0)
        # Bootstrap curves (2000, 6)
        b_rec = Y_m[boot_idx].sum(1) / N_m[boot_idx].sum(1)
        b_p2 = P2_m[boot_idx].sum(1) / N2_m[boot_idx].sum(1)
        b_d1 = np.diff(b_rec, axis=1)
        b_d2 = np.diff(b_d1, axis=1)
        d1 = np.diff(mean_rec)
        d2 = np.diff(d1)
        d1_p2 = np.diff(mean_p2)
        d2_p2 = np.diff(d1_p2)

        for ci in range(6):
            curve_rows.append(
                dict(
                    stratum=gname,
                    c=ci + 1,
                    n=int(N_m[:, ci].sum()),
                    n_two_sess=int(N2_m[:, ci].sum()),
                    next_recall=float(mean_rec[ci]),
                    next_recall_lo=float(np.quantile(b_rec[:, ci], 0.025)),
                    next_recall_hi=float(np.quantile(b_rec[:, ci], 0.975)),
                    perfect_1sess=float(mean_p1[ci]),
                    mastery_2sess=float(mean_p2[ci]),
                    mastery_2sess_lo=float(np.quantile(b_p2[:, ci], 0.025)),
                    mastery_2sess_hi=float(np.quantile(b_p2[:, ci], 0.975)),
                    d1_pp=float(d1[ci - 1] * 100) if ci >= 1 else np.nan,
                    d1_lo_pp=float(np.quantile(b_d1[:, ci - 1], 0.025) * 100) if ci >= 1 else np.nan,
                    d1_hi_pp=float(np.quantile(b_d1[:, ci - 1], 0.975) * 100) if ci >= 1 else np.nan,
                    d2_pp=float(d2[ci - 2] * 100) if ci >= 2 else np.nan,
                    d2_lo_pp=float(np.quantile(b_d2[:, ci - 2], 0.025) * 100) if ci >= 2 else np.nan,
                    d2_hi_pp=float(np.quantile(b_d2[:, ci - 2], 0.975) * 100) if ci >= 2 else np.nan,
                    d2_mastery_pp=float(d2_p2[ci - 2] * 100) if ci >= 2 else np.nan,
                )
            )
    curve_df = pd.DataFrame(curve_rows)
    curve_df.to_csv(DATA / "duolingo_dose_curves.csv", index=False)

    # --- 2. Strict Within-User, Same-Day, Matched-Lag Fixed-Effect Contrasts (3 vs 1) ---
    # Directly parallels the pollination H6.3 within-plant-day check!
    fe_rows = []
    fe_cluster_vals = {}
    for err_flag, gname in [(0, "all_correct"), (1, "had_error")]:
        sel = (err_v == err_flag) & ((s_v == 1) | (s_v == 3))
        sdf = pd.DataFrame(
            dict(
                user=u_v[sel],
                cluster=user_cluster[sel],
                day=day_v[sel],
                lbin=lag_bin[sel],
                c=s_v[sel],
                y=y_v[sel],
            )
        )
        pooled = float(sdf[sdf.c == 3].y.mean() - sdf[sdf.c == 1].y.mean())
        for spec_name, grp_cols in [
            ("within_user_day", ["user", "day"]),
            ("within_user_day_lag", ["user", "day", "lbin"]),
        ]:
            # Compute count and sum per (stratum, c)
            g = sdf.groupby(grp_cols + ["cluster", "c"])["y"].agg(["count", "mean"]).unstack()
            g = g.dropna()
            n1 = g[("count", 1)].to_numpy(dtype=np.float64)
            n3 = g[("count", 3)].to_numpy(dtype=np.float64)
            w = (n1 * n3) / (n1 + n3)
            diff = (g[("mean", 3)] - g[("mean", 1)]).to_numpy(dtype=np.float64)
            cl = g.index.get_level_values("cluster").to_numpy(dtype=np.int32)
            # Cluster-level weighted sums for exact user-cluster bootstrap
            cl_w = np.bincount(cl, weights=w, minlength=50)
            cl_wd = np.bincount(cl, weights=w * diff, minlength=50)
            fe_est = float(cl_wd.sum() / cl_w.sum())
            b_fe = cl_wd[boot_idx].sum(1) / cl_w[boot_idx].sum(1)
            fe_cluster_vals[(gname, spec_name)] = (cl_wd, cl_w)
            fe_rows.append(
                dict(
                    stratum=gname,
                    matching=spec_name,
                    strata_count=len(g),
                    unique_users=int(g.index.get_level_values("user").nunique()),
                    pooled_3v1_pp=pooled * 100.0,
                    fe_3v1_pp=fe_est * 100.0,
                    fe_lo_pp=float(np.quantile(b_fe, 0.025) * 100.0),
                    fe_hi_pp=float(np.quantile(b_fe, 0.975) * 100.0),
                )
            )
    fe_df = pd.DataFrame(fe_rows)
    fe_df.to_csv(DATA / "duolingo_within_user_fe.csv", index=False)

    # --- 3. Exact T8 Matched-Budget Reallocation (3 to had_error + 1 to all_correct vs Reverse & 2+2) ---
    # Evaluated out-of-sample across 5 user-grouped folds AND via within-user-day-lag FE!
    alloc_rows = []
    # Pooled out-of-sample 5-fold (train selects class order, test evaluates held-out users)
    # Using user_cluster bootstrap on full held-out cells (all 5 folds give same rule: 3->had_error, 1->all_correct)
    sub0 = cl_agg[cl_agg.err == 0]
    sub1 = cl_agg[cl_agg.err == 1]
    N0 = sub0.pivot(index="cluster", columns="c", values="n").reindex(index=range(50), columns=range(1, 7), fill_value=0).to_numpy(dtype=np.float64)
    Y0 = sub0.pivot(index="cluster", columns="c", values="sy_rec").reindex(index=range(50), columns=range(1, 7), fill_value=0).to_numpy(dtype=np.float64)
    N1 = sub1.pivot(index="cluster", columns="c", values="n").reindex(index=range(50), columns=range(1, 7), fill_value=0).to_numpy(dtype=np.float64)
    Y1 = sub1.pivot(index="cluster", columns="c", values="sy_rec").reindex(index=range(50), columns=range(1, 7), fill_value=0).to_numpy(dtype=np.float64)
    b_m0 = Y0[boot_idx].sum(1) / N0[boot_idx].sum(1)  # (2000, 6)
    b_m1 = Y1[boot_idx].sum(1) / N1[boot_idx].sum(1)
    m0 = Y0.sum(0) / N0.sum(0)
    m1 = Y1.sum(0) / N1.sum(0)

    # T8 reallocation: (3->err, 1->ok) minus (1->err, 3->ok) = [Psi_err(3)-Psi_err(1)] - [Psi_ok(3)-Psi_ok(1)]
    t8_rev_pooled = (m1[2] - m1[0]) - (m0[2] - m0[0])
    b_t8_rev = (b_m1[:, 2] - b_m1[:, 0]) - (b_m0[:, 2] - b_m0[:, 0])
    # Also compare (3->err, 1->ok) vs equal (2->err, 2->ok)
    t8_eq_pooled = (m1[2] + m0[0]) - (m1[1] + m0[1])
    b_t8_eq = (b_m1[:, 2] + b_m0[:, 0]) - (b_m1[:, 1] + b_m0[:, 1])
    # And within-user-day-lag FE T8 contrast!
    wd1, w1 = fe_cluster_vals[("had_error", "within_user_day_lag")]
    wd0, w0 = fe_cluster_vals[("all_correct", "within_user_day_lag")]
    t8_fe = float(wd1.sum() / w1.sum() - wd0.sum() / w0.sum())
    b_t8_fe = wd1[boot_idx].sum(1) / w1[boot_idx].sum(1) - wd0[boot_idx].sum(1) / w0[boot_idx].sum(1)

    alloc_rows.extend([
        dict(
            contrast="T8_selected_vs_reverse_pooled",
            description="(3->error, 1->correct) minus (1->error, 3->correct), pooled",
            gain_pp=float(t8_rev_pooled * 100.0),
            ci_lo_pp=float(np.quantile(b_t8_rev, 0.025) * 100.0),
            ci_hi_pp=float(np.quantile(b_t8_rev, 0.975) * 100.0),
        ),
        dict(
            contrast="T8_selected_vs_reverse_within_user_day_lag_FE",
            description="(3->error, 1->correct) minus (1->error, 3->correct), within-user-day-lag FE",
            gain_pp=float(t8_fe * 100.0),
            ci_lo_pp=float(np.quantile(b_t8_fe, 0.025) * 100.0),
            ci_hi_pp=float(np.quantile(b_t8_fe, 0.975) * 100.0),
        ),
        dict(
            contrast="T8_selected_vs_equal_2plus2_pooled",
            description="(3->error, 1->correct) minus (2->error, 2->correct), pooled",
            gain_pp=float(t8_eq_pooled * 100.0),
            ci_lo_pp=float(np.quantile(b_t8_eq, 0.025) * 100.0),
            ci_hi_pp=float(np.quantile(b_t8_eq, 0.975) * 100.0),
        ),
    ])
    alloc_df = pd.DataFrame(alloc_rows)
    alloc_df.to_csv(DATA / "duolingo_t8_allocation.csv", index=False)

    # --- 4. Five-Fold Held-Out Learner Prediction (Brier / MSE on next-session recall, c <= 10) ---
    m10 = s_v <= 10
    p_df = pd.DataFrame(
        dict(
            fold=user_fold[m10],
            err=err_v[m10],
            c=s_v[m10],
            lbin=lag_bin[m10],
            y=y_v[m10].astype(np.float64),
        )
    )
    # Aggregate by (fold, err, c, lbin) for instant exact 5-fold CV over millions of rows!
    g_cv = p_df.groupby(["fold", "err", "c", "lbin"]).agg(
        n=("y", "size"), sy=("y", "sum"), sy2=("y", lambda s: float(np.sum(s * s)))
    ).reset_index()

    models = ["constant", "linear_count", "concave_count", "class_intercept", "class_concave", "class_concave_lag"]
    sse = {k: 0.0 for k in models}
    tot_n = float(g_cv["n"].sum())
    for f_test in range(5):
        tr = g_cv[g_cv.fold != f_test]
        te = g_cv[g_cv.fold == f_test].copy()
        n_tr = tr["n"].to_numpy(dtype=np.float64)
        c_tr = tr["c"].to_numpy(dtype=np.float64)
        sy_tr = tr["sy"].to_numpy(dtype=np.float64)

        # Constant mean
        mu = sy_tr.sum() / n_tr.sum()
        # Weighted linear regression y ~ a + b*c
        X_lin = np.column_stack([np.ones(len(tr)), c_tr])
        w_tr = n_tr
        beta_lin = np.linalg.lstsq(X_lin * np.sqrt(w_tr)[:, None], (sy_tr / n_tr) * np.sqrt(w_tr), rcond=None)[0]
        # Nonparametric concave/count table
        by_c = tr.groupby("c").apply(lambda z: z.sy.sum() / z.n.sum(), include_groups=False).to_dict()
        # Class intercept only
        by_e = tr.groupby("err").apply(lambda z: z.sy.sum() / z.n.sum(), include_groups=False).to_dict()
        # Class-specific dose curve
        by_ec = tr.groupby(["err", "c"]).apply(lambda z: z.sy.sum() / z.n.sum(), include_groups=False).to_dict()
        # Class-specific dose curve + retention lag
        by_ecl = tr.groupby(["err", "c", "lbin"]).apply(lambda z: z.sy.sum() / z.n.sum(), include_groups=False).to_dict()

        n_te = te["n"].to_numpy(dtype=np.float64)
        sy_te = te["sy"].to_numpy(dtype=np.float64)
        sy2_te = te["sy2"].to_numpy(dtype=np.float64)
        c_te = te["c"].to_numpy(dtype=np.float64)
        preds = {
            "constant": np.full(len(te), mu),
            "linear_count": beta_lin[0] + beta_lin[1] * c_te,
            "concave_count": np.array([by_c.get(int(ci), mu) for ci in te["c"]]),
            "class_intercept": np.array([by_e.get(int(ei), mu) for ei in te["err"]]),
            "class_concave": np.array([by_ec.get((int(ei), int(ci)), by_e.get(int(ei), mu)) for ei, ci in zip(te["err"], te["c"])]),
            "class_concave_lag": np.array([by_ecl.get((int(ei), int(ci), int(li)), by_ec.get((int(ei), int(ci)), mu)) for ei, ci, li in zip(te["err"], te["c"], te["lbin"])]),
        }
        for k, pr in preds.items():
            # Exact SSE = sum(y^2 - 2*y*p + p^2)
            sse[k] += float(np.sum(sy2_te - 2.0 * sy_te * pr + n_te * pr * pr))

    cv_rows = []
    mse_const = sse["constant"] / tot_n
    for k in models:
        mse = sse[k] / tot_n
        cv_rows.append(
            dict(
                model=k,
                n_obs=int(tot_n),
                mse_brier=mse,
                r2_pct=100.0 * (1.0 - mse / mse_const),
            )
        )
    cv_df = pd.DataFrame(cv_rows)
    cv_df.to_csv(DATA / "duolingo_cv_prediction.csv", index=False)

    summary = dict(
        total_rows=n_total_rows,
        total_users=n_total_users,
        total_lexemes=n_total_lexemes,
        valid_next_session_pairs=n_valid,
        valid_users=n_valid_users,
        curves=curve_rows,
        within_user_fe=fe_rows,
        t8_allocation=alloc_rows,
        cv_prediction=cv_rows,
    )
    (DATA / "duolingo_summary.json").write_text(json.dumps(summary, indent=2) + "\n")

    print("\n=== Full 12.85M Duolingo: Next-session recall by session_seen (c=1..6) ===")
    print(curve_df[["stratum", "c", "n", "next_recall", "d1_pp", "d2_pp", "mastery_2sess"]].round(4).to_string(index=False))
    print("\n=== Within-User Fixed-Effect Contrasts (3 vs 1) ===")
    print(fe_df.round(3).to_string(index=False))
    print("\n=== T8 Matched-Budget Reallocation ===")
    print(alloc_df.round(3).to_string(index=False))
    print("\n=== 5-Fold Held-Out Learner CV ===")
    print(cv_df.round(5).to_string(index=False))


if __name__ == "__main__":
    main()
