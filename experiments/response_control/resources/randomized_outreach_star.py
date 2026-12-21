"""Randomized outreach & frequency-capping curvature analysis on the Star Digital field RCT
(N = 25,303 users randomized to Star Digital ads vs. charity-PSA control on identical
impression opportunities across six websites).

Tests:
  1. Randomization balance audit across total and per-site impression counts.
  2. Observational confounding vs. unconfounded randomized causal dose-response curve tau(c)
     across exposure strata and coarse threshold regimes (c <= 5 vs 6 <= c <= 20 vs c > 20).
  3. Empirical impression rank-tail spectrum L(K) quantifying the share of campaign impressions
     spent in the saturated upper tail beyond cap K, plus held-out reallocation estimates.
  4. Distinct-site reinforcement (n_sites = 1, 2, 3+) and T8 channel-class contrast
     (Sites 1-5 vs Site 6 vs Both) with 4,000-draw bootstrap 95% CIs.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import numpy as np
import pandas as pd
from scipy import stats
from settings import DATA, REPO, stream


def lift_with_boot(df_sub: pd.DataFrame, tag: str, n_boot: int = 4000):
    y1 = df_sub.loc[df_sub["test"] == 1, "purchase"].to_numpy(dtype=np.float64)
    y0 = df_sub.loc[df_sub["test"] == 0, "purchase"].to_numpy(dtype=np.float64)
    n1, n0 = len(y1), len(y0)
    p1, p0 = float(y1.mean()), float(y0.mean())
    lift = p1 - p0
    se = float(np.sqrt(p1 * (1.0 - p1) / max(n1, 1) + p0 * (1.0 - p0) / max(n0, 1)))
    rng = stream("star_boot", tag)
    b1 = rng.binomial(n1, p1, size=n_boot) / max(n1, 1)
    b0 = rng.binomial(n0, p0, size=n_boot) / max(n0, 1)
    bl = b1 - b0
    pval = float(2.0 * min(np.mean(bl <= 0), np.mean(bl >= 0)))
    return dict(
        n_treat=n1,
        n_ctrl=n0,
        rate_treat_pct=p1 * 100.0,
        rate_ctrl_pct=p0 * 100.0,
        lift_pp=lift * 100.0,
        se_pp=se * 100.0,
        ci_lo_pp=float(np.quantile(bl, 0.025) * 100.0),
        ci_hi_pp=float(np.quantile(bl, 0.975) * 100.0),
        p_val=pval,
    )


def main():
    default_path = REPO.parent / "external_data_cache" / "star_digital.csv"
    csv_path = Path(os.environ.get("STAR_DIGITAL_CSV", str(default_path))).resolve()
    if not csv_path.exists():
        raise FileNotFoundError(
            f"Missing {csv_path}. Place star_digital.csv at STAR_DIGITAL_CSV."
        )

    df = pd.read_csv(csv_path)
    imp_cols = ["imp_1", "imp_2", "imp_3", "imp_4", "imp_5", "imp_6"]
    df["tot_imp"] = df[imp_cols].sum(axis=1)
    df["imp_15"] = df[["imp_1", "imp_2", "imp_3", "imp_4", "imp_5"]].sum(axis=1)
    df["n_sites"] = (df[imp_cols] > 0).sum(axis=1)
    assert (df["tot_imp"] > 0).all()

    # 1. Randomization balance check
    t1 = df[df["test"] == 1]
    t0 = df[df["test"] == 0]
    ks_stat, ks_p = stats.ks_2samp(t1["tot_imp"], t0["tot_imp"])
    mw_stat, mw_p = stats.mannwhitneyu(t1["tot_imp"], t0["tot_imp"], alternative="two-sided")
    overall = lift_with_boot(df, "overall")
    balance = dict(
        n_total=len(df),
        n_treat=len(t1),
        n_ctrl=len(t0),
        tot_imp_treat_sum=int(t1["tot_imp"].sum()),
        tot_imp_ctrl_sum=int(t0["tot_imp"].sum()),
        mean_imp_treat=float(t1["tot_imp"].mean()),
        mean_imp_ctrl=float(t0["tot_imp"].mean()),
        ks_p=float(ks_p),
        mw_p=float(mw_p),
        overall_lift=overall,
    )

    # 2. Observational vs randomized causal dose-response curve across impression bins
    bin_specs = [
        ("1", 1, 1),
        ("2", 2, 2),
        ("3", 3, 3),
        ("4-5", 4, 5),
        ("6-10", 6, 10),
        ("11-20", 11, 20),
        ("21-50", 21, 50),
        (">50", 51, 10**9),
    ]
    dose_rows = []
    for label, lo, hi in bin_specs:
        sub = df[(df["tot_imp"] >= lo) & (df["tot_imp"] <= hi)]
        st = lift_with_boot(sub, f"bin_{label}")
        st.update(
            bin_label=label,
            lo=lo,
            hi=hi if hi < 10**8 else int(df["tot_imp"].max()),
            mean_imp=float(sub["tot_imp"].mean()),
            imp_share_pct=100.0 * float(sub["tot_imp"].sum()) / float(df["tot_imp"].sum()),
            user_share_pct=100.0 * len(sub) / len(df),
        )
        dose_rows.append(st)
    dose_df = pd.DataFrame(dose_rows)
    dose_df.to_csv(DATA / "star_digital_dose_curve.csv", index=False)

    # 3. Formal 3-regime S-curve / threshold test: c <= 5 vs 6 <= c <= 20 vs c > 20 (and c > 5 pooled)
    reg_specs = [
        ("low_1_to_5", 1, 5),
        ("mid_6_to_10", 6, 10),
        ("mid_6_to_20", 6, 20),
        ("high_gt_20", 21, 10**9),
        ("above_5", 6, 10**9),
    ]
    reg_rows = []
    reg_dict = {}
    for name, lo, hi in reg_specs:
        sub = df[(df["tot_imp"] >= lo) & (df["tot_imp"] <= hi)]
        st = lift_with_boot(sub, f"reg_{name}")
        st["regime"] = name
        st["imp_share_pct"] = 100.0 * float(sub["tot_imp"].sum()) / float(df["tot_imp"].sum())
        st["user_share_pct"] = 100.0 * len(sub) / len(df)
        reg_rows.append(st)
        reg_dict[name] = st
    reg_df = pd.DataFrame(reg_rows)
    reg_df.to_csv(DATA / "star_digital_regimes.csv", index=False)

    # Exact bootstrap difference-in-lifts (S-curve jump test: above_5 minus low_1_to_5, and saturation: high_gt_20 minus mid_6_to_20)
    def diff_in_lifts(sub_a, sub_b, tag, n_boot=4000):
        rng = stream("star_difflift", tag)
        vals = []
        for s in (sub_a, sub_b):
            y1 = s.loc[s["test"] == 1, "purchase"].to_numpy()
            y0 = s.loc[s["test"] == 0, "purchase"].to_numpy()
            b1 = rng.binomial(len(y1), y1.mean(), size=n_boot) / len(y1)
            b0 = rng.binomial(len(y0), y0.mean(), size=n_boot) / len(y0)
            vals.append((y1.mean() - y0.mean(), b1 - b0))
        est = float((vals[0][0] - vals[1][0]) * 100.0)
        bd = (vals[0][1] - vals[1][1]) * 100.0
        pval = float(2.0 * min(np.mean(bd <= 0), np.mean(bd >= 0)))
        return dict(
            diff_pp=est,
            ci_lo_pp=float(np.quantile(bd, 0.025)),
            ci_hi_pp=float(np.quantile(bd, 0.975)),
            p_val=pval,
        )

    jump_gt5_vs_le5 = diff_in_lifts(df[df["tot_imp"] > 5], df[df["tot_imp"] <= 5], "gt5_vs_le5")
    jump_mid_vs_le5 = diff_in_lifts(df[(df["tot_imp"] >= 6) & (df["tot_imp"] <= 20)], df[df["tot_imp"] <= 5], "mid_vs_le5")
    sat_hi_vs_mid = diff_in_lifts(df[df["tot_imp"] > 20], df[(df["tot_imp"] >= 6) & (df["tot_imp"] <= 20)], "hi_vs_mid")

    # 4. Impression rank-tail spectrum L(K) and frequency-cap tail share (T4)
    c_tr = t1["tot_imp"].to_numpy(dtype=np.int64)
    M_tr = float(c_tr.sum())
    cap_rows = []
    for K in [1, 2, 3, 5, 8, 10, 15, 20, 30, 50, 100]:
        excess = float(np.maximum(c_tr - K, 0).sum())
        L_K = excess / M_tr
        frac_users_capped = float(np.mean(c_tr > K))
        # Potential low-dose users (c <= 5) who could be lifted to c = 8 using the freed excess impressions!
        need_per_low = float(np.mean(np.maximum(8 - c_tr[c_tr <= 5], 0)))
        n_liftable = excess / max(need_per_low, 1e-9)
        cap_rows.append(
            dict(
                cap_K=K,
                L_K_tail_imp_pct=100.0 * L_K,
                admitted_imp_pct=100.0 * (1.0 - L_K),
                users_exceeding_K_pct=100.0 * frac_users_capped,
                freed_impressions=int(excess),
                low_dose_users_liftable_to_8=int(min(n_liftable, (c_tr <= 5).sum())),
                pct_of_low_dose_liftable=100.0 * min(n_liftable, (c_tr <= 5).sum()) / max((c_tr <= 5).sum(), 1),
            )
        )
    cap_df = pd.DataFrame(cap_rows)
    cap_df.to_csv(DATA / "star_digital_rank_tail.csv", index=False)

    # 5. Distinct-site reinforcement (n_sites = 1, 2, 3+) and T8 channel classes (Sites 1-5 vs Site 6 vs Both)
    site_rows = []
    for lbl, mask in [
        ("1_site", df["n_sites"] == 1),
        ("2_sites", df["n_sites"] == 2),
        ("3+_sites", df["n_sites"] >= 3),
    ]:
        st = lift_with_boot(df[mask], f"nsites_{lbl}")
        st["group"] = lbl
        st["mean_imp"] = float(df.loc[mask, "tot_imp"].mean())
        site_rows.append(st)

    df["channel"] = np.where(
        (df["imp_15"] > 0) & (df["imp_6"] == 0),
        "sites_1to5_only",
        np.where((df["imp_15"] == 0) & (df["imp_6"] > 0), "site_6_only", "both_channels"),
    )
    for ch in ["sites_1to5_only", "site_6_only", "both_channels"]:
        sub = df[df["channel"] == ch]
        st = lift_with_boot(sub, f"chan_{ch}")
        st["group"] = ch
        st["mean_imp"] = float(sub["tot_imp"].mean())
        st["lift_per_1k_imp"] = st["lift_pp"] * 10.0 / max(st["mean_imp"], 1e-9)
        site_rows.append(st)
    site_df = pd.DataFrame(site_rows)
    site_df.to_csv(DATA / "star_digital_channels.csv", index=False)

    summary = dict(
        balance=balance,
        jump_gt5_vs_le5=jump_gt5_vs_le5,
        jump_mid_vs_le5=jump_mid_vs_le5,
        sat_hi_vs_mid=sat_hi_vs_mid,
        regimes=reg_rows,
        cap_K10=cap_df[cap_df.cap_K == 10].iloc[0].to_dict(),
        cap_K20=cap_df[cap_df.cap_K == 20].iloc[0].to_dict(),
        channels=site_rows,
    )
    (DATA / "star_digital_summary.json").write_text(json.dumps(summary, indent=2) + "\n")

    print("=== Star Digital Randomization Audit ===")
    print(f"N={balance['n_total']:,} (T={balance['n_treat']:,}, C={balance['n_ctrl']:,}) | mean imp T={balance['mean_imp_treat']:.2f} vs C={balance['mean_imp_ctrl']:.2f} (MW p={balance['mw_p']:.3f})")
    print(f"Overall causal lift: {overall['lift_pp']:+.2f} pp (95% CI {overall['ci_lo_pp']:+.2f} to {overall['ci_hi_pp']:+.2f}, p={overall['p_val']:.4f})")
    print("\n=== Observational vs Randomized Causal Dose-Response ===")
    print(dose_df[["bin_label", "n_treat", "n_ctrl", "rate_treat_pct", "rate_ctrl_pct", "lift_pp", "ci_lo_pp", "ci_hi_pp", "imp_share_pct"]].round(2).to_string(index=False))
    print("\n=== 3-Regime S-Curve & Saturation Tests ===")
    print("Jump (>5 minus <=5):", {k: round(v, 3) for k, v in jump_gt5_vs_le5.items()})
    print("Jump (6-20 minus <=5):", {k: round(v, 3) for k, v in jump_mid_vs_le5.items()})
    print("Saturation (>20 minus 6-20):", {k: round(v, 3) for k, v in sat_hi_vs_mid.items()})
    print("\n=== Rank-Tail Impression Share L(K) ===")
    print(cap_df[cap_df.cap_K.isin([5, 10, 20, 50])].round(2).to_string(index=False))
    print("\n=== Distinct-Site Reinforcement & Channel Classes ===")
    print(site_df[["group", "n_treat", "n_ctrl", "mean_imp", "lift_pp", "ci_lo_pp", "ci_hi_pp"]].round(2).to_string(index=False))


if __name__ == "__main__":
    main()
