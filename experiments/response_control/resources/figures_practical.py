"""Publication figures for the practical operational extensions (Cost x Heterogeneity,
Response vs. Drift decomposition, and Contact-Tracing / Biosecurity prioritization)."""

from __future__ import annotations

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
from settings import DATA

mpl.rcParams.update(
    {
        "font.size": 8.8,
        "axes.titlesize": 10.2,
        "axes.titleweight": "bold",
        "font.family": "DejaVu Sans",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.edgecolor": "#78909c",
        "text.color": "#18364b",
        "xtick.color": "#304f61",
        "ytick.color": "#304f61",
        "axes.labelcolor": "#25475a",
        "pdf.fonttype": 42,
        "legend.frameon": False,
        "legend.fontsize": 7.6,
        "axes.linewidth": 0.65,
    }
)

ink = "#19374d"
teal = "#00867d"
gold = "#d99325"
blue = "#2266a0"
rust = "#c54c30"
grey = "#718796"
light_grey = "#c5d1d8"


def sheet(h=6.5):
    fig, A = plt.subplots(2, 2, figsize=(9.3, h))
    fig.subplots_adjust(
        left=0.09, right=0.98, bottom=0.10, top=0.92, hspace=0.52, wspace=0.30
    )
    for ax in A.flat:
        ax.set_axisbelow(True)
        ax.grid(axis="y", color="#e5ebee", lw=0.7)
    return fig, A.ravel()


def title(ax, k, label):
    ax.set_title(k + "   " + label, loc="left", pad=8)


def export(fig, name):
    for ext in ["pdf", "png"]:
        fig.savefig(
            DATA / f"{name}.{ext}",
            dpi=200,
            bbox_inches="tight",
            pad_inches=0.08,
            metadata={"CreationDate": None} if ext == "pdf" else None,
        )
    plt.close(fig)


def plot_triage_and_drift():
    f, (a, b, c, d) = sheet(6.6)

    # Panel a: Cost x saturation-ceiling 3-regime phase diagram (open menu, 349 networks)
    title(a, "a", "Cost and saturation-ceiling phase diagram")
    ph = pd.read_csv(DATA / "cost_phase_diagram.csv").query("budget == 0.20 and menu == 'open'")
    p0 = ph[ph.ceiling == 0].sort_values("cost")
    p4 = ph[ph.ceiling == 4].sort_values("cost")
    p2 = ph[ph.ceiling == 2].sort_values("cost")
    x = p0.cost.to_numpy() * 100.0  # in percentage points
    y_act = 100.0 * p0.act_fixed.to_numpy() / p0.n.to_numpy()
    y_meas = 100.0 * p0.measure.to_numpy() / p0.n.to_numpy()
    y_keep = 100.0 * p0.keep_native.to_numpy() / p0.n.to_numpy()

    a.fill_between(x, 0, y_act, color=teal, alpha=0.28, label="Act without measuring")
    a.fill_between(x, y_act, y_act + y_meas, color=rust, alpha=0.24, label="Measure $\\Psi$ (unrestricted)")
    a.fill_between(x, y_act + y_meas, 100, color=light_grey, alpha=0.35, label="Keep status quo")
    a.plot(x, y_meas, color=rust, lw=1.9)
    a.plot(p4.cost * 100.0, 100.0 * p4.measure / p4.n, "--", color=blue, lw=1.7, label="Measure $\\Psi$ ($K\\leq 4$)")
    a.plot(p2.cost * 100.0, 100.0 * p2.measure / p2.n, ":", color=ink, lw=1.7, label="Measure $\\Psi$ ($K\\leq 2$)")
    a.axvline(0.5, color=ink, lw=0.75, ls="-.", alpha=0.65)
    a.text(0.85, 92, "$c = \\epsilon$", fontsize=7.5, color=ink)
    a.set(
        xlim=(0, 21),
        ylim=(0, 104),
        xlabel="Adoption cost $c$ (pp of normalized yield)",
        ylabel="Share of 349 networks (%)",
    )
    a.legend(loc="upper right", fontsize=6.9, handlelength=1.4)

    # Panel b: Cost x Source Heterogeneity (shared vs source across binned swaps + open markers)
    title(b, "b", "Source heterogeneity expands measurement")
    het = pd.read_csv(DATA / "cost_heterogeneity_curves.csv")
    for scope, col, lbl in [("shared", blue, "Binned: shared $\\Psi$"), ("source", rust, "Binned: by-source $\\Psi$")]:
        sub = het[(het.scope == scope) & (het.menu == "binned") & (het.cost <= 0.055)].sort_values("cost")
        b.plot(sub.cost * 100.0, 100.0 * sub.measure / sub.n, "o-", ms=3.4, lw=1.6, color=col, label=lbl)
    # Also show open menu at c = 0 and c = 0.5 pp as distinct markers
    for scope, col, marker, lbl in [
        ("shared", teal, "s", "Open: shared ($c\\leq 0.5$ pp)"),
        ("source", gold, "^", "Open: by-source ($c\\leq 0.5$ pp)"),
    ]:
        sub = het[(het.scope == scope) & (het.menu == "open") & (het.cost <= 0.0055)].sort_values("cost")
        b.plot(sub.cost * 100.0, 100.0 * sub.measure / sub.n, marker + "--", ms=5.0, lw=1.3, color=col, label=lbl)
    b.set(
        xlim=(-0.15, 5.2),
        ylim=(-1, 30),
        xlabel="Adoption cost $c$ (pp of normalized yield)",
        ylabel="Unresolved networks (% of 349)",
    )
    b.legend(loc="upper right", fontsize=7.0, handlelength=1.4)

    # Panel c: Response-uncertainty vs Schedule-drift exact regret decomposition (93 fixed 6-window cohort)
    title(c, "c", "History drift dominates response uncertainty")
    cur = pd.read_csv(DATA / "drift_cures_summary.csv").query("cohort == 'fixed_6win'")
    op = cur[cur.menu == "open"].sort_values("n")
    bn = cur[cur.menu == "binned"].sort_values("n")
    xs = np.arange(1, 6)
    w = 0.34
    # Open stacked bars (left)
    c.bar(xs - w / 2, op.resp_pp, width=w, color=teal, label="Response regret (open)")
    c.bar(xs - w / 2, op.drift_mean_pp, bottom=op.resp_pp, width=w, color=rust, label="Schedule drift (open)")
    # Binned stacked bars (right)
    c.bar(xs + w / 2, bn.resp_pp, width=w, color=blue, alpha=0.85, label="Response regret (binned)")
    c.bar(xs + w / 2, bn.drift_mean_pp, bottom=bn.resp_pp, width=w, color=gold, alpha=0.90, label="Schedule drift (binned)")
    # Cross-family pooled cure for open
    c.axhline(op.total_pool_pp.iloc[0], color=ink, ls="--", lw=1.3, label="Cross-family prior (open)")
    # Annotate drift share on n=1 and n=5 open
    c.text(1 - w / 2, op.total_mean_pp.iloc[0] + 0.06, f"{op.drift_share_pct.iloc[0]:.0f}%\ndrift", ha="center", va="bottom", fontsize=6.8, color=rust, weight="bold")
    c.text(5 - w / 2, op.total_mean_pp.iloc[4] + 0.06, f"{op.drift_share_pct.iloc[4]:.0f}%", ha="center", va="bottom", fontsize=6.8, color=rust, weight="bold")
    c.set_xticks(xs)
    c.set(
        xlabel="Training windows $n$ (93 six-window networks)",
        ylabel="Held-out worst regret (pp)",
        ylim=(0, 2.45),
    )
    c.legend(loc="upper right", fontsize=6.7, ncol=1, handlelength=1.2)

    # Panel d: Constructive certificate cures (false reassurance vs certified share at n=5, + GossipSub SLA)
    title(d, "d", "Constructive cures cut false reassurance")
    op5 = op[op.n == 5].iloc[0]
    bn5 = bn[bn.n == 5].iloc[0]
    cats = ["Open\nnaive", "Open\nworst-win", "Binned\nnaive", "Binned\nworst-win", "Binned\n+1 SD"]
    fr_vals = [op5.naive_fr_pct, op5.rob_fr_pct, bn5.naive_fr_pct, bn5.rob_fr_pct, bn5.buf1_fr_pct]
    cert_vals = [
        100.0 * op5.naive_cert / op5.networks,
        100.0 * op5.rob_cert / op5.networks,
        100.0 * bn5.naive_cert / bn5.networks,
        100.0 * bn5.rob_cert / bn5.networks,
        100.0 * bn5.buf1_cert / bn5.networks,
    ]
    pos = np.arange(len(cats))
    d.bar(pos - 0.18, fr_vals, width=0.34, color=rust, label="False reassurance (%)")
    d.bar(pos + 0.18, cert_vals, width=0.34, color=teal, alpha=0.80, label="Networks certified (%)")
    for idx_p, (fv, cv) in enumerate(zip(fr_vals, cert_vals)):
        d.text(idx_p - 0.18, fv + 1.8, f"{fv:.1f}", ha="center", fontsize=7.0, color=rust, weight="bold")
        d.text(idx_p + 0.18, cv + 1.8, f"{cv:.0f}", ha="center", fontsize=7.0, color=ink)
    d.set_xticks(pos, cats, fontsize=7.6)
    d.set(ylim=(0, 120), ylabel="Rate at $n=5$ windows (%)")
    d.legend(loc="upper left", ncol=2, fontsize=7.2, handlelength=1.2)

    export(f, "practical_triage_drift")


def plot_contact_prioritization():
    f, (a, b, c, d) = sheet(6.6)
    hum = pd.read_csv(DATA / "contact_tracing_human.csv")
    sir = pd.read_csv(DATA / "contact_tracing_sir.csv")
    ant = pd.read_csv(DATA / "contact_tracing_ants.csv")
    ant_corr = pd.read_csv(DATA / "contact_tracing_ants_corr.csv").set_index("score")

    # Panel a: Worst-case concave relative regret across 6 SocioPatterns human sites at B=10%
    title(a, "a", "Worst-case regret in human tracing ($B=10\\%$)")
    h10 = hum.query("budget_frac == 0.10").groupby(["site", "method"])["worst_regret_pct"].mean().unstack()
    order = ["Malawi village", "High school", "Workplace", "Conference", "Primary school", "Hospital ward"]
    short = ["Malawi", "High sch.", "Office", "Conf.", "Prim. sch.", "Hospital"]
    h10 = h10.loc[order]
    x = np.arange(len(order))
    w = 0.19
    for j, (col_k, col_c, lbl) in enumerate([
        ("degree", blue, "Degree ($k=1$)"),
        ("linear", grey, "Linear volume"),
        ("minimax_k", gold, "Minimax $k^*$"),
        ("minimax_milp", teal, "Exact MILP"),
    ]):
        a.bar(x + (j - 1.5) * w, h10[col_k], width=w * 0.92, color=col_c, label=lbl)
    a.set_xticks(x, short, fontsize=7.8)
    a.set(ylabel="Worst concave regret (%)", ylim=(0, 56))
    a.legend(loc="upper right", ncol=2, fontsize=7.0, handlelength=1.1, columnspacing=0.8)

    # Panel b: Expected 1st-gen infections averted across beta (6-site mean, B=10%)
    title(b, "b", "First-generation capture across $\\beta$ ($B=10\\%$)")
    betas = [0.005, 0.02, 0.05, 0.10, 0.20, 0.50]
    h10_all = hum.query("budget_frac == 0.10").groupby(["site", "method"]).mean(numeric_only=True).groupby("method").mean(numeric_only=True)
    for col_k, col_c, sty, lbl in [
        ("linear", grey, "o-", "Linear volume"),
        ("degree", blue, "^-", "Degree ($k=1$)"),
        ("minimax_k", gold, "s--", "Minimax $k^*$"),
        ("minimax_milp", teal, "D-", "Exact MILP"),
    ]:
        ys = [h10_all.loc[col_k, f"capture_beta_{bt}_pct"] for bt in betas]
        b.plot(betas, ys, sty, ms=4.2, lw=1.6, color=col_c, label=lbl)
    b.axvline(0.02066, color=rust, lw=0.95, ls=":")
    b.text(0.023, 76.5, "Ant MLE\n$p=0.021$", fontsize=7.0, color=rust)
    b.set_xscale("log")
    b.set_xticks(betas, ["0.005", "0.02", "0.05", "0.10", "0.20", "0.50"], fontsize=7.5)
    b.minorticks_off()
    b.set(xlabel="Per-contact transmission probability $\\beta$", ylabel="Oracle $G_1$ captured (%)", ylim=(74, 101.5))
    b.legend(loc="lower right", ncol=2, fontsize=7.0, handlelength=1.3, columnspacing=0.7)

    # Panel c: Full strict-time SIR outbreak reduction (6-site mean, B=10%)
    title(c, "c", "Strict-time SIR outbreak reduction ($B=10\\%$)")
    s10 = sir.query("budget_frac == 0.10").groupby(["mode", "beta", "site", "method"])["reduction_pct"].mean().groupby(["mode", "beta", "method"]).mean().unstack()
    groups = [
        ("same_window", 0.02, "Same win.\n$\\beta=0.02$"),
        ("same_window", 0.10, "Same win.\n$\\beta=0.10$"),
        ("prospective_next_day", 0.02, "Next day\n$\\beta=0.02$"),
        ("prospective_next_day", 0.10, "Next day\n$\\beta=0.10$"),
    ]
    xg = np.arange(len(groups))
    for j, (col_k, col_c, lbl) in enumerate([
        ("linear", grey, "Linear"),
        ("degree", blue, "Degree"),
        ("minimax_k", gold, "Minimax $k^*$"),
        ("minimax_milp", teal, "Exact MILP"),
    ]):
        vals = [s10.loc[(m, bt), col_k] for m, bt, _ in groups]
        c.bar(xg + (j - 1.5) * 0.19, vals, width=0.175, color=col_c, label=lbl)
    c.set_xticks(xg, [g[2] for g in groups], fontsize=7.6)
    c.set(ylabel="Final outbreak reduction (%)", ylim=(0, 58))
    c.legend(loc="upper right", ncol=2, fontsize=7.0, handlelength=1.1, columnspacing=0.8)

    # Panel d: Lasius niger 22-colony real qPCR triage (B=5 colonies, zero qPCR labels used)
    title(d, "d", "Ant colony qPCR triage ($B=5/22$, zero labels)")
    a5 = ant.query("budget_colonies == 5").set_index("method")
    methods_d = ["linear_count", "unbounded_minimax", "bounded_minimax_K50", "cap_20"]
    labels_d = ["Linear\ncount", "Unbounded\nminimax", "Bounded\n$K\\leq 50$", "Cap-20\nscore"]
    xd = np.arange(len(methods_d))
    top_v = [a5.loc[m, "top_qPCR_prev_pct"] for m in methods_d]
    bot_v = [a5.loc[m, "bot_qPCR_prev_pct"] for m in methods_d]
    orc_top = a5["oracle_top_pct"].iloc[0]
    orc_bot = a5["oracle_bot_pct"].iloc[0]

    d.bar(xd - 0.18, top_v, width=0.34, color=teal, label="Top-5 high-risk (higher better)")
    d.bar(xd + 0.18, bot_v, width=0.34, color=rust, alpha=0.85, label="Bottom-5 low-risk (lower better)")
    d.axhline(orc_top, color=teal, ls="--", lw=1.0, alpha=0.85)
    d.axhline(orc_bot, color=rust, ls=":", lw=1.1, alpha=0.85)
    d.text(3.45, orc_top + 1.4, f"Oracle {orc_top:.0f}%", ha="right", fontsize=6.8, color=teal)
    d.text(
        3.45, orc_bot - 5.2, f"Oracle {orc_bot:.0f}%", ha="right", fontsize=6.8, color=rust,
        bbox=dict(facecolor="white", edgecolor="none", alpha=0.88, pad=1.2),
    )
    for idx_d, (tv, bv) in enumerate(zip(top_v, bot_v)):
        d.text(idx_d - 0.18, tv + 1.2, f"{tv:.1f}", ha="center", fontsize=6.9, color=ink, weight="bold")
        d.text(idx_d + 0.18, bv + 1.2, f"{bv:.1f}", ha="center", fontsize=6.9, color=rust)
    d.text(
        0.02, 0.04,
        f"Colony $r$: linear {ant_corr.loc['linear_count','pearson_r']:.2f} $\\rightarrow$ cap-20 {ant_corr.loc['cap_20','pearson_r']:.2f}",
        transform=d.transAxes, fontsize=7.2, color=ink, bbox=dict(facecolor="white", edgecolor="none", alpha=0.8, pad=1.5),
    )
    d.set_xticks(xd, labels_d, fontsize=7.5)
    d.set(ylabel="Observed qPCR prevalence (%)", ylim=(38, 113))
    d.legend(loc="upper left", fontsize=6.8, handlelength=1.1)

    export(f, "contact_prioritization")


def plot_contact_operational():
    f, (a, b, c, d) = sheet(6.6)
    react = pd.read_csv(DATA / "reactive_tracing.csv")
    roll = pd.read_csv(DATA / "multiday_rolling.csv")
    bsub = pd.read_csv(DATA / "budget_substitution.csv")
    audit = pd.read_csv(DATA / "facility_audit.csv")

    # Panel a: Reactive post-exposure tracing (m=10 index cases, B=20% exposed, 6-site mean)
    title(a, "a", "Reactive contact tracing ($m=10$, $B=20\\%$)")
    r_sub = (
        react.query("m_cases == 10 and budget_frac == 0.20")
        .groupby(["beta", "site", "method"])[["recall_oracle_pct", "worst_regret_pct"]]
        .mean()
        .groupby(["beta", "method"])
        .mean()
        .reset_index()
    )
    betas = [0.02, 0.05, 0.10, 0.20]
    for col_k, col_c, sty, lbl in [
        ("linear", grey, "o-", "Linear (regret 24.5%)"),
        ("degree", blue, "^-", "Degree (regret 47.7%)"),
        ("minimax_k", gold, "s--", "Minimax $k^*$ (17.0%)"),
        ("minimax_milp", teal, "D-", "Minimax LP (12.0%)"),
    ]:
        sub = r_sub[r_sub.method == col_k].set_index("beta").loc[betas]
        a.plot(betas, sub["recall_oracle_pct"], sty, ms=4.4, lw=1.65, color=col_c, label=lbl)
    a.set_xscale("log")
    a.set_xticks(betas, ["0.02", "0.05", "0.10", "0.20"], fontsize=7.8)
    a.minorticks_off()
    a.set(xlabel="Per-contact transmission probability $\\beta$", ylabel="Infected contacts caught (% oracle)", ylim=(60, 102.5))
    a.legend(loc="lower right", fontsize=6.9, handlelength=1.3)

    # Panel b: Multi-day rolling contact history (Malawi Days 7-13 & Workplace Days 5-9, B=10%, beta=0.10)
    title(b, "b", "Multi-day pooling cures prospective drift")
    m_mal = (
        roll.query("site == 'Malawi village' and budget_frac == 0.10 and beta == 0.10")
        .groupby(["n_hist", "method"])["reduction_pct"]
        .mean()
        .unstack()
    )
    m_wrk = (
        roll.query("site == 'Workplace' and budget_frac == 0.10 and beta == 0.10")
        .groupby(["n_hist", "method"])["reduction_pct"]
        .mean()
        .unstack()
    )
    b.plot(m_mal.index, m_mal["minimax_milp"], "D-", ms=4.5, lw=1.8, color=teal, label="Malawi: Exact MILP")
    b.plot(m_mal.index, m_mal["linear"], "o--", ms=4.0, lw=1.5, color=grey, label="Malawi: Linear")
    b.plot(m_wrk.index, m_wrk["minimax_milp"], "s-", ms=4.2, lw=1.6, color=blue, label="Office: Exact MILP")
    b.plot(m_wrk.index, m_wrk["linear"], "^--", ms=3.8, lw=1.4, color=rust, label="Office: Linear")
    b.annotate(
        "+11.8 pp", xy=(7, m_mal.loc[7, "minimax_milp"]), xytext=(5.55, 46.8),
        fontsize=7.3, color=teal, weight="bold",
    )
    b.set_xticks([1, 2, 3, 5, 7])
    b.set(xlabel="Prior active days pooled ($n$)", ylabel="Next-day SIR reduction (%)", ylim=(21, 50.5))
    b.legend(loc="lower right", ncol=2, fontsize=6.7, handlelength=1.3, columnspacing=0.7)

    # Panel c: Isolation budget-substitution curve in Malawi (beta=0.10)
    title(c, "c", "Isolation headcount saved in Malawi ($\\beta=0.10$)")
    bm = (
        bsub.query("site == 'Malawi village'")
        .groupby(["budget_frac", "method"])["sir_red_10_pct"]
        .mean()
        .unstack()
    )
    xs = bm.index.to_numpy() * 100.0
    for col_k, col_c, sty, lbl in [
        ("linear", grey, "o-", "Linear volume"),
        ("degree", blue, "^:", "Degree ($k=1$)"),
        ("minimax_k", gold, "s--", "Minimax $k^*$"),
        ("minimax_milp", teal, "D-", "Exact MILP"),
    ]:
        c.plot(xs, bm[col_k], sty, ms=3.6, lw=1.6, color=col_c, label=lbl)
    # Annotate exact 20% linear -> 9.0% MILP substitution (55% headcount saved!)
    y_lin20 = float(bm.loc[0.20, "linear"])
    c.annotate(
        "", xy=(9.02, y_lin20), xytext=(20.0, y_lin20),
        arrowprops=dict(arrowstyle="->", color=rust, lw=1.6),
    )
    c.plot([9.02, 9.02], [0, y_lin20], ":", color=rust, lw=0.9)
    c.plot([20.0, 20.0], [0, y_lin20], ":", color=grey, lw=0.9)
    c.text(
        14.6, y_lin20 - 2.2, "55% fewer\nisolated",
        ha="center", va="top", fontsize=7.3, color=rust, weight="bold",
        bbox=dict(facecolor="white", edgecolor="none", alpha=0.85, pad=1.0),
    )
    c.set(xlabel="Isolation budget $B$ (% of active villagers)", ylabel="Outbreak reduction (%)", xlim=(1, 31), ylim=(0, 74))
    c.legend(loc="lower right", fontsize=7.0, handlelength=1.3)

    # Panel d: Pre-outbreak facility audit (38 facility-days + 6 site means)
    title(d, "d", "Pre-outbreak facility audit ($B=10\\%$)")
    d.scatter(audit["rank_div"], audit["linear_regret10_pct"], s=18, color=light_grey, edgecolors=grey, lw=0.5, alpha=0.85, label="Individual days ($n=38$)")
    site_m = audit.groupby("site")[["rank_div", "linear_regret10_pct"]].mean()
    site_colors = {
        "Malawi village": rust,
        "High school": gold,
        "Workplace": blue,
        "Primary school": teal,
        "Conference": grey,
        "Hospital ward": ink,
    }
    offsets = {
        "Malawi village": (-0.11, 2.5),
        "High school": (0.02, 1.8),
        "Workplace": (-0.065, -4.5),
        "Primary school": (0.02, 1.5),
        "Conference": (0.02, -3.2),
        "Hospital ward": (0.02, 1.6),
    }
    short_names = {
        "Malawi village": "Malawi",
        "High school": "High sch.",
        "Workplace": "Office",
        "Primary school": "Prim. sch.",
        "Conference": "Conf.",
        "Hospital ward": "Hospital",
    }
    for sname, row in site_m.iterrows():
        d.scatter(row["rank_div"], row["linear_regret10_pct"], s=58, color=site_colors[sname], edgecolors="white", lw=0.8, zorder=4)
        dx, dy = offsets[sname]
        d.text(row["rank_div"] + dx, row["linear_regret10_pct"] + dy, short_names[sname], fontsize=7.4, color=ink, weight="bold")
    # Linear trend line over site means
    z = np.polyfit(site_m["rank_div"], site_m["linear_regret10_pct"], 1)
    xr = np.linspace(0.05, 0.68, 50)
    d.plot(xr, np.polyval(z, xr), "--", color=ink, lw=1.0, alpha=0.6)
    r_day = audit["rank_div"].corr(audit["linear_regret10_pct"])
    r_site = site_m["rank_div"].corr(site_m["linear_regret10_pct"])
    d.text(
        0.04, 0.85,
        f"Day $r={r_day:.2f}$, site $r={r_site:.2f}$",
        transform=d.transAxes, fontsize=7.5, color=ink,
        bbox=dict(facecolor="white", edgecolor="none", alpha=0.85, pad=1.5),
    )
    d.axhline(10, color=teal, ls=":", lw=0.85, alpha=0.8)
    d.text(0.67, 11.2, "10% safe zone", ha="right", fontsize=6.7, color=teal)
    d.set(xlabel="Pre-outbreak rank divergence $1-\\rho_{\\mathrm{S}}(\\mathrm{lin},\\mathrm{deg})$", ylabel="Linear worst concave regret (%)", xlim=(0.0, 0.72), ylim=(0, 56))

    export(f, "contact_tracing_operational")


def plot_human_learning_outreach():
    f, (a, b, c, d) = sheet(6.6)
    dc = pd.read_csv(DATA / "duolingo_dose_curves.csv")
    da = pd.read_csv(DATA / "duolingo_t8_allocation.csv")
    sd = pd.read_csv(DATA / "star_digital_dose_curve.csv")
    sr = pd.read_csv(DATA / "star_digital_regimes.csv").set_index("regime")
    sk = pd.read_csv(DATA / "star_digital_rank_tail.csv")
    sc = pd.read_csv(DATA / "star_digital_channels.csv").set_index("group")

    # Panel a: Duolingo 6.99M next-session human recall curves (concave saturation + 3x steeper error slope)
    title(a, "a", "Human memory concavity (Duolingo, 6.99M pairs)")
    for strat, col, sty, lbl in [
        ("all_correct", teal, "o-", "Prior session correct ($n=5.80$M)"),
        ("had_error", rust, "s-", "Prior session error ($n=1.12$M)"),
    ]:
        sub = dc[dc.stratum == strat].sort_values("c")
        a.plot(sub.c, sub.next_recall * 100.0, sty, ms=4.5, lw=1.8, color=col, label=lbl)
        a.fill_between(sub.c, sub.next_recall_lo * 100.0, sub.next_recall_hi * 100.0, color=col, alpha=0.18)
    a.annotate("+4.6 pp", xy=(1.5, 83.7), xytext=(1.65, 81.4), fontsize=7.3, color=rust, weight="bold")
    a.annotate("+1.5 pp", xy=(1.5, 91.3), xytext=(1.55, 93.3), fontsize=7.3, color=teal, weight="bold")
    a.set_xticks([1, 2, 3, 4, 5, 6])
    a.set(xlabel="Repetitions in current session ($c$)", ylabel="Next-session recall (%)", ylim=(79.5, 95.5))
    a.legend(loc="lower right", fontsize=7.0, handlelength=1.3)

    # Panel b: Exact T8 matched-budget reallocation in Duolingo (surviving within-user-day-lag FE!)
    title(b, "b", "T8 reallocation survives within-learner controls")
    order_b = [
        ("T8_selected_vs_reverse_pooled", "3+1 vs 1+3\n(pooled)"),
        ("T8_selected_vs_reverse_within_user_day_lag_FE", "3+1 vs 1+3\n(user-day-lag FE)"),
        ("T8_selected_vs_equal_2plus2_pooled", "3+1 vs 2+2\n(vs balanced)"),
    ]
    da_i = da.set_index("contrast")
    yb = np.arange(len(order_b))
    vals_b = [da_i.loc[k, "gain_pp"] for k, _ in order_b]
    lo_b = [da_i.loc[k, "gain_pp"] - da_i.loc[k, "ci_lo_pp"] for k, _ in order_b]
    hi_b = [da_i.loc[k, "ci_hi_pp"] - da_i.loc[k, "gain_pp"] for k, _ in order_b]
    cols_b = [teal, blue, gold]
    b.barh(yb, vals_b, height=0.48, color=cols_b, alpha=0.88)
    b.errorbar(vals_b, yb, xerr=[lo_b, hi_b], fmt="none", ecolor=ink, elinewidth=1.3, capsize=3)
    b.axvline(0, color=ink, lw=0.8)
    for idx_b, (v, hi_e) in enumerate(zip(vals_b, hi_b)):
        b.text(v + hi_e + 0.14, idx_b, f"+{v:.2f} pp", va="center", fontsize=7.6, color=ink, weight="bold")
    b.set_yticks(yb, [lbl for _, lbl in order_b], fontsize=7.8)
    b.invert_yaxis()
    b.set(xlabel="Recall gain per word pair (pp, 95% user-cluster CI)", xlim=(-0.2, 6.8))
    b.grid(axis="x", color="#e5ebee", lw=0.7)
    b.grid(axis="y", visible=False)

    # Panel c: Star Digital RCT (N=25,303) — Observational confounding vs Randomized S-curve causal lift
    title(c, "c", "Randomized S-curve lift (Star Digital, $N=25{,}303$)")
    xc = np.arange(len(sd))
    lift = sd["lift_pp"].to_numpy()
    err_lo = lift - sd["ci_lo_pp"].to_numpy()
    err_hi = sd["ci_hi_pp"].to_numpy() - lift
    bar_cols = [grey if i < 4 else (teal if i == 4 else blue) for i in range(len(sd))]
    c.axhline(0, color=ink, lw=0.8)
    c.bar(xc, lift, width=0.58, color=bar_cols, alpha=0.85)
    c.errorbar(xc, lift, yerr=[err_lo, err_hi], fmt="none", ecolor=ink, elinewidth=1.0, capsize=2.5)
    # Regime brackets: c<=5 (+0.26 pp) vs c>5 (+5.82 pp, jump +5.56 pp p=0.011)
    c.axvline(3.5, color=rust, lw=1.0, ls="--")
    c.text(1.5, 21.3, "$c\\leq 5$: +0.3 pp\n(flat / zero)", ha="center", va="top", fontsize=7.1, color=grey, weight="bold")
    c.text(5.5, 21.3, "$c>5$: +5.8 pp\n(jump +5.6 pp, $p=0.011$)", ha="center", va="top", fontsize=7.1, color=rust, weight="bold")
    c.set_xticks(xc, sd["bin_label"], fontsize=7.6)
    c.set(xlabel="Impression opportunities ($c$)", ylabel="Randomized causal lift (pp)", ylim=(-9.5, 23.0))

    # Panel d: Impression rank-tail waste L(K) & distinct-site reinforcement (Star Digital RCT)
    title(d, "d", "Saturated tail waste $L(K)$ and multi-site lift")
    d.plot(sk["cap_K"], sk["L_K_tail_imp_pct"], "o-", ms=3.8, lw=1.8, color=rust, label="Tail impressions $L(K)$ (%)")
    d.plot(sk["cap_K"], sk["users_exceeding_K_pct"], "s--", ms=3.5, lw=1.5, color=blue, label="Users above cap $K$ (%)")
    d.axvline(10, color=ink, lw=0.8, ls=":")
    d.annotate(
        "52.5% of spend\non 14.9% of users", xy=(10, 52.5), xytext=(1.15, 24),
        arrowprops=dict(arrowstyle="->", color=rust, lw=1.05),
        fontsize=7.1, color=rust, weight="bold",
        bbox=dict(facecolor="white", edgecolor="none", alpha=0.85, pad=1.2),
    )
    # Compact inset badge in open upper-right space showing randomized distinct-site reinforcement
    s1 = sc.loc["1_site", "lift_pp"]
    s2 = sc.loc["2_sites", "lift_pp"]
    s3 = sc.loc["3+_sites", "lift_pp"]
    d.text(
        0.52, 0.54,
        f"Distinct-site causal lift:\n  1 site:   {s1:+.1f} pp (n.s.)\n  2 sites:  {s2:+.1f} pp\n  3+ sites: {s3:+.1f} pp ($p<0.05$)",
        transform=d.transAxes, fontsize=6.9, color=ink,
        bbox=dict(facecolor="#f6f9fa", edgecolor="#c5d1d8", lw=0.7, pad=3.2),
    )
    d.set_xscale("log")
    d.set_xticks([1, 2, 5, 10, 20, 50, 100], ["1", "2", "5", "10", "20", "50", "100"], fontsize=7.6)
    d.minorticks_off()
    d.set(xlabel="Frequency cap $K$ (impressions per user)", ylabel="Share of campaign (%)", ylim=(-2, 102))
    d.legend(loc="upper right", fontsize=6.9, handlelength=1.3)

    export(f, "human_learning_outreach")


if __name__ == "__main__":
    plot_triage_and_drift()
    plot_contact_prioritization()
    plot_contact_operational()
    plot_human_learning_outreach()
    print("Generated all four practical figures.{pdf,png}")
