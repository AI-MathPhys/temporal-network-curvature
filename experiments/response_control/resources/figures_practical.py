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


if __name__ == "__main__":
    plot_triage_and_drift()
    plot_contact_prioritization()
    print("Generated practical_triage_drift.{pdf,png} and contact_prioritization.{pdf,png}")
