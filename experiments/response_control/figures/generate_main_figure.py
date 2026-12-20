"""Supplementary synthesis. No primary figure is replaced."""

import matplotlib as mpl

from common_rc import OUT, np, pd

mpl.use("Agg")
import matplotlib.pyplot as plt

mpl.rcParams.update(
    {
        "font.size": 8.5,
        "font.family": "DejaVu Sans",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.labelcolor": "#263c4a",
        "axes.edgecolor": "#8b9ca4",
        "text.color": "#17344b",
        "xtick.color": "#375062",
        "ytick.color": "#375062",
        "legend.frameon": False,
        "legend.fontsize": 7,
        "pdf.fonttype": 42,
        "axes.linewidth": 0.7,
    }
)
blue = "#175b92"
green = "#008775"
orange = "#c85623"
gray = "#7893a0"
dark = "#213747"


def title(ax, i, s):
    ax.set_title(i + "   " + s, loc="left", weight="bold", fontsize=9.6, pad=9)
    ax.set_axisbelow(True)
    ax.grid(axis="y", alpha=0.17)


def export(fig, name):
    fig.savefig(
        OUT / (name + ".pdf"),
        bbox_inches="tight",
        pad_inches=0.1,
        metadata={"CreationDate": None},
    )
    fig.savefig(OUT / (name + ".png"), dpi=170, bbox_inches="tight", pad_inches=0.1)


def main():
    fig, axes = plt.subplots(3, 2, figsize=(8.8, 8.9))
    fig.subplots_adjust(hspace=0.68, wspace=0.38)
    a, b, c, d, e, f = axes.flat
    title(a, "a", "Two policies, one capacity decision")
    t = pd.read_csv(OUT / "mixture_transfer.csv").query(
        'scope=="all" and study=="confirm_144" and endpoint=="static"'
    )
    x = np.linspace(0, 1, 201)
    A, B = t.set_index("policy").loc[["A", "B"], ["k1", "k2"]].values
    left = (A[0] - B[0]) * (1 - x) * 100
    right = (B[1] - A[1]) * x * 100
    a.plot(x, left, "--", c=blue, label="K = 1")
    a.plot(x, right, "--", c=orange, label="K = 2")
    a.plot(x, np.maximum(left, right), c=dark, lw=1.8, label="Worst case")
    r = t[t.policy == "pilot_mix"].iloc[0]
    a.scatter(r.share_A, r.worst * 100, c=green, zorder=4, label="Pilot choice")
    a.set(
        xlabel="Fraction of blocks using A",
        ylabel="Admission regret (pp)",
        ylim=(0, 13),
    )
    a.legend(
        loc="lower center", ncol=2, columnspacing=0.8, fontsize=6.4, handlelength=1.4
    )
    title(b, "b", "Transfer to later windows")
    z = (
        pd.read_csv(OUT / "heldout_summary.csv")
        .query('menu=="open" and subset=="full"')
        .set_index("method")
    )
    x = (
        pd.read_csv(OUT / "generalization.csv")
        .merge(pd.read_csv(OUT / "sources.csv"))
        .query('protocol=="fold"')
    )
    loss = [
        x.groupby("family").worst.mean().mean(),
        *z.loc[["pure", "single", "mixed", "scenario", "diversity"], "worst"].values,
    ]
    b.barh(
        np.arange(6),
        np.array(loss) * 100,
        color=[green, blue, gray, blue, gray, gray],
        height=0.62,
    )
    b.set_yticks(
        range(6),
        ["Transferred rule", "Pure", "Single hit", "Mixture", "Scenario", "Diversity"],
    )
    b.invert_yaxis()
    b.set(xlabel="Mean worst local regret (pp)", xlim=(0, 1.3))
    title(c, "c", "Local choice, collective outcomes")
    x = pd.read_csv(OUT / "cascade_decisions.csv").query(
        'd==10 and menu=="probe" and method=="selective" and p==.5'
    )
    c.axvline(0, c=gray, lw=0.8)
    c.axhline(0, c=gray, lw=0.8)
    c.scatter(
        x.benefit * 100,
        x.suppression * 100,
        s=20,
        c=np.where(x.joint, green, orange),
        alpha=0.8,
        edgecolors="white",
        linewidth=0.35,
    )
    c.text(
        0.98,
        0.13,
        f"Both positive in {int(x.joint.sum())} of {len(x)} cases",
        transform=c.transAxes,
        ha="right",
        va="bottom",
        fontsize=7.5,
    )
    c.set(xlabel="Two-hit reach gain (pp)", ylabel="SI suppression (pp)")
    title(d, "d", "Fixed-record capacity requirements")
    x = pd.read_csv(OUT / "capacity_tradeoffs.csv").query('study=="shared_809"')
    for j, (name, label, color) in enumerate(
        [
            ("staggered", "Staggered", gray),
            ("delay_aware", "Delay-aware", orange),
            ("curvature_guided", "Guided", green),
        ]
    ):
        d.bar(
            np.arange(4) + (j - 1) * 0.245,
            x[x.schedule == name].K,
            width=0.23,
            color=color,
            label=label,
        )
    d.set_xticks(range(4), ["80", "90", "95", "99"])
    d.set(
        ylim=(0, 3.75),
        xlabel="Pooled admission target (%)",
        ylabel="Slots per receiver",
    )
    d.legend(loc="upper left", ncol=3, columnspacing=0.7, handlelength=1.3)
    title(e, "e", "Resolving nine uncertain decisions")
    x = pd.read_csv(OUT / "measurement_efficiency.csv").query('group=="uncertain"')
    for method, label, color, marker in [
        ("minimax", "Regret", blue, "o"),
        ("information", "Information", orange, "s"),
        ("uniform", "Uniform", gray, "^"),
        ("frequency", "Frequency", green, "d"),
    ]:
        y = x[x.method == method]
        e.plot(
            range(6),
            y.certified * 100,
            "-",
            marker=marker,
            ms=3,
            lw=1.2,
            c=color,
            label=label,
        )
    e.set_xticks(range(6), ["0", "1", "2", "4", "8", "16"])
    e.set(xlabel="Response measurements", ylabel="Certified paths (%)", ylim=(-4, 107))
    e.legend(loc="lower right", ncol=2)
    title(f, "f", "New UDP traffic, 23 reset blocks")
    y = pd.read_csv(OUT / "prospective_summary.csv").query(
        'scope=="passing" and endpoint=="y"'
    )
    v = y[y.menu == "batch"].set_index("method")
    rates = np.r_[y.worst.iloc[0], v.loc[["A", "B", "M"], "worst"]] * 100
    f.bar(range(4), rates, width=0.61, color=[green, blue, orange, gray])
    for j, val in enumerate(rates):
        f.text(j, val + 0.09, f"{val:.2f}", ha="center", fontsize=8)
    f.set_xticks(range(4), ["Full menu\nA = B = M", "Batch A", "Batch B", "Batch mix"])
    f.set(ylabel="Worst admission regret (pp)", ylim=(0, 3.35))
    export(fig, "response_control")


if __name__ == "__main__":
    main()
