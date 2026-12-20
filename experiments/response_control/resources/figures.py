"""Companion figures H3–H5. All series are produced from the deposited results."""

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
import pandas as pd
import numpy as np
from settings import DATA

mpl.rcParams.update(
    {
        "font.size": 9,
        "axes.titlesize": 10.4,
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
        "legend.fontsize": 8,
        "axes.linewidth": 0.65,
    }
)
ink = "#19374d"
teal = "#00867d"
gold = "#d99325"
blue = "#2266a0"
rust = "#c54c30"
grey = "#718796"
cols = [grey, blue, rust, teal]
labels = ["Pacing", "Delay-aware", "Feedback", "Guided"]
names = ["pacing", "delay", "feedback", "guided"]


def sheet(h=6.1):
    fig, A = plt.subplots(2, 2, figsize=(9.1, h))
    fig.subplots_adjust(
        left=0.10, right=0.98, bottom=0.11, top=0.93, hspace=0.60, wspace=0.33
    )
    for ax in A.flat:
        ax.set_axisbelow(True)
        ax.grid(axis="y", color="#e5ebee", lw=0.7)
    return fig, A.ravel()


def title(ax, k, label):
    ax.set_title(k + "   " + label, loc="left", pad=9)


def export(fig, name):
    for ext in ["pdf", "png"]:
        fig.savefig(
            DATA / (name + "." + ext),
            dpi=185,
            bbox_inches="tight",
            pad_inches=0.08,
            metadata={"CreationDate": None} if ext == "pdf" else None,
        )
    plt.close(fig)


def resources():
    f, (a, b, c, d) = sheet(6.6)
    title(a, "a", "Replay of wide-area arrivals")
    q = pd.read_parquet(DATA / "matched_exact.parquet").merge(
        pd.read_csv(DATA / "matched_replay.csv")
    )
    s = np.linspace(25, 135, 551)
    for policy, label, color, style in [
        ("synchronized", "Synchronized", grey, "-"),
        ("bursty", "Bursty", rust, "-"),
        ("staggered", "Staggered", blue, "-"),
        ("curvature_guided", "Guided", teal, "--"),
    ]:
        values = q[q.schedule == policy].critical_jobs_per_second
        y = np.mean(
            [np.searchsorted(v, s, side="right") / len(v) for v in values], axis=0
        )
        a.plot(s, 100 * y, style, c=color, lw=1.9, label=label)
    a.axhline(90, c=ink, lw=0.8, ls=":")
    a.set(
        xlim=(25, 135),
        ylim=(0, 104),
        xlabel="Service rate per receiver (jobs/s)",
        ylabel="Timely fraction (%)",
    )
    a.legend(
        loc="lower right", ncol=2, columnspacing=0.75, handlelength=1.4, fontsize=7
    )
    title(b, "b", "Nominal prediction before transmission")
    x = pd.read_csv(DATA / "before_deployment.csv").query('stage=="holdout"')
    for j in [0, 1, 3]:
        h = x[x.policy == names[j]]
        for k, v in enumerate(h.itertuples()):
            b.scatter(
                min(233, v.nominal),
                v.observed if np.isfinite(v.observed) else 246,
                marker=["o", "^", "d", "s"][j],
                s=19,
                facecolors="none",
                edgecolors=cols[j],
                linewidth=0.95,
                label=labels[j] if k == 0 else None,
            )
    b.plot([130, 230], [130, 230], ":", c=grey, zorder=0)
    b.set_yticks(
        [130, 155, 180, 205, 230, 246], ["130", "155", "180", "205", "230", ">230"]
    )
    b.set(
        xlim=(127, 237),
        ylim=(124, 254),
        xlabel="Predicted rate (units/s, clipped at 233)",
        ylabel="First passing rate",
    )
    b.legend(loc="lower right", handlelength=1, fontsize=7)
    title(c, "c", "Reliable service on the workstation")
    h = pd.read_csv(DATA / "live_summary.csv").query(
        "stage=='holdout' and scope=='all'"
    )
    for j in range(4):
        g = h[h.policy == names[j]]
        c.plot(
            g.speed,
            100 * g.met / g.blocks,
            ["o-", "^-", "d-", "s--"][j],
            ms=4,
            color=cols[j],
            label=labels[j],
            lw=1.4,
        )
    c.axhline(90, ls=":", c=ink, lw=0.8)
    c.set(
        xlabel="Provisioned rate per receiver (units/s)",
        ylabel="Blocks meeting target (%)",
        ylim=(-3, 106),
    )
    c.set_xticks([130, 155, 180, 205, 230])
    c.legend(
        loc="lower right", ncol=2, columnspacing=0.6, handlelength=1.2, fontsize=7.2
    )
    title(d, "d", "The service rule changes the ranking")
    m = pd.read_csv(DATA / "queue_extension.csv").query("speed==160")
    modes = ["clip", "fifo", "variable", "buffer", "pool"]
    for j in range(4):
        y = m[m.policy == names[j]].set_index("mode").loc[modes]
        d.bar(
            np.arange(5) + (j - 1.5) * 0.195,
            100 * y.deadline,
            width=0.18,
            color=cols[j],
        )
    d.set_xticks(range(5), ["Expiry", "FIFO", "Variable", "Buffer", "Pool"])
    d.set(
        ylabel="Timely fraction (%)",
        ylim=(0, 105),
        xlabel="Simulation at 160 units/s per receiver",
    )
    export(f, "service_requirements")


def decisions():
    f, (a, b, c, d) = sheet(6.3)
    title(a, "a", "Which decisions need a response?")
    x = (
        pd.read_csv(DATA / "phase_summary.csv")
        .query("d==10 and budget==.20 and ceiling==0 and cost==0")
        .set_index("menu")
        .loc[["open", "strict", "binned"]]
    )
    left = np.zeros(3)
    for k, col, l in [
        ("sufficient", teal, "Keep"),
        ("change", blue, "Switch"),
        ("identify", rust, "Unresolved"),
    ]:
        a.barh(range(3), x[k], left=left, height=0.54, color=col, label=l)
        left += x[k].values
    for j, v in enumerate(x.identify):
        a.text(355, j, str(v), va="center", color=rust, weight="bold")
    a.set_yticks(range(3), ["Open", "Strict", "Binned"])
    a.set(xlim=(0, 390), ylim=(-0.55, 3.05), xlabel="Networks at 10 μ (349 total)")
    a.legend(ncol=3, loc="upper left", handlelength=1.1, columnspacing=1)
    title(b, "b", "Sensitivity to different responses")
    x = pd.read_csv(DATA / "heterogeneity.csv").query("cost==0")
    h = x.assign(needs=x.stage == "identify").groupby(["scope", "menu"]).needs.sum()
    for j, l in enumerate(["shared", "source"]):
        v = h.loc[l].loc[["open", "strict", "binned"]]
        b.bar(
            np.arange(3) + (j - 0.5) * 0.34,
            v,
            width=0.32,
            color=[blue, rust][j],
            label=["Shared", "By source"][j],
        )
        for i, y in enumerate(v):
            b.text(i + (j - 0.5) * 0.34, y + 2, str(y), ha="center", fontsize=8)
    b.set_xticks(range(3), ["Open", "Strict", "Binned"])
    b.set(ylabel="Unresolved networks", ylim=(0, 108))
    b.legend(loc="upper center", ncol=2)
    title(c, "c", "Decision map under within-bin swaps")
    q = pd.read_csv(DATA / "phase_summary.csv").query(
        'menu=="binned" and ceiling==0 and cost==0'
    )
    v = q.pivot(index="budget", columns="d", values="identify") / q.pivot(
        index="budget", columns="d", values="n"
    )
    cm = LinearSegmentedColormap.from_list(
        "rate", ["#edf6f8", "#81c9ca", "#147981", "#123e58"]
    )
    c.grid(False)
    c.imshow(
        v * 100, cmap=cm, aspect="auto", vmin=0, vmax=max(20, v.values.max() * 100)
    )
    for (i, j), y in np.ndenumerate(v.values * 100):
        c.text(
            j,
            i,
            f"{y:.0f}",
            ha="center",
            va="center",
            color="white" if y > 11 else ink,
            fontsize=8,
        )
    c.set_xticks(range(len(v.columns)), v.columns)
    c.set_yticks(range(4), [5, 10, 20, 40])
    c.set(xlabel="Horizon D / μ", ylabel="Edit ceiling (%)")
    title(d, "d", "Observed stability and a guarantee")
    z = (
        pd.read_csv(DATA / "observation_burden.csv")
        .groupby("n")
        .mean(numeric_only=True)
    )
    for k, l, col in [
        ("observed_ok", "Actually within tolerance", teal),
        ("known_support", "Known support", blue),
        ("valid", "Worst-case bound", rust),
    ]:
        d.plot(z.index, z[k] * 100, "o-", ms=3, c=col, label=l)
    d.set_xscale("log")
    d.set(
        xlabel="Independent window draws (simulation)",
        ylabel="Decisions (%)",
        ylim=(-3, 107),
    )
    d.set_xticks([1, 100, 10000, 1e6], ["1", "100", "10,000", "1,000,000"])
    d.minorticks_off()
    d.legend(loc="center", bbox_to_anchor=(0.69, 0.44), fontsize=7.2)
    export(f, "decision_boundary")


def robot():
    x = pd.read_csv(DATA / "robot_allocations.csv").drop_duplicates("shape")
    y = (
        pd.read_csv(DATA / "navigation_means.csv")
        .query("selection=='all'")
        .set_index("arm")
    )
    f, (a, b) = plt.subplots(1, 2, figsize=(9.1, 3.1))
    f.subplots_adjust(wspace=0.32)
    title(a, "a", "Confidence under the original rules")
    a.scatter(x.single * 100, x.three * 100, c="#b9cbd2", s=22)
    for tag, label, dx, dy in [
        ("600-600", "Persistent", 2, 1),
        ("222-222", "Rotating", -16, 5),
        ("330-330", "3–3–0", -10, 5),
        ("321-321", "3–2–1", -1, 6),
        ("330-321", "Asymmetric", -25, -7),
    ]:
        r = x[x["shape"] == tag].iloc[0]
        a.scatter(
            r.single * 100, r.three * 100, c=teal if tag == "330-321" else blue, s=31
        )
        a.text(r.single * 100 + dx, r.three * 100 + dy, label, fontsize=8)
    a.set(
        xlabel="One-cue confidence (%)",
        ylabel="Three-cue confidence (%)",
        ylim=(-4, 80),
        xlim=(29, 104),
    )
    title(b, "b", "Arrival in held-out simulator runs")
    for k, reg in enumerate(["single", "three", "fine", "coarse"]):
        v = y.loc[["persistent", "rotating", "paired", "graded", "asymmetric"], reg]
        b.bar(
            np.arange(5) + (k - 1.5) * 0.20,
            v * 100,
            width=0.185,
            color=cols[k],
            label=["One cue", "Three cues", "12 cm", "38 cm"][k],
        )
    b.set_xticks(range(5), ["6–0–0", "2–2–2", "3–3–0", "3–2–1", "Asym."])
    b.set(ylabel="Reached own target (%)", ylim=(0, 122), xlabel="Cue allocation")
    b.legend(ncol=2, columnspacing=1, handlelength=1, fontsize=7, loc="upper left")
    export(f, "navigation_allocation")


if __name__ == "__main__":
    resources()
    decisions()
    if (DATA / "navigation_means.csv").exists():
        robot()
