"""Generate the vector figure for the trajectory supplement from summary tables alone."""

import argparse
from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
import pandas as pd
from matplotlib.lines import Line2D
from matplotlib.ticker import MaxNLocator

NAVY, TEAL, RUST = "#1B365D", "#007D78", "#BB5326"
ROWS = [
    ("Shorter radius", "radius_2.5", "radius_15"),
    ("Longer radius", "radius_7.5", "radius_35"),
    ("Briefer minimum", "dwell_14", "dwell_1"),
    ("Longer minimum", "dwell_140", "dwell_3"),
    ("Faster split", "gap_1", "gap_1"),
    ("Slower split", "gap_70", "gap_3"),
    ("No hysteresis", "exit_1.0", "exit_1.0"),
    ("Coarser sampling", "stride_7", "stride_2"),
    ("Forward cone", "cone_True", None),
]


def draw(root, dest):
    mpl.rcParams.update(
        {
            "font.size": 8.2,
            "pdf.fonttype": 42,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.edgecolor": "#8593A4",
            "axes.labelcolor": NAVY,
            "xtick.color": "#374D63",
            "ytick.color": "#374D63",
        }
    )
    fig = plt.figure(figsize=(7.05, 5.45))
    axes = [
        fig.add_axes(box)
        for box in [
            (0.085, 0.626, 0.397, 0.29),
            (0.572, 0.626, 0.397, 0.29),
            (0.238, 0.108, 0.326, 0.352),
            (0.649, 0.108, 0.32, 0.352),
        ]
    ]
    for i, (folder, color, title, leg) in enumerate(
        [
            ("fish", TEAL, "Zebrafish dyads", ["2.5 cm", "5 cm", "7.5 cm"]),
            ("cells", RUST, "Cell triplets", ["15 µm", "25 µm", "35 µm"]),
        ]
    ):
        src = root / folder
        tails = pd.read_csv(src / "spectra.csv").query("width==120")
        ax = axes[i]
        ax.grid(axis="y", color="#E3E8EF", linewidth=0.6)
        for view, label, ls, c in zip(
            [ROWS[0][i + 1], "primary", ROWS[1][i + 1]],
            leg,
            ["--", "-", ":"],
            [RUST, NAVY, TEAL],
        ):
            s = tails[tails.view == view]
            ax.plot(
                s.m,
                s["tail"],
                ls,
                color=c,
                label=label,
                linewidth=1.65,
                marker="o" if i else None,
                markersize=3,
            )
        ax.set_xlim(
            1,
            tails[tails.view.isin([ROWS[0][i + 1], "primary", ROWS[1][i + 1]])].m.max(),
        )
        ax.xaxis.set_major_locator(MaxNLocator(integer=True, nbins=6))
        ax.set_ylim(bottom=0)
        ax.set_xlabel("Encounter rank, $m$")
        ax.set_ylabel("Rank tail, $L(m)$")
        ax.legend(frameon=False, fontsize=7.8)
        ax.set_title(title, loc="left", weight="bold", color=NAVY, pad=8)
        ds = pd.read_csv(src / "sensitivity.csv").query("width==120").set_index("view")
        ms = (
            pd.read_csv(src / "motion.csv")
            .query("reference=='continuous'")
            .set_index("model")
        )
        for j, row in enumerate(ROWS):
            key = row[i + 1]
            if not key:
                continue
            for panel, table, col, scale in [
                (2, ds, "distance", 1),
                (3, ms, "relative_reduction", 100),
            ]:
                est, lo, hi = (
                    table.loc[key, [col, "p025", "p975"]].to_numpy(dtype=float) * scale
                )
                y = j + (-0.15 if i == 0 else 0.15)
                axes[panel].plot([lo, hi], [y, y], color=color, linewidth=1.15)
                axes[panel].scatter(est, y, s=14, marker="os"[i], color=color, zorder=4)
    for j, ax in enumerate(axes):
        ax.tick_params(length=2.5, pad=3)
        x, y, _w, h = ax.get_position().bounds
        fig.text(
            x - 0.064 if j < 2 else (0.019 if j == 2 else 0.60),
            y + h + 0.018,
            "abcd"[j],
            color=NAVY,
            fontsize=11,
            weight="bold",
        )
        if j < 2:
            continue
        ax.set_ylim(8.55, -0.55)
        ax.axvline(0, color="#8A9CAF", linewidth=0.8)
        for k in range(0, 9, 2):
            ax.axhspan(k - 0.5, k + 0.5, color="#F1F5F9", zorder=-3)
        ax.set_yticks(range(9), [r[0] for r in ROWS] if j == 2 else [])
        ax.tick_params(axis="y", length=0, pad=6)
        ax.spines["left"].set_visible(False)
        ax.set_title(
            ["Definition sensitivity", "Held-out motion"][j - 2],
            loc="left",
            weight="bold",
            color=NAVY,
            pad=8,
        )
        ax.set_xlabel(["Maximum absolute tail gap", "MSE reduction (%)"][j - 2])
        ax.xaxis.set_major_locator(MaxNLocator(nbins=5))
    fig.legend(
        handles=[
            Line2D([], [], color=c, marker=m, label=l, markersize=4)
            for c, m, l in [(TEAL, "o", "Zebrafish"), (RUST, "s", "Cells")]
        ],
        ncol=2,
        frameon=False,
        loc="lower left",
        bbox_to_anchor=(0.31, 0.946),
    )
    fig.savefig(dest, metadata={"CreationDate": None})
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("results", type=Path)
    p.add_argument("destination", type=Path)
    args = p.parse_args()
    draw(args.results, args.destination)
