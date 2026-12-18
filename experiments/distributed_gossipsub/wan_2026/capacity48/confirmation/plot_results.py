"""Optional figure regeneration with Matplotlib. Input is the public block table."""

import csv
from pathlib import Path

import matplotlib.pyplot as plt

results = Path(__file__).resolve().parent / "results"
with (results / "blocks.csv").open(encoding="utf-8", newline="") as f:
    rows = list(csv.DictReader(f))
fig, axes = plt.subplots(1, 3, figsize=(12, 5.55))
fig.subplots_adjust(left=0.055, right=0.975, bottom=0.20, top=0.68, wspace=0.21)
ink = "#19334c"
teal = "#007568"
orange = "#c65311"
fig.text(
    0.03,
    0.906,
    "Which schedule delivered more messages within 140 ms?",
    size=18,
    color=ink,
    weight="bold",
)
fig.text(
    0.03,
    0.84,
    "Schedule A minus schedule B, in percentage points. Each row compares one topology at both capacities.",
    size=11,
    color=ink,
)
for ax, fleet in zip(axes, ("F1", "F2", "F3"), strict=True):
    group = [r for r in rows if r["fleet"] == fleet]
    wins = sum(min(float(r["gain1"]), float(r["gain2"])) > 0 for r in group)
    ax.set_title(
        f"{fleet}     {wins} of 8 reversals",
        loc="left",
        color=ink,
        size=12,
        pad=12,
        weight="bold",
    )
    ax.set_xlim(-11, 11)
    ax.set_ylim(8.6, 0.4)
    ax.set_xticks([-10, -5, 0, 5, 10], ["−10", "−5", "0", "+5", "+10"])
    ax.set_yticks(range(1, 9))
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0, colors=ink, pad=5)
    ax.grid(axis="x", color="#dae4ea", lw=0.7)
    ax.axvline(0, color=ink, lw=1.2)
    for r in group:
        y = int(r["block"])
        x1, x2 = float(r["gain1"]), -float(r["gain2"])
        ax.plot([x1, x2], [y, y], lw=2, color="#9dafbf", zorder=2)
        for x, color, marker in [(x1, teal, "o"), (x2, orange, "s")]:
            ax.scatter(
                x,
                y,
                edgecolors=color,
                facecolors=color if r["strict"] == "True" else "white",
                linewidths=1.7,
                s=46,
                marker=marker,
                zorder=3,
            )
    ax.text(0.006, -0.19, "B leads", transform=ax.transAxes, color=ink, size=10)
    ax.text(
        0.99, -0.19, "A leads", ha="right", transform=ax.transAxes, color=ink, size=10
    )
fig.text(0.03, 0.045, "●  Capacity one", color=teal, size=11, weight="bold")
fig.text(0.205, 0.045, "■  Capacity two", color=orange, size=11, weight="bold")
fig.text(
    0.385,
    0.045,
    "Hollow markers indicate blocks excluded by the stricter timing check.",
    color=ink,
    size=10.5,
)
fig.savefig(results / "crossover.png", dpi=165, facecolor="white")
