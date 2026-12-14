"""Render vector and preview figures solely from the derived tables and arrays."""

import argparse
import csv
import json
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.backends.backend_pdf import PdfPages
from scipy.ndimage import gaussian_filter1d

ink = "#142c40"
slate = "#52667a"
green = "#007e74"
gold = "#c66619"
grey = "#dfe8ec"
blue = "#3b68bc"
colors = [
    "#415467",
    "#415467",
    "#2972bb",
    "#c25821",
    "#009384",
    "#7e53ac",
    "#b68710",
    "#b7396b",
]
plt.rcParams.update(
    {
        "font.family": "DejaVu Sans",
        "text.color": ink,
        "axes.labelcolor": slate,
        "axes.edgecolor": grey,
        "xtick.color": slate,
        "ytick.color": slate,
        "font.size": 10,
        "pdf.fonttype": 42,
    }
)


def label(fig, x, y, s, size=10, c=ink, bold=False):
    fig.text(x, y, s, fontsize=size, color=c, weight="bold" if bold else "normal")


def page(title, sub, n, seed):
    f = plt.figure(figsize=(12, 9.6), facecolor="white")
    label(
        f,
        0.067,
        0.951,
        f"ROBOTARIUM    /    SEED {seed}      •      PROTOCOL 1.3",
        10,
        green,
        True,
    )
    label(f, 0.874, 0.951, f"{n}   /   2", 10, slate, True)
    label(f, 0.065, 0.900, title, 22, ink, True)
    label(f, 0.067, 0.864, sub, 11, slate)
    return f


def plots(out):
    def rows(name):
        with (out / (name + ".csv")).open() as f:
            return list(csv.DictReader(f))

    doc = json.loads((out / "summary.json").read_text())
    runs = {r["run"].split("_")[2]: r for r in doc["runs"]}
    codes = ["ps", "rs", "pu", "ru"]
    seed = doc["seed"]
    with PdfPages(out / "trajectories.pdf") as pdf:
        f = page(
            "Where the robots went after the cue tours",
            "Each panel follows the eight robots through the final 60 nominal seconds. Positions are in metres.",
            1,
            seed,
        )
        for k, code in enumerate(codes):
            r = runs[code]
            z = np.load(out / (r["run"] + ".npz"))
            x = gaussian_filter1d(z["xy_m"][~z["information_phase"]], 1.5, axis=0)
            left = 0.069 + (k % 2) * 0.473
            y = 0.497 - (k // 2) * 0.328
            ax = f.add_axes([left, y, 0.41, 0.273])
            ax.set_aspect("equal")
            ax.set_xlim(-1.54, 1.54)
            ax.set_ylim(-0.96, 0.96)
            ax.set_xticks([-1.5, -1, -0.5, 0, 0.5, 1, 1.5])
            ax.set_yticks([-0.75, -0.5, -0.25, 0, 0.25, 0.5, 0.75])
            ax.grid(color="#eaf0f4", linewidth=0.7)
            ax.set_axisbelow(True)
            ax.tick_params(labelsize=8, length=0, pad=4)
            ax.set_facecolor("#f9fbfc")
            title = (
                ("Persistent" if code[0] == "p" else "Rotating")
                + "   /   "
                + ("Single cue" if k < 2 else "Uncertain evidence")
            )
            label(f, left, y + 0.284, title, 12, ink, True)
            label(
                f,
                left + 0.308,
                y + 0.284,
                f"{len(r['video_in_target_ids'])} of 6 in range",
                10,
                green,
                True,
            )
            for j in range(8):
                col = colors[j]
                ax.plot(
                    *x[:, j].T,
                    color=col,
                    lw=1.5 if j >= 2 else 1.05,
                    alpha=0.85,
                    ls="-" if j >= 2 else "--",
                )
                ax.scatter(
                    *x[0, j], s=23, edgecolor=col, facecolor="white", lw=1, zorder=3
                )
                if j >= 2:
                    goal = np.array([0.95, 0]) + 0.34 * np.array(
                        [np.cos(j * np.pi / 4), np.sin(j * np.pi / 4)]
                    )
                    ax.scatter(*goal, s=54, marker="+", color=col, lw=1.35, zorder=4)
                ax.scatter(
                    *x[-1, j],
                    s=131,
                    facecolor=col,
                    edgecolor="white",
                    lw=0.85,
                    zorder=5,
                )
                ax.text(
                    *x[-1, j],
                    str(j),
                    ha="center",
                    va="center",
                    color="white",
                    fontsize=7.3,
                    weight="bold",
                    zorder=6,
                )
        label(
            f,
            0.067,
            0.100,
            "Open circles mark starts. Numbered circles mark endpoints. Crosses show the six recipients’ assigned targets.",
            10,
            slate,
        )
        label(
            f,
            0.067,
            0.073,
            "Dashed lines follow beacons 0 and 1. Solid lines follow recipients 2–7. The display uses light smoothing.",
            10,
            slate,
        )
        label(
            f,
            0.067,
            0.046,
            "A recipient must finish within 0.28 m of its own target and be confident to count as an arrival. Confidence comes from the log.",
            9.4,
            slate,
        )
        pdf.savefig(f)
        f.savefig(out / "paths.png", dpi=150)
        plt.close(f)
        f = page(
            "Physical visits and virtual cues",
            "The video measures proximity. The controller log identifies which visits carried a cue.",
            2,
            seed,
        )
        visits = rows("visits")
        eps = rows("episodes")
        ends = rows("endpoints")
        for k, code in enumerate(codes):
            name = runs[code]["run"]
            ax = f.add_axes([0.177, 0.745 - k * 0.103, 0.75, 0.079])
            ev = [e for e in eps if e["run"] == name]
            sel = [
                e
                for e in visits
                if e["run"] == name and e["logged_virtual_cue"] == "True"
            ]
            order = [6, 2, 4, 3, 7, 5] if seed == 910001 else list(range(2, 8))
            for e in ev:
                ax.scatter(
                    float(e["time_s"]), order.index(int(e["j"])), s=17, color=blue
                )
            for e in sel:
                ax.scatter(
                    float(e["log_s"]),
                    order.index(int(e["j"])),
                    s=44,
                    marker="D",
                    facecolor="none",
                    edgecolor=gold,
                    lw=1.3,
                )
            ax.set_yticks(range(6), order)
            ax.set_ylim(5.6, -0.6)
            ax.set_xlim(-2, 152)
            ax.grid(axis="x", color=grey)
            ax.set_axisbelow(True)
            ax.tick_params(length=0, labelsize=8)
            ax.set_xticks(np.arange(0, 151, 25))
            ax.tick_params(labelbottom=k == 3)
            label(f, 0.067, 0.788 - k * 0.103, code.upper(), 12, ink, True)
            label(f, 0.067, 0.766 - k * 0.103, "Recipient ID", 9, slate)
        label(f, 0.177, 0.391, "●   Video episode", 10, blue, True)
        label(f, 0.333, 0.391, "◇   Logged cue", 10, gold, True)
        label(f, 0.631, 0.391, "Nominal seconds from experiment start", 9, slate)
        label(f, 0.067, 0.349, "Endpoint error by robot", 13, ink, True)
        label(f, 0.547, 0.349, "Timing of video episodes", 13, ink, True)
        ax = f.add_axes([0.10, 0.143, 0.36, 0.175])
        for k, code in enumerate(codes):
            for r in ends:
                if r["run"] != runs[code]["run"]:
                    continue
                j = int(r["robot"])
                ax.scatter(
                    k + (j - 3.5) * 0.074,
                    float(r["error_mm"]),
                    s=39,
                    color=colors[j],
                    marker="s" if j < 2 else "o",
                )
        ax.set_xticks(range(4), [c.upper() for c in codes])
        ax.set_ylabel("Distance from log (mm)")
        ax.set_xlim(-0.55, 3.55)
        ax.set_ylim(bottom=0)
        ax.grid(axis="y", color=grey)
        ax.set_axisbelow(True)
        bx = f.add_axes([0.575, 0.143, 0.35, 0.175])
        for k, code in enumerate(codes):
            vals = [
                e
                for e in eps
                if e["run"] == runs[code]["run"] and e["timing_difference_s"]
            ]
            bx.scatter(
                [float(e["logged_s"]) for e in vals],
                [float(e["timing_difference_s"]) for e in vals],
                s=15,
                alpha=0.74,
                color=[blue, green, gold, "#944da0"][k],
                label=code.upper(),
            )
        bx.axhline(0, lw=0.85, color=slate)
        bx.grid(color=grey)
        bx.set_axisbelow(True)
        bx.set_ylabel("Video minus log (s)")
        bx.set_xlabel("Logged event time (s)")
        bx.legend(
            ncol=4,
            fontsize=8,
            loc="lower center",
            bbox_to_anchor=(0.5, -0.59),
            frameon=False,
            handletextpad=0.15,
        )
        label(
            f,
            0.067,
            0.075,
            "Squares mark beacons. Circles mark recipients.",
            9.6,
            slate,
        )
        label(
            f,
            0.067,
            0.049,
            "P = persistent, R = rotating, S = single cue, U = uncertain evidence.",
            9.4,
            slate,
        )
        pdf.savefig(f)
        f.savefig(out / "events.png", dpi=150)
        plt.close(f)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("out", type=Path, nargs="?", default=Path("results"))
    plots(ap.parse_args().out)
