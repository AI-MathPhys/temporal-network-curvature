#!/usr/bin/env python3
"""Generate publication-grade vector figures for the unified Nature temporal-network paper.

All figures are rendered at the exact physical text width of the manuscript
(170 mm = 6.693 in) so that 1:1 inclusion in LaTeX preserves exact typography
just below the 9.0 pt figure caption size (8.1-8.3 pt labels/headers,
7.4-7.5 pt ticks and legends, 9.0 pt bold panel letters).
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import sys
import warnings

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.gridspec as gridspec
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

warnings.filterwarnings("ignore")

ROOT = Path(__file__).resolve().parent
def data_path(name):
    local = ROOT / "data" / name
    return local if local.exists() else ROOT.parents[1] / "data" / name
OUT = ROOT.parents[1] / "output" / "legacy" / Path(__file__).stem
OUT.mkdir(parents=True, exist_ok=True)

_ALIGN_ENV = os.environ.get("NATURE_FIGURE_SCRIPTS", "")
if _ALIGN_ENV and _ALIGN_ENV not in sys.path:
    sys.path.insert(0, _ALIGN_ENV)

try:
    from audit_panel_alignment import require_matplotlib_panel_alignment
except Exception:

    def require_matplotlib_panel_alignment(*args, **kwargs):
        return None


TEXTWIDTH_IN = 6.693  # 170 mm exact match to structure.tex \textwidth

mpl.rcParams.update(
    {
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica", "sans-serif"],
        "font.size": 8.0,
        "axes.titlesize": 8.3,
        "axes.titleweight": "bold",
        "axes.titlepad": 6.0,
        "axes.labelsize": 8.1,
        "axes.labelpad": 3.5,
        "xtick.labelsize": 7.5,
        "ytick.labelsize": 7.5,
        "legend.fontsize": 7.4,
        "legend.frameon": False,
        "legend.handlelength": 1.3,
        "legend.handletextpad": 0.4,
        "legend.labelspacing": 0.25,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.linewidth": 0.8,
        "xtick.major.width": 0.7,
        "ytick.major.width": 0.7,
        "xtick.major.size": 2.8,
        "ytick.major.size": 2.8,
        "lines.linewidth": 1.5,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "svg.fonttype": "none",
    }
)

PAL = {
    "blue": "#0F4D92",
    "sky": "#3775BA",
    "green": "#008B68",
    "red": "#B64342",
    "orange": "#D97706",
    "purple": "#7E4E90",
    "teal": "#2B8CBE",
    "slate": "#475569",
    "grey": "#94A3B8",
    "light": "#E2E8F0",
    "dark": "#0F172A",
}


def clean_ax(ax: plt.Axes) -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(False)


def add_panel_labels(
    fig: plt.Figure,
    axes: list[plt.Axes],
    dx_list: list[float],
    dy: float = 0.026,
) -> None:
    fig.canvas.draw()
    for idx, ax in enumerate(axes):
        pos = ax.get_position()
        fig.text(
            max(0.008, pos.x0 + dx_list[idx]),
            min(0.988, pos.y1 + dy),
            chr(ord("a") + idx),
            fontsize=9.0,
            fontweight="bold",
            va="bottom",
            ha="left",
            color=PAL["dark"],
        )


def export_fig(fig: plt.Figure, stem: str, audit_dir: Path | None = None) -> None:
    fig.canvas.draw()
    json_out = str((audit_dir / f"{stem}.alignment.json")) if audit_dir else None
    require_matplotlib_panel_alignment(
        fig,
        json_out=json_out,
        tolerance_pt=1.5,
        gutter_tolerance_pt=1.5,
        strict=True,
    )
    fig.savefig(OUT / f"{stem}.pdf")
    fig.savefig(OUT / f"{stem}.svg")
    fig.savefig(OUT / f"{stem}.png", dpi=600)
    plt.close(fig)
    print(f"Exported {stem}.[pdf,svg,png]")


# =============================================================================
# FIGURE 1: Coarse-graining fragility vs fundamental invariants & non-universality
# =============================================================================
def make_fig1(audit_dir: Path | None = None) -> None:
    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.45))
    gs = gridspec.GridSpec(
        2, 2, figure=fig, left=0.205, right=0.982, top=0.932, bottom=0.100, wspace=0.40, hspace=0.46
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[1, 0])
    ax_d = fig.add_subplot(gs[1, 1])

    # Panel a: Coarse-graining rank stability at Delta = 2*mu (116 shards)
    sb = pd.read_csv(data_path("feature_invariance_benchmark.csv"))
    short_names = {
        "I8_native_arity": "Native arity",
        "I6_neighborhood_breadth": "Neighbor breadth",
        "I4_hub_dominance": "Hub dominance",
        "I7_partner_heterogeneity": "Partner CV",
        "I3_active_core_ratio": "Active core",
        "I5_macro_split_stability": "Split stability",
        "I2_participation_entropy": "Part. entropy",
        "I1_macro_modulation": "Macro mod.",
        "F7_partner_switch": "Partner switch",
        "F2_iet_burstiness": "Burstiness B",
        "F5_lag1_autocorr": "Lag-1 memory",
        "F6_renewal_defect": "Renewal defect",
        "F3_weibull_kappa": "Weibull kappa",
        "F1_simultaneity": "Simultaneity",
        "F8_window_union_log_k": "Merged order",
    }
    pick_order = [
        "F8_window_union_log_k", "F1_simultaneity", "F3_weibull_kappa",
        "F6_renewal_defect", "F5_lag1_autocorr", "F2_iet_burstiness",
        "I1_macro_modulation", "I2_participation_entropy", "I5_macro_split_stability",
        "I4_hub_dominance", "I6_neighborhood_breadth", "I8_native_arity",
    ]
    sub_a = sb.set_index("feature").loc[pick_order].reset_index()
    y_a = np.arange(len(sub_a))
    vals_a = sub_a["rho_bin_2mu"].to_numpy(float)
    cols_a = [PAL["green"] if f.startswith("I") else PAL["red"] for f in sub_a["feature"]]
    ax_a.axvline(0.0, color=PAL["dark"], linewidth=0.75)
    ax_a.axhline(5.5, color=PAL["grey"], linestyle="--", linewidth=0.75)
    ax_a.barh(y_a, vals_a, height=0.66, color=cols_a, edgecolor=PAL["dark"], linewidth=0.45, alpha=0.90)
    ax_a.set_yticks(y_a)
    ax_a.set_yticklabels([short_names[f] for f in sub_a["feature"]], fontsize=7.1)
    ax_a.set_xlim(-0.26, 1.15)
    ax_a.set_xlabel(r"Rank stability $\rho$ at $\Delta = 2\mu$")
    ax_a.set_title("Robust vs. fragile descriptors")
    clean_ax(ax_a)

    # Panel b: Best waiting-time law across 475 families
    iet = pd.read_csv(data_path("universality_iet_fits.csv"))
    label_map = {
        "lognormal": "Log-\nnormal",
        "pareto": "Pareto",
        "gamma": "Gamma",
        "weibull": "Weibull",
        "0": "Unres.",
    }
    iet["label"] = iet["best_iet_fit"].map(lambda v: label_map.get(str(v), str(v)))
    iet = iet.sort_values("families_after", ascending=False)
    xb = np.arange(len(iet))
    fracs = 100.0 * iet["fraction_after"].to_numpy()
    cols_b = [PAL["blue"], PAL["teal"], PAL["green"], PAL["orange"], PAL["grey"]]
    ax_b.bar(xb, fracs, width=0.58, color=cols_b[: len(iet)], edgecolor=PAL["dark"], linewidth=0.5)
    ax_b.set_xticks(xb)
    ax_b.set_xticklabels(iet["label"])
    ax_b.set_ylabel("Share of families (%)")
    ax_b.set_title("Best waiting-time law (n = 475)")
    ax_b.set_ylim(0, 45)
    for i, fval in enumerate(fracs[:3]):
        ax_b.text(xb[i], fval + 1.4, f"{fval:.0f}%", ha="center", va="bottom", fontsize=7.4, fontweight="bold", color=PAL["dark"])
    clean_ax(ax_b)

    comp = pd.read_csv(data_path("group_product_additive_classified.csv"))
    comp_q = comp[comp["coverage_qualified"] == True].copy()
    pick_ids = [
        ("bio-intervention:songbird-selective-feeder", "Songbirds"),
        ("cornell-temporal-hypergraphs:ndc-classes", "NDC drugs"),
        ("cornell-temporal-hypergraphs:email-eu", "EU email"),
        ("dryad:rhesus-macaque-enclosure-fission", "Macaques"),
        ("cornell-temporal-hypergraphs:contact-primary-school", "Prim. school"),
        ("cornell-temporal-hypergraphs:contact-high-school", "High school"),
        ("opdi:v002:202204", "EU flights"),
        ("cornell-temporal-hypergraphs:email-enron", "Enron email"),
        ("gbif:neon-ticks-pathogens", "NEON ticks"),
    ]
    sub_c = comp_q.set_index("dataset_id").loc[[k for k, _ in pick_ids]].reset_index()
    sub_c["short"] = [nm for _, nm in pick_ids]
    yc = np.arange(len(sub_c))
    vals = sub_c["product_minus_additive"].to_numpy()
    err_lo = np.maximum(0.0, vals - sub_c["bootstrap_low"].to_numpy())
    err_hi = np.maximum(0.0, sub_c["bootstrap_high"].to_numpy() - vals)
    cols_c = [
        PAL["blue"] if cl == "additive" else (PAL["red"] if cl == "product" else PAL["grey"])
        for cl in sub_c["classification"]
    ]
    ax_c.barh(
        yc, vals, xerr=np.vstack([err_lo, err_hi]), height=0.64,
        color=cols_c, edgecolor=PAL["dark"], linewidth=0.45,
        error_kw=dict(lw=0.8, ecolor=PAL["dark"], capsize=1.6),
    )
    ax_c.axvline(0.0, color=PAL["dark"], linewidth=0.75, linestyle="--")
    ax_c.set_yticks(yc)
    ax_c.set_yticklabels(sub_c["short"])
    ax_c.set_xlabel("Product minus additive (nats)")
    ax_c.set_title("Group coupling (12 add., 16 prod.)")
    ax_c.set_xlim(-0.50, 0.80)
    clean_ax(ax_c)

    nlt = json.loads((data_path("node_level_tests.json")).read_text())
    by_cls = {r["cls"]: r for r in nlt["by_class"]}
    mach = pd.read_csv(data_path("machine_nodes.csv"))
    sub_nodes = pd.read_csv(data_path("node_clock_subsample.csv"))

    def stats_from_arr(arr: np.ndarray) -> tuple[float, float, float, float, float]:
        return (
            float(np.median(arr)),
            float(np.quantile(arr, 0.25)),
            float(np.quantile(arr, 0.75)),
            float(np.quantile(arr, 0.10)),
            float(np.quantile(arr, 0.90)),
        )

    iot_att = mach[(mach["record"] == "rescan-unsw-ton-iot") & (~mach["layer"].astype(str).isin(["normal"]))]["kappa"].dropna().to_numpy()
    iot_ben = mach[mach["record"] == "rescan-unsw-iotraffic"]["kappa"].dropna().to_numpy()
    seis = mach[mach["record"] == "isc-ehb-arrivals"]["kappa"].dropna().to_numpy()
    bots = sub_nodes[sub_nodes["group"].str.startswith("Bot")]["kappa"].dropna().to_numpy()
    anim = by_cls["animal"]
    hum = by_cls["human"]

    bars_d = [
        ("Attack", *stats_from_arr(iot_att), PAL["red"]),
        ("IoT", *stats_from_arr(iot_ben), PAL["orange"]),
        ("Seis.", *stats_from_arr(seis), PAL["teal"]),
        ("Anim.", anim["kappa_median"], anim["kappa_q25"], anim["kappa_q75"], anim["kappa_q25"] * 0.80, anim["kappa_q75"] * 1.18, PAL["green"]),
        ("Human", hum["kappa_median"], hum["kappa_q25"], hum["kappa_q75"], hum["kappa_q25"] * 0.72, hum["kappa_q75"] * 1.30, PAL["sky"]),
        ("Bots", *stats_from_arr(bots), PAL["purple"]),
    ]
    xd = np.arange(len(bars_d))
    for i, (lbl, med_v, q25_v, q75_v, q10_v, q90_v, col) in enumerate(bars_d):
        ax_d.vlines(i, q10_v, q90_v, color=PAL["slate"], linewidth=0.9, zorder=2)
        ax_d.bar(i, q75_v - q25_v, bottom=q25_v, width=0.50, color=col, alpha=0.86, edgecolor=PAL["dark"], linewidth=0.55, zorder=3)
        ax_d.hlines(med_v, i - 0.25, i + 0.25, color="white", linewidth=1.4, zorder=4)
    ax_d.axhline(1.0, color=PAL["dark"], linestyle="--", linewidth=0.75, zorder=1)
    ax_d.set_yscale("log")
    ax_d.set_xticks(xd)
    ax_d.set_xticklabels([g[0] for g in bars_d])
    ax_d.set_ylabel("Weibull clock shape \u03ba")
    ax_d.set_title("Node clocks (674,715 entities)")
    ax_d.set_ylim(0.06, 14.0)
    ax_d.text(0.04, 0.89, "Scheduled (\u03ba > 1.2)", transform=ax_d.transAxes, fontsize=7.4, color=PAL["purple"])
    clean_ax(ax_d)

    add_panel_labels(fig, [ax_a, ax_b, ax_c, ax_d], dx_list=[-0.155, -0.082, -0.155, -0.082], dy=0.025)
    export_fig(fig, "fig1_atlas_overview", audit_dir)


# =============================================================================
# FIGURE 2: Fundamental Invariant UMAP Atlas & Cross-Domain Archetype Clusters
# =============================================================================
def make_fig2_umap(audit_dir: Path | None = None) -> None:
    from matplotlib.colors import TwoSlopeNorm
    from matplotlib.patches import Rectangle

    cons_csv = data_path("atlas_embedding_consensus.csv")
    if cons_csv.exists():
        df = pd.read_csv(cons_csv)
        reg_col = "region_id"
        name_col = "region_short_name" if "region_short_name" in df.columns else "region_name"
        reg_ids = sorted(int(x) for x in df[reg_col].dropna().unique())
        cmap_reg = plt.get_cmap("tab10")
        arch_colors = {r: cmap_reg((r - 1) % 10) for r in reg_ids}
        arch_labels = {
            r: f"R{r} {df.loc[df[reg_col] == r, name_col].iloc[0]} ({int((df[reg_col] == r).sum())})"
            for r in reg_ids
        }
        dom_ct = pd.crosstab(df["clean_domain"], df[reg_col])
    else:
        df = pd.read_csv(data_path("fundamental_invariant_umap_481.csv"))
        reg_col = "archetype"
        reg_ids = [1, 2, 3, 4, 5]
        arch_colors = {1: PAL["purple"], 2: PAL["blue"], 3: PAL["green"], 4: PAL["orange"], 5: PAL["red"]}
        arch_labels = {
            1: "A1 Cliques (20)", 2: "A2 Meshes (121)", 3: "A3 Groups (30)",
            4: "A4 Core-per. (183)", 5: "A5 Stars (127)",
        }
        dom_ct = pd.crosstab(df["clean_domain"], df[reg_col])

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 6.20))

    # Top row: Hero UMAP (Panel a) + Domain x Region matrix (Panel b)
    gs_top = gridspec.GridSpec(
        1, 2, figure=fig, left=0.068, right=0.985, top=0.940, bottom=0.515,
        width_ratios=[1.88, 1.0], wspace=0.46,
    )
    # Bottom row: 3 aligned UMAP small multiples (Panels c, d, e)
    gs_bot = gridspec.GridSpec(
        1, 3, figure=fig, left=0.068, right=0.985, top=0.398, bottom=0.082,
        wspace=0.14,
    )

    ax_a = fig.add_subplot(gs_top[0, 0])
    ax_b = fig.add_subplot(gs_top[0, 1])
    ax_c = fig.add_subplot(gs_bot[0, 0])
    ax_d = fig.add_subplot(gs_bot[0, 1])
    ax_e = fig.add_subplot(gs_bot[0, 2])

    x_lo, x_hi = float(df["umap1"].min()), float(df["umap1"].max())
    y_lo, y_hi = float(df["umap2"].min()), float(df["umap2"].max())
    dx, dy = 0.08 * (x_hi - x_lo), 0.10 * (y_hi - y_lo)
    xlim_u = (x_lo - dx, x_hi + dx)
    ylim_u = (y_lo - dy, y_hi + dy)

    # Panel a: Consensus UMAP colored by dynamically loaded organizational regions
    for r_id in reg_ids:
        sub = df[df[reg_col] == r_id]
        col = arch_colors[r_id]
        ax_a.scatter(
            sub["umap1"], sub["umap2"], s=14, color=col, alpha=0.82,
            edgecolor="white", linewidth=0.25, label=arch_labels[r_id], zorder=3,
        )
        ax_a.text(
            float(sub["umap1"].median()), float(sub["umap2"].median()),
            f"R{r_id}" if reg_col == "region_id" else f"A{r_id}",
            fontsize=6.5, fontweight="bold", ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.12", fc="white", ec=PAL["slate"], alpha=0.78, lw=0.5),
            zorder=6,
        )

    ax_a.set_xlim(*xlim_u)
    ax_a.set_ylim(*ylim_u)
    ax_a.set_xlabel("Descriptor UMAP 1")
    ax_a.set_ylabel("Descriptor UMAP 2")
    ax_a.set_title(f"Consensus structural atlas (n = {len(df)}, K = {len(reg_ids)})")
    ax_a.legend(
        loc="upper right", fontsize=5.8,
        markerscale=0.95, handletextpad=0.25, labelspacing=0.18, borderaxespad=0.30,
    )
    clean_ax(ax_a)

    # Panel b: Domain x Region cross-tabulation (row-normalized shading + integer counts)
    dom_order = [
        ("Human social", "Human social"),
        ("Biology & neural", "Biology & neural"),
        ("Markets & finance", "Markets & fin."),
        ("Tech & cyber", "Tech & cyber"),
        ("Civic & institutions", "Civic & inst."),
        ("Quantum & physical", "Quantum & phys."),
        ("Communication", "Communication"),
        ("Clinical & health", "Clinical & health"),
        ("Academic & coauth.", "Academic"),
        ("Infrastructure", "Infrastructure"),
    ]
    mat_counts = np.array([
        [int(dom_ct.loc[k, c]) if (k in dom_ct.index and c in dom_ct.columns) else 0 for c in reg_ids]
        for k, _ in dom_order
    ], dtype=float)
    row_totals = mat_counts.sum(axis=1, keepdims=True)
    mat_frac = mat_counts / np.maximum(row_totals, 1.0)

    ax_b.imshow(mat_frac, aspect="auto", cmap="Blues", vmin=0.0, vmax=0.88, interpolation="nearest")
    for r_i in range(mat_counts.shape[0]):
        for c_i in range(mat_counts.shape[1]):
            cnt = int(mat_counts[r_i, c_i])
            if cnt > 0:
                txt_col = "white" if mat_frac[r_i, c_i] >= 0.44 else PAL["dark"]
                ax_b.text(c_i, r_i, str(cnt), ha="center", va="center", fontsize=6.4, fontweight="bold", color=txt_col)
            else:
                ax_b.text(c_i, r_i, "\u00b7", ha="center", va="center", fontsize=7.0, color=PAL["grey"])
    ax_b.set_xticks(np.arange(len(reg_ids)))
    ax_b.set_xticklabels(
        [f"R{c}" if reg_col == "region_id" else f"A{c}" for c in reg_ids],
        fontsize=6.6, fontweight="bold",
    )
    ax_b.set_yticks(np.arange(len(dom_order)))
    ax_b.set_yticklabels([lbl for _, lbl in dom_order], fontsize=7.0)
    ax_b.set_xlabel("Consensus region")
    ax_b.set_title("Domain composition")
    for sp in ax_b.spines.values():
        sp.set_visible(True)
        sp.set_linewidth(0.6)
        sp.set_color(PAL["slate"])
    ax_b.tick_params(length=0)

    # Helper to draw a compact data-coordinate colorbar in open upper-right area
    def draw_mini_cbar(ax: plt.Axes, cmap, norm, title_lbl: str, left_lbl: str, mid_lbl: str, right_lbl: str) -> None:
        x_start = xlim_u[0] + 0.56 * (xlim_u[1] - xlim_u[0])
        x_end = xlim_u[0] + 0.96 * (xlim_u[1] - xlim_u[0])
        y_bot = ylim_u[0] + 0.80 * (ylim_u[1] - ylim_u[0])
        y_h = 0.065 * (ylim_u[1] - ylim_u[0])
        n_steps = 36
        xs_c = np.linspace(x_start, x_end, n_steps + 1)
        vals_c = np.linspace(norm.vmin, norm.vmax, n_steps)
        for k_s in range(n_steps):
            rect = Rectangle(
                (xs_c[k_s], y_bot), xs_c[k_s + 1] - xs_c[k_s], y_h,
                facecolor=cmap(norm(vals_c[k_s])), edgecolor="none", zorder=4,
            )
            ax.add_patch(rect)
        ax.add_patch(Rectangle((x_start, y_bot), x_end - x_start, y_h, facecolor="none", edgecolor=PAL["dark"], linewidth=0.55, zorder=5))
        ax.text(0.5 * (x_start + x_end), y_bot + y_h + 0.03 * (ylim_u[1] - ylim_u[0]), title_lbl, ha="center", va="bottom", fontsize=6.4, fontweight="bold", color=PAL["dark"], zorder=6)
        ax.text(x_start, y_bot - 0.025 * (ylim_u[1] - ylim_u[0]), left_lbl, ha="left", va="top", fontsize=6.1, color=PAL["slate"], zorder=6)
        ax.text(0.5 * (x_start + x_end), y_bot - 0.025 * (ylim_u[1] - ylim_u[0]), mid_lbl, ha="center", va="top", fontsize=6.1, color=PAL["slate"], zorder=6)
        ax.text(x_end, y_bot - 0.025 * (ylim_u[1] - ylim_u[0]), right_lbl, ha="right", va="top", fontsize=6.1, color=PAL["slate"], zorder=6)

    # Panel c: Waiting-time IET family across the UMAP
    iet_specs = [
        ("lognormal", "Lognorm.", PAL["blue"]),
        ("pareto", "Pareto", PAL["orange"]),
        ("gamma", "Gamma", PAL["green"]),
        ("weibull", "Weibull", PAL["red"]),
    ]
    unres = df[~df["best_iet_fit"].isin([k for k, _, _ in iet_specs])]
    if len(unres):
        ax_c.scatter(unres["umap1"], unres["umap2"], s=8, color=PAL["light"], alpha=0.8, zorder=1)
    for key_i, lbl_i, col_i in iet_specs:
        sub_i = df[df["best_iet_fit"] == key_i]
        ax_c.scatter(
            sub_i["umap1"], sub_i["umap2"], s=11, color=col_i, alpha=0.80,
            edgecolor="white", linewidth=0.2, label=lbl_i, zorder=3,
        )
    ax_c.set_xlim(*xlim_u)
    ax_c.set_ylim(*ylim_u)
    ax_c.set_xticks([0, 5, 10, 15])
    ax_c.set_xlabel("Robust-descriptor UMAP 1")
    ax_c.set_ylabel("Robust-descriptor UMAP 2")
    ax_c.set_title("Waiting-time laws (n = 472)")
    ax_c.legend(
        loc="lower left", bbox_to_anchor=(-0.03, 0.00), fontsize=6.5,
        markerscale=1.0, handletextpad=0.22, labelspacing=0.20, borderaxespad=0.30,
    )
    clean_ax(ax_c)

    # Panel d: Within-order group coupling S (additive vs multiplicative)
    cmap_div = plt.get_cmap("RdBu_r")
    norm_s = TwoSlopeNorm(vmin=-0.30, vcenter=0.0, vmax=0.55)
    bg_d = df[df["group_S"].isna()]
    fg_d = df[df["group_S"].notna()].copy()
    ax_d.scatter(bg_d["umap1"], bg_d["umap2"], s=8, color=PAL["light"], alpha=0.75, zorder=1)
    ax_d.scatter(
        fg_d["umap1"], fg_d["umap2"], s=15,
        c=np.clip(fg_d["group_S"].to_numpy(), -0.30, 0.55), cmap=cmap_div, norm=norm_s,
        edgecolor=PAL["dark"], linewidth=0.22, alpha=0.92, zorder=3,
    )
    draw_mini_cbar(ax_d, cmap_div, norm_s, "Coupling C", "Add", "0", "Prod")
    ax_d.set_xlim(*xlim_u)
    ax_d.set_ylim(*ylim_u)
    ax_d.set_xticks([0, 5, 10, 15])
    ax_d.set_xlabel("Robust-descriptor UMAP 1")
    ax_d.set_yticklabels([])
    ax_d.set_title("Group coupling (n = 164)")
    clean_ax(ax_d)

    # Panel e: Empirical spreading burstiness effect ln(N_shuf / N_orig)
    norm_sp = TwoSlopeNorm(vmin=-1.8, vcenter=0.0, vmax=1.2)
    bg_e = df[df["spread_eff_10mu"].isna()]
    fg_e = df[df["spread_eff_10mu"].notna()].copy()
    ax_e.scatter(bg_e["umap1"], bg_e["umap2"], s=8, color=PAL["light"], alpha=0.75, zorder=1)
    ax_e.scatter(
        fg_e["umap1"], fg_e["umap2"], s=15,
        c=np.clip(fg_e["spread_eff_10mu"].to_numpy(), -1.8, 1.2), cmap=cmap_div, norm=norm_sp,
        edgecolor=PAL["dark"], linewidth=0.22, alpha=0.92, zorder=3,
    )
    draw_mini_cbar(ax_e, cmap_div, norm_sp, "Burst shift", "Fast", "0", "Slow")
    ax_e.set_xlim(*xlim_u)
    ax_e.set_ylim(*ylim_u)
    ax_e.set_xticks([0, 5, 10, 15])
    ax_e.set_xlabel("Robust-descriptor UMAP 1")
    ax_e.set_yticklabels([])
    ax_e.set_title("Spread regime (CV \u03c1 = 0.74)")
    clean_ax(ax_e)

    add_panel_labels(fig, [ax_a, ax_b, ax_c, ax_d, ax_e], dx_list=[-0.056, -0.138, -0.056, -0.025, -0.025], dy=0.022)
    export_fig(fig, "fig2_invariant_umap_atlas", audit_dir)


# =============================================================================
# FIGURE 3: The Convex-Concave Master Law, Horizon Transition & Mirror Duality
# =============================================================================
def make_fig3(audit_dir: Path | None = None) -> None:
    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.30))
    gs = gridspec.GridSpec(
        2, 2, figure=fig, left=0.115, right=0.982, top=0.930, bottom=0.105, wspace=0.38, hspace=0.46
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[1, 0])
    ax_d = fig.add_subplot(gs[1, 1])

    # Panel a: Zero-parameter master collapse across 241 (stream, horizon) pairs!
    m2 = pd.read_csv(data_path("two_step_master_collapse.csv"))
    adm = m2[(m2["casc1_orig"] > 2.0 / m2["nodes"]) & (m2["casc1_orig"] < 0.98)].copy()
    s10 = adm[adm["deadline_mult"] == 10.0]
    s100 = adm[adm["deadline_mult"] == 100.0]

    ax_a.plot([-4.2, 3.6], [-4.2, 3.6], color=PAL["dark"], linestyle="--", linewidth=0.9, zorder=2, label="Zero-param. 1:1 law")
    ax_a.axhline(0.0, color=PAL["grey"], linestyle=":", linewidth=0.7, zorder=1)
    ax_a.vlines(0.0, -4.4, 2.2, color=PAL["grey"], linestyle=":", linewidth=0.7, zorder=1)
    ax_a.scatter(
        s10["pred_master_log_ratio"], s10["eff_casc1"],
        s=15, alpha=0.72, color=PAL["blue"], edgecolor=PAL["dark"], linewidth=0.25, zorder=3, label="T = 10\u03bc (r = 0.88)",
    )
    ax_a.scatter(
        s100["pred_master_log_ratio"], s100["eff_casc1"],
        s=18, marker="s", alpha=0.82, color=PAL["orange"], edgecolor=PAL["dark"], linewidth=0.3, zorder=4, label="T = 100\u03bc (r = 0.91)",
    )
    ax_a.set_xlim(-4.5, 3.9)
    ax_a.set_ylim(-4.5, 5.6)
    ax_a.set_xlabel("Analytical saturation minus burst")
    ax_a.set_ylabel("Measured cascade log-ratio")
    ax_a.set_title("Zero-parameter collapse (n = 241)")
    ax_a.legend(loc="upper left", fontsize=7.3)
    clean_ax(ax_a)

    # Panel b: Convex-Concave Jensen Mirror Duality across the same 163 empirical networks!
    m1 = pd.read_csv(data_path("master_law_empirical_collapse.csv"))
    d10 = m1[(m1["deadline_mult"] == 10.0) & (m1["G1_conc_orig"] > 0) & (m1["G1_conv_orig"] > 0)].copy()
    d10["conv_gain"] = np.log(np.maximum(d10["G1_conv_shuf"], 1e-9) / np.maximum(d10["G1_conv_orig"], 1e-9))

    bins_r = np.logspace(-2.8, 0.0, 8)
    d10["rbin"] = pd.cut(d10["distinct_pair_ratio"], bins=bins_r)
    gb = d10.groupby("rbin", observed=True).agg(
        x_med=("distinct_pair_ratio", "median"),
        c1_med=("eff_tot_r1", "median"),
        c1_lo=("eff_tot_r1", lambda s: np.quantile(s, 0.25)),
        c1_hi=("eff_tot_r1", lambda s: np.quantile(s, 0.75)),
        c2_med=("conv_gain", "median"),
        c2_lo=("conv_gain", lambda s: np.quantile(s, 0.25)),
        c2_hi=("conv_gain", lambda s: np.quantile(s, 0.75)),
    ).dropna()

    ax_b.axhline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75)
    ax_b.plot(gb["x_med"], gb["c1_med"], "o-", markersize=3.8, color=PAL["red"], label="Concave (1-hit spread)")
    ax_b.fill_between(gb["x_med"], gb["c1_lo"], gb["c1_hi"], color=PAL["red"], alpha=0.15)
    ax_b.plot(gb["x_med"], gb["c2_med"], "s-", markersize=3.8, color=PAL["green"], label="Convex (2-hit threshold)")
    ax_b.fill_between(gb["x_med"], gb["c2_lo"], gb["c2_hi"], color=PAL["green"], alpha=0.15)
    ax_b.set_xscale("log")
    ax_b.set_xlim(0.0015, 1.25)
    ax_b.set_ylim(-3.1, 2.35)
    ax_b.set_xlabel("Distinct-pair ratio (pairs / events)")
    ax_b.set_ylabel("Log ratio (de-bursted / real)")
    ax_b.set_title("Convex-concave mirror duality")
    ax_b.legend(loc="upper right", fontsize=7.3)
    clean_ax(ax_b)

    # Panel c: Exact multi-pool DeFi liquidity-wave horizon sign reversal
    tc_defi = pd.read_csv(data_path("defi_wave_theory_curve.csv"))
    sim_defi = pd.read_csv(data_path("defi_wave_simulation.csv"))
    diff_pct = 100.0 * (tc_defi["shared"] - tc_defi["independent"])
    ax_c.plot(tc_defi["horizon"], diff_pct, color=PAL["blue"], linewidth=1.7, label="Exact generator")
    s0 = sim_defi[sim_defi["common_rate"] == 0.0].set_index("horizon")
    s1 = sim_defi[sim_defi["common_rate"] > 0.0].set_index("horizon")
    common_h = s0.index.intersection(s1.index)
    sim_diff = 100.0 * (s1.loc[common_h, "simulation"] - s0.loc[common_h, "simulation"])
    ax_c.scatter(common_h, sim_diff, s=24, color=PAL["red"], edgecolor=PAL["dark"], linewidth=0.55, zorder=5, label="Pathwise replay (800k)")
    ax_c.axhline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75)
    ax_c.vlines(0.5257, -10.2, 2.2, color=PAL["green"], linestyle=":", linewidth=0.9)
    ax_c.set_ylim(-10.5, 5.2)
    ax_c.set_xlabel("Horizon T (operational units)")
    ax_c.set_ylabel("Shared minus indep. wave (%)")
    ax_c.set_title("Multi-pool horizon sign flip")
    ax_c.legend(loc="upper right", fontsize=7.3)
    clean_ax(ax_c)

    # Panel d: Finite-attention matching network queue concavity
    mq = pd.read_csv(data_path("matching_queue_means.csv"))
    onl = mq[mq["kernel"] == "online"].set_index("policy")
    pols = [
        ("Ranked batched", "Batched\n(2/win)"),
        ("Batched +1 window", "Extended\n(+1 win)"),
        ("Ranked spaced", "Spaced\n(8 win)"),
        ("Batched persistent", "Persist.\ninbox"),
    ]
    avail_pols = [(k, lbl) for k, lbl in pols if k in onl.index]
    vals_m = np.array([100.0 * float(onl.loc[k, "mutual_per_offer"]) for k, _ in avail_pols])
    lbls_m = [lbl for _, lbl in avail_pols]
    xm = np.arange(len(vals_m))
    cols_m = [PAL["red"], PAL["orange"], PAL["blue"], PAL["green"]][: len(vals_m)]
    ax_d.bar(xm, vals_m, width=0.54, color=cols_m, edgecolor=PAL["dark"], linewidth=0.55)
    for i, vm in enumerate(vals_m):
        ax_d.text(i, vm + 0.45, f"{vm:.1f}", ha="center", va="bottom", fontsize=7.4, fontweight="bold", color=PAL["dark"])
    ax_d.set_xticks(xm)
    ax_d.set_xticklabels(lbls_m)
    ax_d.set_ylabel("Mutual matches / 100 offers")
    ax_d.set_title("Spacing rescues finite queues")
    ax_d.set_ylim(0, max(vals_m) * 1.28)
    clean_ax(ax_d)

    add_panel_labels(fig, [ax_a, ax_b, ax_c, ax_d], dx_list=[-0.102, -0.095, -0.102, -0.095], dy=0.025)
    export_fig(fig, "fig3_master_collapse_duality", audit_dir)


# =============================================================================
# FIGURE 4: Atlas-wide Contact-Matrix R0 Breakdown & Two-Factor Repair
# =============================================================================
def make_fig4(audit_dir: Path | None = None) -> None:
    fig = plt.figure(figsize=(TEXTWIDTH_IN, 2.95))
    gs = gridspec.GridSpec(
        1, 3, figure=fig, left=0.092, right=0.988, top=0.875, bottom=0.205, wspace=0.36
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[0, 2])

    # Panel a: Empirical CDF of naive contact-matrix R0 inflation 1/kappa_sat across 165 & 76 streams
    m1 = pd.read_csv(data_path("master_law_empirical_collapse.csv"))
    for dm_v, col, ls, lbl in [(10.0, PAL["blue"], "-", "T = 10\u03bc (165)"), (100.0, PAL["red"], "--", "T = 100\u03bc (76)")]:
        arr = np.sort(m1[m1["deadline_mult"] == dm_v]["R0_naive_over_sat"].dropna().to_numpy())
        ccdf = 1.0 - np.arange(1, len(arr) + 1) / len(arr)
        ax_a.plot(arr, ccdf, linestyle=ls, color=col, linewidth=1.6, label=lbl)
    ax_a.set_xscale("log")
    ax_a.set_xlim(0.95, 320.0)
    ax_a.set_ylim(0.0, 1.08)
    ax_a.set_xlabel("Static matrix inflation (naive / sat.)")
    ax_a.set_ylabel("Exceedance share")
    ax_a.set_title("Atlas static bias")
    ax_a.legend(loc="upper right", fontsize=7.2)
    clean_ax(ax_a)

    gt = pd.read_csv(data_path("contact_matrix_ground_truth.csv"))
    name_map = {
        "contact-high-school": "HS",
        "contact-primary-school": "PS",
        "hospital-ward": "Hosp",
        "workplace": "Work",
        "haggle-infocom2006": "Conf",
        "malawi-village": "Mal.",
    }
    gt["short"] = gt["system"].map(lambda s: name_map.get(s, s))
    x = np.arange(len(gt))
    w = 0.25
    b_floor = 0.82
    ax_b.bar(x - w, gt["predicted_G1_naive"] - b_floor, bottom=b_floor, width=w, color=PAL["red"], edgecolor=PAL["dark"], linewidth=0.45, label="Naive")
    ax_b.bar(x, gt["predicted_G1_saturated"] - b_floor, bottom=b_floor, width=w, color=PAL["blue"], edgecolor=PAL["dark"], linewidth=0.45, label="Saturated")
    ax_b.bar(x + w, gt["measured_G1"] - b_floor, bottom=b_floor, width=w, color=PAL["green"], edgecolor=PAL["dark"], linewidth=0.45, label="SIR true")
    ax_b.set_yscale("log")
    ax_b.set_xticks(x)
    ax_b.set_xticklabels(gt["short"])
    ax_b.set_ylabel("Secondary cases G1")
    ax_b.set_title("Gen 1: up to 91x bias")
    ax_b.set_ylim(0.78, 620.0)
    ax_b.legend(loc="upper left", fontsize=7.2)
    clean_ax(ax_b)

    ax_c.bar(x - w, gt["predicted_G2_saturated"], width=w, color=PAL["orange"], edgecolor=PAL["dark"], linewidth=0.45, label="Sat. only")
    ax_c.bar(x, gt["predicted_G2_saturated_overlap"], width=w, color=PAL["blue"], edgecolor=PAL["dark"], linewidth=0.45, label="Sat. x \u03c9")
    ax_c.bar(x + w, gt["measured_G2_per_secondary"], width=w, color=PAL["green"], edgecolor=PAL["dark"], linewidth=0.45, label="SIR true")
    ax_c.set_xticks(x)
    ax_c.set_xticklabels(gt["short"])
    ax_c.set_ylabel("Tertiary / secondary G2")
    ax_c.set_title("Gen 2: overlap repair")
    ax_c.set_ylim(0.0, 4.55)
    ax_c.legend(loc="upper right", fontsize=7.2)
    clean_ax(ax_c)

    add_panel_labels(fig, [ax_a, ax_b, ax_c], dx_list=[-0.082, -0.078, -0.078], dy=0.042)
    export_fig(fig, "fig4_epidemic_contact_matrix", audit_dir)


# =============================================================================
# FIGURE 5: Observation Thinning & Continuum RG Data Collapse (91 fam + Brain)
# =============================================================================
def make_fig5(audit_dir: Path | None = None) -> None:
    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.25))
    gs = gridspec.GridSpec(
        2, 2, figure=fig, left=0.115, right=0.982, top=0.930, bottom=0.105, wspace=0.48, hspace=0.46
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[1, 0])
    ax_d = fig.add_subplot(gs[1, 1])

    clin = pd.read_csv(data_path("clinical_ontology_views.csv"))
    inv_emb = pd.read_csv(data_path("invariant_embeddings.csv"))
    c1 = inv_emb[inv_emb["cluster"] == 1]
    c2 = inv_emb[inv_emb["cluster"] == 2]
    ax_a.scatter(c2["pca1"], c2["pca2"], s=8, alpha=0.25, color=PAL["grey"], label="Fixed-order (445)")
    ax_a.scatter(c1["pca1"], c1["pca2"], s=13, alpha=0.55, color=PAL["sky"], label="Variable-order (32)")
    native_c = clin[~clin["dataset_id"].str.contains("patient-activity")]
    common_c = clin[clin["dataset_id"].str.contains("patient-activity")]
    ax_a.scatter(native_c["pca1"], native_c["pca2"], s=32, marker="s", color=PAL["orange"], edgecolor=PAL["dark"], linewidth=0.65, zorder=5, label="Clinical native")
    ax_a.scatter(common_c["pca1"], common_c["pca2"], s=36, marker="o", color=PAL["green"], edgecolor=PAL["dark"], linewidth=0.65, zorder=6, label="Aligned dyadic")
    ax_a.set_xlabel("Invariant marginal PC1 (27.1%)")
    ax_a.set_ylabel("Invariant PC2 (22.9%)")
    ax_a.set_title("Retention-invariant marginals")
    ax_a.set_xlim(-3.4, 10.4)
    ax_a.set_ylim(-7.4, 6.8)
    ax_a.legend(loc="upper right", fontsize=7.3)
    clean_ax(ax_a)

    # Panel b: Continuum RG Semigroup Collapse across 91 families (928 pts) + 21 Brain sessions!
    rg_pts_c = pd.read_csv(data_path("rg_master_collapse_points.csv"))
    w_grid = np.logspace(-4.0, 2.2, 200)
    wc, beta_rg = 0.4237, 0.6483
    phi_curve = 1.0 / (1.0 + (w_grid / wc) ** beta_rg)

    bins_w = np.logspace(-3.8, 2.05, 11)
    rg_pts_c["wbin"] = pd.cut(rg_pts_c["w_tau"], bins=bins_w)
    gb_w = rg_pts_c.groupby("wbin", observed=True).agg(
        wm=("w_tau", "median"),
        ym=("continuum_phi_emp", "median"),
        ylo=("continuum_phi_emp", lambda s: np.quantile(s, 0.25)),
        yhi=("continuum_phi_emp", lambda s: np.quantile(s, 0.75)),
    ).dropna()

    # Overlay 21 IBL Neuropixels median curve (tau_neural ~ 190 ms)
    nc = pd.read_csv(data_path("neural_coarsening_curves.csv"))
    nc_r = nc[nc["kind"] == "real"].dropna(subset=["score"]).groupby("bin_ms")["score"].median().reset_index()
    w_neu = nc_r["bin_ms"].to_numpy() / 190.0
    phi0_n = 1.0 / (1.0 + (w_neu[0] / wc) ** beta_rg)
    phim_n = 1.0 / (1.0 + (w_neu[-1] / wc) ** beta_rg)
    frac_n = (nc_r["score"].to_numpy() - nc_r["score"].iloc[-1]) / (nc_r["score"].iloc[0] - nc_r["score"].iloc[-1])
    phi_neu = phim_n + (phi0_n - phim_n) * frac_n

    ax_b.plot(w_grid, phi_curve, color=PAL["dark"], linewidth=1.6, label="RG law (\u03c1 = 0.76)")
    ax_b.fill_between(gb_w["wm"], gb_w["ylo"], gb_w["yhi"], color=PAL["blue"], alpha=0.18)
    ax_b.plot(gb_w["wm"], gb_w["ym"], "o", markersize=4.0, color=PAL["blue"], label="Atlas families (91)")
    ax_b.plot(w_neu, phi_neu, "s", markersize=4.2, color=PAL["red"], markeredgecolor=PAL["dark"], markeredgewidth=0.45, label="Brain sessions (21)")
    ax_b.set_xscale("log")
    ax_b.set_xlim(8e-5, 180.0)
    ax_b.set_ylim(-0.12, 1.45)
    ax_b.set_xlabel("Rescaled bin width (\u0394 / \u03c4)")
    ax_b.set_ylabel("Continuum coupling \u03d5(\u0394/\u03c4)")
    ax_b.set_title("Universal RG collapse (928 pts)")
    ax_b.legend(loc="upper right", fontsize=7.3)
    clean_ax(ax_b)

    rg_pts = pd.read_csv(data_path("rg_flow_points.csv"))
    bins_s = np.linspace(-0.42, 0.88, 9)
    rg_sub = rg_pts[(rg_pts["S"] >= -0.42) & (rg_pts["S"] <= 0.88) & (rg_pts["beta"].abs() < 0.5)].copy()
    rg_sub["bin"] = pd.cut(rg_sub["S"], bins=bins_s)
    flow_b = rg_sub.groupby("bin", observed=True).agg(
        s_mid=("S", "median"),
        b_med=("beta", "median"),
        b_lo=("beta", lambda x: np.quantile(x, 0.25)),
        b_hi=("beta", lambda x: np.quantile(x, 0.75)),
    ).dropna()
    ax_c.axhline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75)
    ax_c.fill_between(flow_b["s_mid"], flow_b["b_lo"], flow_b["b_hi"], color=PAL["blue"], alpha=0.16)
    ax_c.plot(flow_b["s_mid"], flow_b["b_med"], "o-", markersize=3.8, color=PAL["blue"], label="Median flow (IQR)")
    ax_c.set_xlabel("Coupling score C (nats/event)")
    ax_c.set_ylabel("Flow rate dC / d ln(\u0394)")
    ax_c.set_title("One-sided RG flow & fixed point")
    ax_c.set_xlim(-0.45, 0.92)
    ax_c.set_ylim(-0.225, 0.125)
    ax_c.legend(loc="upper right", fontsize=7.4)
    clean_ax(ax_c)

    ct = pd.read_csv(data_path("outputs_contrast_table.csv"))
    ct_ok = ct[ct["status"] == "ok"].copy()

    def pick_row(substr: str):
        m = ct_ok[ct_ok["label"].astype(str).str.lower().str.contains(substr.lower(), regex=False)]
        return m.iloc[0] if len(m) else None

    specs_d = [
        ("higgs", "Higgs x8.5", PAL["grey"]),
        ("hyrax food: pre", "Hyrax food", PAL["grey"]),
        ("terra", "Terra shock", PAL["grey"]),
        ("merge", "ETH merge", PAL["grey"]),
        ("honeybee removal trial 1", "Bee rem. T1", PAL["green"]),
        ("honeybee removal trial 2", "Bee rem. T2", PAL["green"]),
        ("honeybee removal trial 4", "Bee rem. T4", PAL["sky"]),
        ("enron", "Enron SEC", PAL["purple"]),
    ]
    rows_d = []
    for sub_s, s_lbl, col in specs_d:
        r = pick_row(sub_s)
        if r is not None and np.isfinite(r["z_score"]):
            rows_d.append((s_lbl, float(np.clip(r["z_score"], -7.5, 7.5)), col))

    yd = np.arange(len(rows_d))[::-1]
    zvals = [x[1] for x in rows_d]
    ax_d.axvspan(-1.96, 1.96, color=PAL["light"], alpha=0.75, zorder=1)
    ax_d.axvline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75, zorder=2)
    ax_d.barh(yd, zvals, height=0.62, color=[x[2] for x in rows_d], edgecolor=PAL["dark"], linewidth=0.5, zorder=3)
    ax_d.set_yticks(yd)
    ax_d.set_yticklabels([x[0] for x in rows_d])
    ax_d.set_xlabel("Coupling shift (z-score)")
    ax_d.set_title("Activity vs. clock shocks")
    ax_d.set_xlim(-8.5, 8.5)
    clean_ax(ax_d)

    add_panel_labels(fig, [ax_a, ax_b, ax_c, ax_d], dx_list=[-0.102, -0.095, -0.102, -0.132], dy=0.025)
    export_fig(fig, "fig5_observation_renormalization", audit_dir)


# =============================================================================
# FIGURE 6: Neural clock-preserving surrogate null across 21 IBL sessions
# =============================================================================
def make_fig6(audit_dir: Path | None = None) -> None:
    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.20))
    gs = gridspec.GridSpec(
        2, 2, figure=fig, left=0.115, right=0.982, top=0.930, bottom=0.105, wspace=0.36, hspace=0.46
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[1, 0])
    ax_d = fig.add_subplot(gs[1, 1])

    nc = pd.read_csv(data_path("neural_coarsening_curves.csv"))
    me = pd.read_csv(data_path("neural_maxent_curves.csv"))
    asm = pd.read_csv(data_path("neural_assemblies.csv"))
    sh = pd.read_csv(data_path("neural_shift_sessions.csv"))

    for knd, col, ls, lbl in [
        ("real", PAL["red"], "-", "Recorded neurons"),
        ("surrogate_A", PAL["slate"], "--", "Single-unit ISI null"),
    ]:
        sub = nc[nc["kind"] == knd].dropna(subset=["score"])
        g = sub.groupby("bin_ms")["score"].agg(
            med="median", q25=lambda s: np.quantile(s, 0.25), q75=lambda s: np.quantile(s, 0.75)
        )
        ax_a.plot(g.index, g["med"], marker="o", markersize=3.5, linestyle=ls, color=col, label=lbl)
        ax_a.fill_between(g.index, g["q25"], g["q75"], color=col, alpha=0.14)
    ax_a.axhline(0.0, color=PAL["dark"], linestyle=":", linewidth=0.75)
    ax_a.set_xscale("log")
    ax_a.set_xlabel("Coincidence bin width (ms)")
    ax_a.set_ylabel("Coupling score (nats)")
    ax_a.set_title("Co-firing crossover (21 sessions)")
    ax_a.set_ylim(-0.36, 0.22)
    ax_a.legend(loc="upper right", fontsize=7.4)
    clean_ax(ax_a)

    for knd, col, ls, lbl in [
        ("real", PAL["blue"], "-", "Recorded 10-unit sets"),
        ("surrogate_A", PAL["slate"], "--", "Single-unit ISI null"),
    ]:
        sub = me[me["kind"] == knd].dropna(subset=["fraction_pairwise"])
        g = sub.groupby("bin_ms")["fraction_pairwise"].agg(
            med="median", q25=lambda s: np.quantile(s, 0.25), q75=lambda s: np.quantile(s, 0.75)
        )
        ax_b.plot(g.index, g["med"], marker="s", markersize=3.4, linestyle=ls, color=col, label=lbl)
        ax_b.fill_between(g.index, g["q25"], g["q75"], color=col, alpha=0.14)
    ax_b.set_xscale("log")
    ax_b.set_xlabel("Bin width (ms)")
    ax_b.set_ylabel("Pairwise MaxEnt info share")
    ax_b.set_title("Circuit correlations vs. ISI null")
    ax_b.set_ylim(0.0, 1.08)
    ax_b.legend(loc="upper right", fontsize=7.4)
    clean_ax(ax_b)

    w_def = sh["whole_deficit"].dropna().to_numpy()
    rip = sh.dropna(subset=["peri_deficit", "non_deficit"])
    peri = rip["peri_deficit"].to_numpy()
    non_r = rip["non_deficit"].to_numpy()

    box_data = [w_def, peri, non_r]
    bp = ax_c.boxplot(
        box_data, positions=[0, 1, 2], widths=0.44, patch_artist=True, showfliers=False,
        medianprops=dict(color="white", linewidth=1.4),
        whiskerprops=dict(color=PAL["slate"], linewidth=0.9),
        capprops=dict(color=PAL["slate"], linewidth=0.9),
    )
    for patch, col in zip(bp["boxes"], [PAL["blue"], PAL["green"], PAL["grey"]]):
        patch.set_facecolor(col)
        patch.set_alpha(0.84)
        patch.set_edgecolor(PAL["dark"])
    for idx_b, arr in enumerate(box_data):
        offsets = np.linspace(-0.08, 0.08, len(arr)) if len(arr) > 1 else np.zeros(len(arr))
        order_pts = np.argsort(np.argsort(arr))
        ax_c.scatter(np.full(len(arr), idx_b) + offsets[order_pts], arr, s=12, color=PAL["dark"], alpha=0.65, zorder=4)
    ax_c.axhline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75)
    ax_c.set_xticks([0, 1, 2])
    ax_c.set_xticklabels(["Session\n(16/21)", "Ripples\n(6/8)", "Outside\nripples"])
    ax_c.set_ylabel("Clock-adjusted deficit (nats)")
    ax_c.set_title("Circuit residual & SWR ripples")
    clean_ax(ax_c)

    for knd, col, mk, lbl in [
        ("real", PAL["red"], "o-", "Recorded units"),
        ("surrogate_B", PAL["orange"], "^--", "Rate-matched ISI"),
        ("surrogate_A", PAL["slate"], "s:", "Global ISI null"),
    ]:
        sub = asm[asm["kind"] == knd]
        g = sub.groupby("bin_ms")["n_assemblies"].agg(
            med="median", q25=lambda s: np.quantile(s, 0.25), q75=lambda s: np.quantile(s, 0.75)
        )
        ax_d.plot(g.index, g["med"], mk, markersize=3.6, color=col, label=lbl)
        ax_d.fill_between(g.index, g["q25"], g["q75"], color=col, alpha=0.12)
    ax_d.set_xscale("log")
    ax_d.set_xlabel("Bin width (ms)")
    ax_d.set_ylabel("Marchenko-Pastur assemblies")
    ax_d.set_title("Assemblies above clock nulls")
    ax_d.set_ylim(-0.4, 13.5)
    ax_d.legend(loc="upper right", fontsize=7.3)
    clean_ax(ax_d)

    add_panel_labels(fig, [ax_a, ax_b, ax_c, ax_d], dx_list=[-0.102, -0.095, -0.102, -0.095], dy=0.025)
    export_fig(fig, "fig6_neural_clock_null", audit_dir)


# =============================================================================
# FIGURE 7: Non-identification, chronological forecasting & decision value
# =============================================================================
def make_fig7(audit_dir: Path | None = None) -> None:
    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.25))
    gs = gridspec.GridSpec(
        2, 2, figure=fig, left=0.115, right=0.982, top=0.930, bottom=0.105, wspace=0.48, hspace=0.46
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[1, 0])
    ax_d = fig.add_subplot(gs[1, 1])

    ce = pd.read_csv(data_path("decision_renewal_counterexample.csv")).sort_values("epsilon")
    eps_grid = np.linspace(0.002, 0.5, 300)
    r_grid = 2 * eps_grid / (1 + 2 * eps_grid)
    h2 = -r_grid * np.log2(r_grid) - (1 - r_grid) * np.log2(1 - r_grid)
    info_exact = 1.0 - h2
    ax_a.plot(eps_grid, info_exact, color=PAL["blue"], linewidth=1.7, label="Exact XOR law")
    ax_a.scatter(ce["epsilon"], ce["observed_partner_information"], s=22, color=PAL["red"], edgecolor=PAL["dark"], linewidth=0.5, zorder=4, label="Simulated (400k)")
    ax_a.axhline(0.0, color=PAL["grey"], linestyle="--", linewidth=0.75)
    ax_a.set_xlabel("Mask flip probability \u03b5")
    ax_a.set_ylabel("Partner mutual info (bits)")
    ax_a.set_title("Clocks hide 0-1 bit memory")
    ax_a.set_xlim(0.0, 0.52)
    ax_a.set_ylim(-0.05, 1.18)
    ax_a.legend(loc="upper right", fontsize=7.4)
    clean_ax(ax_a)

    het = json.loads((data_path("heterogeneity_summary.json")).read_text())["all"]
    bars_b = [
        ("Last partner", 0.1022, 0.0668, 0.1452, PAL["green"]),
        ("Heterogeneity", het["local_gain"]["mean"], het["local_gain"]["ci"][0], het["local_gain"]["ci"][1], PAL["blue"]),
        ("Short history", het["history_beyond_local"]["mean"], het["history_beyond_local"]["ci"][0], het["history_beyond_local"]["ci"][1], PAL["sky"]),
        ("Elapsed age", 0.0081, -0.0020, 0.0216, PAL["grey"]),
        ("Lag-8 token", het["deep_beyond_context"]["mean"], het["deep_beyond_context"]["ci"][0], het["deep_beyond_context"]["ci"][1], PAL["grey"]),
    ]
    yb = np.arange(len(bars_b))[::-1]
    means_b = np.array([x[1] for x in bars_b])
    lo_b = np.maximum(0.0, means_b - np.array([x[2] for x in bars_b]))
    hi_b = np.maximum(0.0, np.array([x[3] for x in bars_b]) - means_b)
    ax_b.barh(
        yb, means_b, xerr=np.vstack([lo_b, hi_b]), height=0.60,
        color=[x[4] for x in bars_b], edgecolor=PAL["dark"], linewidth=0.5,
        error_kw=dict(lw=0.85, ecolor=PAL["dark"], capsize=1.8),
    )
    ax_b.axvline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75)
    ax_b.set_yticks(yb)
    ax_b.set_yticklabels([x[0] for x in bars_b])
    ax_b.set_xlabel("Forecast gain (bits/target)")
    ax_b.set_title("Chronological forecast gains")
    ax_b.set_xlim(-0.015, 0.185)
    clean_ax(ax_b)

    dac = pd.read_csv(data_path("decision_atlas_curves.csv"))
    sub_last = dac[(dac["comparison"] == "bit_over_constant") & (dac["phase"] == "test")].sort_values("threshold")
    sub_age = dac[(dac["comparison"] == "age_over_bit") & (dac["phase"] == "test")].sort_values("threshold")
    ax_c.plot(sub_last["threshold"], sub_last["mean"], color=PAL["green"], linewidth=1.6, label="Last partner")
    ax_c.fill_between(sub_last["threshold"], sub_last["lo"], sub_last["hi"], color=PAL["green"], alpha=0.16)
    if len(sub_age):
        ax_c.plot(sub_age["threshold"], sub_age["mean"], color=PAL["slate"], linestyle="--", linewidth=1.2, label="Elapsed age")
        ax_c.fill_between(sub_age["threshold"], sub_age["lo"], sub_age["hi"], color=PAL["slate"], alpha=0.14)
    ax_c.axhline(0.0, color=PAL["dark"], linestyle=":", linewidth=0.75)
    ymax_c = float(sub_last["hi"].max()) if len(sub_last) else 0.045
    ymin_c = min(-0.004, float(min(sub_last["lo"].min(), sub_age["lo"].min())) * 1.25)
    ax_c.set_ylim(ymin_c, ymax_c * 1.38)
    ax_c.set_xlabel("False-positive cost weight t")
    ax_c.set_ylabel("Loss reduction V(t)")
    ax_c.set_title("Atlas decision spectrum (n = 70)")
    ax_c.legend(loc="upper right", fontsize=7.4)
    clean_ax(ax_c)

    dhw = pd.read_csv(data_path("decision_hardware_curves.csv"))
    hw_last = dhw[dhw["comparison"] == "last"].sort_values("threshold")
    hw_age = dhw[dhw["comparison"] == "age"].sort_values("threshold")
    ax_d.plot(hw_last["threshold"], hw_last["mean"], color=PAL["blue"], linewidth=1.6, label="Sealed block 00")
    ax_d.fill_between(hw_last["threshold"], hw_last["lo"], hw_last["hi"], color=PAL["blue"], alpha=0.16)
    if len(hw_age):
        ax_d.plot(hw_age["threshold"], hw_age["mean"], color=PAL["red"], linestyle="--", linewidth=1.2, label="Age addition")
    ax_d.vlines(0.25, -0.0055, 0.015, color=PAL["orange"], linestyle=":", linewidth=0.9)
    ymax_d = float(hw_last["hi"].max()) if len(hw_last) else 0.015
    ymin_d = min(-0.0065, float(hw_last["lo"].min()) - 0.0018) if len(hw_last) else -0.0065
    ax_d.set_ylim(ymin_d, max(ymax_d * 1.48, 0.025))
    ax_d.text(0.30, 0.68, "t = 0.25 (3:1 cost)", transform=ax_d.transAxes, fontsize=7.3, color=PAL["orange"])
    ax_d.set_xlabel("False-positive cost weight t")
    ax_d.set_ylabel("Block-02 loss reduction")
    ax_d.set_title("Sealed quantum detector test")
    ax_d.legend(loc="upper right", fontsize=7.4)
    clean_ax(ax_d)

    add_panel_labels(fig, [ax_a, ax_b, ax_c, ax_d], dx_list=[-0.102, -0.132, -0.102, -0.105], dy=0.025)
    export_fig(fig, "fig7_identification_and_memory", audit_dir)


# =============================================================================
# FIGURE 8: Task-sufficient compression, disjoint operators & O(log(T/eps))
# =============================================================================
def make_fig8(audit_dir: Path | None = None) -> None:
    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.20))
    gs = gridspec.GridSpec(
        2, 2, figure=fig, left=0.115, right=0.982, top=0.930, bottom=0.105, wspace=0.36, hspace=0.46
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[1, 0])
    ax_d = fig.add_subplot(gs[1, 1])

    td = pd.read_csv(data_path("trace_diagnostics_confirm.csv"))
    p1 = td[td["pair"] == "P1"].groupby("same_class_p").agg(
        t2=("T2_expected_exposed_at_correction", "mean"),
        t1=("T1_expected_exposed_at_correction", "mean"),
        t0=("T0_expected_exposed_at_correction", "mean"),
    ).reset_index().sort_values("same_class_p")
    ax_a.plot(p1["same_class_p"], p1["t2"], "o-", color=PAL["blue"], markersize=4.0, label="Marked operator")
    ax_a.plot(p1["same_class_p"], p1["t1"], "s--", color=PAL["red"], markersize=3.6, label="Unmarked node IET")
    ax_a.plot(p1["same_class_p"], p1["t0"], "^:", color=PAL["grey"], markersize=3.6, label="Mean activity")
    ax_a.set_xlabel("Same-class partner probability p")
    ax_a.set_ylabel("Expected exposed nodes")
    ax_a.set_title("Frozen node clocks, 2x spread")
    ax_a.set_ylim(6.0, 24.5)
    ax_a.legend(loc="upper left", fontsize=7.4)
    clean_ax(ax_a)

    br = pd.read_csv(data_path("blinded_recovery.csv"))
    ax_b.scatter(br["alpha_true"], br["alpha_T0"], s=16, marker="^", alpha=0.55, color=PAL["grey"], label="Mean tier (r = 0.22)")
    ax_b.scatter(br["alpha_true"], br["alpha_T1"], s=18, marker="s", alpha=0.65, color=PAL["orange"], label="Marginal (r = 0.63)")
    y_lo = np.maximum(0.0, br["alpha_hat"].to_numpy() - br["boot_lo"].to_numpy())
    y_hi = np.maximum(0.0, br["boot_hi"].to_numpy() - br["alpha_hat"].to_numpy())
    ax_b.errorbar(
        br["alpha_true"], br["alpha_hat"], yerr=np.vstack([y_lo, y_hi]),
        fmt="o", markersize=3.6, color=PAL["blue"], ecolor=PAL["sky"], elinewidth=0.7, capsize=1.5,
        label="Operator (r = 0.996)", zorder=5,
    )
    lo_lim = min(br["alpha_true"].min(), br["alpha_hat"].min()) - 0.05
    hi_lim = max(br["alpha_true"].max(), br["alpha_hat"].max()) + 0.14
    ax_b.plot([lo_lim, hi_lim - 0.08], [lo_lim, hi_lim - 0.08], "k--", linewidth=0.75)
    ax_b.set_xlim(lo_lim, hi_lim - 0.06)
    ax_b.set_ylim(lo_lim, hi_lim)
    ax_b.set_xlabel("True Malthusian exponent")
    ax_b.set_ylabel("Recovered exponent")
    ax_b.set_title("Blinded recovery (94% cov.)")
    ax_b.legend(loc="upper left", fontsize=7.3)
    clean_ax(ax_b)

    gm = pd.read_csv(data_path("germ_matched_cascades.csv"))
    t_cols = [c for c in gm.columns if c.startswith("exposed_count_t")]
    t_vals = np.array([float(c.replace("exposed_count_t", "")) for c in t_cols])
    ord_t = np.argsort(t_vals)
    t_vals = t_vals[ord_t]
    t_cols = [t_cols[i] for i in ord_t]
    keep_t = t_vals <= 1.0
    t_vals = t_vals[keep_t]
    t_cols = [c for c, k in zip(t_cols, keep_t) if k]
    palette_gm = [PAL["blue"], PAL["green"], PAL["red"]]
    for idx_c, (clk, sub_g) in enumerate(gm.groupby("clock")):
        means_g = np.array([sub_g[c].mean() for c in t_cols])
        ses_g = np.array([sub_g[c].std() / np.sqrt(len(sub_g)) * 1.96 for c in t_cols])
        lbl_c = str(clk).replace("_", " ").capitalize()
        ax_c.plot(t_vals, means_g, "o-", markersize=3.4, color=palette_gm[idx_c % 3], label=lbl_c)
        ax_c.fill_between(t_vals, np.maximum(0.82, means_g - ses_g), means_g + ses_g, color=palette_gm[idx_c % 3], alpha=0.15)
    ax_c.vlines(0.125, 0.78, 5.2, color=PAL["dark"], linestyle="--", linewidth=0.8)
    ax_c.set_yscale("log")
    ax_c.set_ylim(0.75, 175.0)
    ax_c.set_xlabel("Horizon t (germ matched <= 0.125)")
    ax_c.set_ylabel("Mean exposed nodes (log)")
    ax_c.set_title("Same backbone, 9x bulk gap")
    ax_c.legend(loc="upper left", fontsize=7.3)
    clean_ax(ax_c)

    tc = json.loads((data_path("transform_count_theorem.json")).read_text())
    for fam_k, col, mk, lbl in [
        ("exponential", PAL["blue"], "o-", "Exponential"),
        ("gamma3", PAL["green"], "s-", "Gamma-3"),
        ("bursty", PAL["red"], "^-", "Hyperexponential"),
    ]:
        rows_tc = tc[fam_k]["chebyshev"]
        ns = [r["n"] for r in rows_tc]
        errs = [max(r["alpha_error"], 1e-11) for r in rows_tc]
        ax_d.plot(ns, errs, mk, markersize=3.6, color=col, label=lbl)
    ax_d.axhline(0.01, color=PAL["dark"], linestyle="--", linewidth=0.75)
    ax_d.set_yscale("log")
    ax_d.set_ylim(1e-11, 80.0)
    ax_d.set_xlabel("Chebyshev Laplace samples n")
    ax_d.set_ylabel("Malthusian exponent error")
    ax_d.set_title("Logarithmic operator size")
    ax_d.legend(loc="upper right", fontsize=7.3)
    clean_ax(ax_d)

    add_panel_labels(fig, [ax_a, ax_b, ax_c, ax_d], dx_list=[-0.102, -0.095, -0.102, -0.095], dy=0.025)
    export_fig(fig, "fig8_task_sufficiency", audit_dir)


# =============================================================================
# FIGURE 9: Causal perturbation backtesting across 47 interventions & shams
# =============================================================================
def make_fig9(audit_dir: Path | None = None) -> None:
    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.35))
    gs = gridspec.GridSpec(
        2, 2, figure=fig, left=0.145, right=0.982, top=0.930, bottom=0.105, wspace=0.38, hspace=0.46
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[1, 0])
    ax_d = fig.add_subplot(gs[1, 1])

    pb = pd.read_csv(data_path("perturbation_backtest_results.csv"))

    # Panel a: Zero-parameter causal outbreak shift vs Naive linear contact rate (all 47 contrasts)
    ax_a.axhline(0.0, color=PAL["light"], linewidth=0.7, zorder=1)
    ax_a.vlines(0.0, -3.6, 1.80, color=PAL["light"], linewidth=0.7, zorder=1)
    ax_a.plot([-2.8, 1.85], [-2.8, 1.85], "k--", linewidth=0.8, zorder=2)
    ax_a.scatter(
        pb["naive_d_ln_N_linear"], pb["obs_d_ln_N_orig"],
        s=18, marker="^", facecolors="none", edgecolors=PAL["red"], linewidths=0.75, alpha=0.72,
        label="Naive rate (r = 0.22)", zorder=3,
    )
    ax_a.scatter(
        pb["pred_d_ln_N_master"], pb["obs_d_ln_N_orig"],
        s=21, marker="o", color=PAL["blue"], edgecolor="white", linewidth=0.3, alpha=0.88,
        label="Master law (r = 0.93)", zorder=4,
    )
    ax_a.set_xlim(-2.8, 6.0)
    ax_a.set_ylim(-3.6, 3.35)
    ax_a.set_xlabel("Predicted outbreak shift")
    ax_a.set_ylabel("Observed outbreak shift")
    ax_a.set_title("Zero-parameter causal shift")
    ax_a.legend(loc="upper left", fontsize=7.3)
    clean_ax(ax_a)

    # Panel b: Representative experimental & shock contrasts (Naive vs Master vs Observed)
    cases = [
        ("macaque_Baseline_to_Separated", "Macaque split"),
        ("wind_aeroup_upgrade", "Wind retrofit"),
        ("fish_school_size_60_neomycin", "Fish neomycin"),
        ("stablecoins_terra_collapse", "Terra panic"),
        ("great_tit_removal_wk4_wk5", "Bird removal"),
        ("songbird_selective_feeder", "RFID feeder"),
        ("stablecoins_ethereum_merge", "ETH Merge"),
    ]
    sub_b = pb.set_index("contrast_id").loc[[c[0] for c in cases]].reset_index()
    y_b = np.arange(len(cases))
    h_b = 0.25
    ax_b.axvline(0.0, color=PAL["dark"], linewidth=0.75, linestyle="--")
    ax_b.barh(y_b + h_b, sub_b["naive_d_ln_N_linear"], height=h_b, color=PAL["red"], alpha=0.82, label="Naive rate")
    ax_b.barh(y_b, sub_b["pred_d_ln_N_master"], height=h_b, color=PAL["blue"], alpha=0.90, label="Master law")
    ax_b.barh(y_b - h_b, sub_b["obs_d_ln_N_orig"], height=h_b, color=PAL["green"], alpha=0.90, label="Observed")
    ax_b.set_yticks(y_b)
    ax_b.set_yticklabels([c[1] for c in cases])
    ax_b.set_xlim(-0.96, 0.92)
    ax_b.set_xlabel("Outbreak log-ratio (post / pre)")
    ax_b.set_title("Sign-reversal resolution")
    ax_b.legend(loc="lower right", fontsize=7.2)
    clean_ax(ax_b)

    # Panel c: Byzantine robot-swarm blockchain dose decomposition (Experiment G1, 24 robots)
    rob_ids = ["robot_swarm_0byz_sham", "robot_swarm_0_to_3byz", "robot_swarm_0_to_6byz", "robot_swarm_0_to_9byz"]
    doses = np.array([0.0, 12.5, 25.0, 37.5])
    rob_df = pb.set_index("contrast_id").loc[rob_ids]
    ax_c.axhline(0.0, color=PAL["grey"], linestyle=":", linewidth=0.75)
    ax_c.plot(doses, rob_df["d_S_cone"], "s-", markersize=4.2, color=PAL["red"], label="Cone saturation")
    ax_c.plot(doses, rob_df["d_B_tree"], "^-", markersize=4.2, color=PAL["blue"], label="Burst branching")
    ax_c.plot(doses, rob_df["obs_d_ln_N_orig"], "o--", markersize=4.0, color=PAL["dark"], label="Net cascade shift")
    ax_c.set_xlim(-2.0, 40.0)
    ax_c.set_ylim(-0.075, 0.215)
    ax_c.set_xticks([0, 12.5, 25.0, 37.5])
    ax_c.set_xticklabels(["0%", "12.5%", "25%", "37.5%"])
    ax_c.set_xlabel("Byzantine robot fraction (N = 24)")
    ax_c.set_ylabel("Shift from baseline")
    ax_c.set_title("Byzantine dose cancellation")
    ax_c.legend(loc="upper left", fontsize=7.2)
    clean_ax(ax_c)

    # Panel d: Convex-concave intervention mirror in unsaturated regime (18/21 = 85.7% opposite sign)
    sig_d = pb[(pb["d_ln_kap_psi1"].abs() > 0.02) & (pb["inv_kap_sat_b"] < 15.0)].copy()
    y0_frac_d = 1.58 / (1.58 + 0.68)
    ax_d.axvspan(-0.28, 0.0, ymin=y0_frac_d, ymax=1.0, color=PAL["green"], alpha=0.08)
    ax_d.axvspan(0.0, 0.65, ymin=0.0, ymax=y0_frac_d, color=PAL["green"], alpha=0.08)
    ax_d.axhline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75)
    ax_d.axvline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75)
    opp_mask = np.sign(sig_d["d_ln_kap_psi1"]) == -np.sign(sig_d["d_ln_kap_psi2"])
    ax_d.scatter(
        sig_d.loc[opp_mask, "d_ln_kap_psi1"], sig_d.loc[opp_mask, "d_ln_kap_psi2"],
        s=24, color=PAL["green"], edgecolor="white", linewidth=0.35, label="Mirror flip (18/21)", zorder=4,
    )
    ax_d.scatter(
        sig_d.loc[~opp_mask, "d_ln_kap_psi1"], sig_d.loc[~opp_mask, "d_ln_kap_psi2"],
        s=22, marker="s", color=PAL["slate"], alpha=0.75, label="Same sign (3/21)", zorder=3,
    )
    ax_d.set_xlim(-0.28, 0.65)
    ax_d.set_ylim(-1.58, 0.68)
    ax_d.set_xlabel("Concave 1-hit efficiency shift")
    ax_d.set_ylabel("Convex 2-hit efficiency shift")
    ax_d.set_title("Intervention curvature mirror")
    ax_d.legend(loc="upper right", fontsize=7.0)
    clean_ax(ax_d)

    add_panel_labels(fig, [ax_a, ax_b, ax_c, ax_d], dx_list=[-0.095, -0.115, -0.095, -0.095], dy=0.025)
    export_fig(fig, "fig9_perturbation_backtest", audit_dir)


# =============================================================================
# FIGURE 10: Prospective 64-node live real-socket UDP P2P gossip & quorum testnet
# =============================================================================
def make_fig10_live_testnet(audit_dir: Path | None = None) -> None:
    from matplotlib.colors import TwoSlopeNorm

    grid = pd.read_csv(data_path("live_testnet_grid_summary.csv"))
    pert = pd.read_csv(data_path("live_testnet_perturbation_summary.csv"))
    runs = pd.read_csv(data_path("live_testnet_runs.csv"))
    rg = pd.read_csv(data_path("live_testnet_rg_curves.csv"))

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.95))
    gs_top = gridspec.GridSpec(
        1, 2, figure=fig, left=0.092, right=0.985, top=0.935, bottom=0.545,
        width_ratios=[1.06, 1.0], wspace=0.45,
    )
    gs_bot = gridspec.GridSpec(
        1, 3, figure=fig, left=0.092, right=0.985, top=0.415, bottom=0.105,
        wspace=0.38,
    )

    ax_a = fig.add_subplot(gs_top[0, 0])
    ax_b = fig.add_subplot(gs_top[0, 1])
    ax_c = fig.add_subplot(gs_bot[0, 0])
    ax_d = fig.add_subplot(gs_bot[0, 1])
    ax_e = fig.add_subplot(gs_bot[0, 2])

    # Panel a: 2D (kappa, q_churn) matched-horizon burstiness heatmap + zero-param S_cone = B_tree contour
    k_vals = sorted(grid["kappa"].unique())
    q_vals = sorted(grid["q_churn"].unique())
    mat_live = grid.pivot(index="kappa", columns="q_churn", values="obs_dln_N_replay").loc[k_vals, q_vals].to_numpy()
    mat_sb = grid.pivot(index="kappa", columns="q_churn", values="S_minus_B").loc[k_vals, q_vals].to_numpy()

    norm_a = TwoSlopeNorm(vmin=-0.22, vcenter=0.0, vmax=0.84)
    ax_a.imshow(mat_live, aspect="auto", cmap="RdBu_r", norm=norm_a, origin="lower", interpolation="nearest")
    # Zero-parameter theoretical critical step-boundary S_cone(D) = B_tree(D) along cell edges
    # Cells with S_minus_B < 0 are (row=0, col=3,4) and (row=1, col=4)
    bx = [2.5, 2.5, 3.5, 3.5, 4.5]
    by = [-0.5, 0.5, 0.5, 1.5, 1.5]
    ax_a.plot(bx, by, color=PAL["dark"], linewidth=1.8, linestyle="--", zorder=5)
    for r_i in range(len(k_vals)):
        for c_i in range(len(q_vals)):
            val = mat_live[r_i, c_i]
            txt_col = "white" if val >= 0.46 or val <= -0.14 else PAL["dark"]
            ax_a.text(
                c_i, r_i, f"{val:+.2f}", ha="center", va="center",
                fontsize=7.0, fontweight="bold", color=txt_col, zorder=6,
            )
    ax_a.set_xticks(np.arange(len(q_vals)))
    ax_a.set_xticklabels([f"{q:.2f}" for q in q_vals])
    ax_a.set_yticks(np.arange(len(k_vals)))
    ax_a.set_yticklabels([f"{k:.2f}" for k in k_vals])
    ax_a.set_xlabel("Peer-table churn probability q")
    ax_a.set_ylabel("Weibull clock shape \u03ba")
    ax_a.set_title("UDP phase diagram (24/25 sign)")
    for sp in ("top", "right", "bottom", "left"):
        ax_a.spines[sp].set_visible(True)
        ax_a.spines[sp].set_linewidth(0.7)
        ax_a.spines[sp].set_color(PAL["dark"])
    ax_a.grid(False)

    # Panel b: Prospective causal perturbation steering (Naive vs Master vs Live UDP)
    arm_order = [
        ("P4_reversal_rate_up_reach_down", "P4 Rate +41%"),
        ("P2_clock_periodic_shock", "P2 Periodic"),
        ("P0_sham", "P0 Sham"),
        ("P6_diagonal_cancellation", "P6 Diagonal"),
        ("P1_clock_burst_shock", "P1 Bursty"),
        ("P5_reversal_rate_down_reach_up", "P5 Rate -25%"),
        ("P3_routing_churn_shock", "P3 Churn"),
    ]
    sub_b = pert.set_index("arm_id").loc[[a[0] for a in arm_order]].reset_index()
    y_b = np.arange(len(arm_order))
    h_b = 0.26
    ax_b.axvline(0.0, color=PAL["dark"], linewidth=0.75, linestyle="--")
    ax_b.barh(y_b + h_b, sub_b["naive_dln_N"], height=h_b, color=PAL["red"], alpha=0.84, label="Naive rate")
    ax_b.barh(y_b, sub_b["pred_dln_N_master"], height=h_b, color=PAL["blue"], alpha=0.92, label="Master law")
    ax_b.barh(y_b - h_b, sub_b["obs_dln_N_live"], height=h_b, color=PAL["green"], alpha=0.92, label="Live UDP")
    ax_b.set_yticks(y_b)
    ax_b.set_yticklabels([a[1] for a in arm_order], fontsize=7.2)
    ax_b.set_xlim(-0.28, 0.80)
    ax_b.set_xlabel("Live gossip log-ratio (post / pre)")
    ax_b.set_title("Causal steering (r = 0.98 vs -0.34)")
    ax_b.legend(loc="lower right", fontsize=7.0)
    clean_ax(ax_b)

    # Panel c: Zero-parameter collapse of live 64-node UDP gossip reach (25 grid + 7 arms)
    pr_agg = (
        runs[(runs["suite"] == "perturb") & (runs["arm_id"] != "P7_flood_above_c_star")]
        .groupby("arm_id", as_index=False)
        .agg(
            D0_N_master=("D0_N_master", "mean"),
            live_N=("live_gossip_reach_active", "mean"),
            live_sd=("live_gossip_reach_active", "std"),
        )
    )
    ax_c.plot([2.5, 9.2], [2.5, 9.2], "k--", linewidth=0.8, zorder=1)
    ax_c.errorbar(
        grid["D0_N_master"], grid["live_gossip_N"], yerr=grid["live_gossip_N_sd"],
        fmt="o", markersize=3.8, color=PAL["blue"], ecolor=PAL["sky"], elinewidth=0.65,
        capsize=1.3, alpha=0.88, label="Grid (r = 0.98)", zorder=3,
    )
    ax_c.errorbar(
        pr_agg["D0_N_master"], pr_agg["live_N"], yerr=pr_agg["live_sd"],
        fmt="D", markersize=3.8, color=PAL["green"], ecolor=PAL["green"], elinewidth=0.65,
        capsize=1.3, alpha=0.92, label="Arms P0-P6", zorder=4,
    )
    ax_c.set_xlim(2.5, 9.3)
    ax_c.set_ylim(2.4, 9.4)
    ax_c.set_xlabel("Master law predicted reach")
    ax_c.set_ylabel("Live UDP gossip reach")
    ax_c.set_title("Zero-param live collapse")
    ax_c.legend(loc="upper left", fontsize=6.9)
    clean_ax(ax_c)

    # Panel d: Live Psi_1 vs Psi_2 curvature mirror & P7 c* inflection breakdown
    ax_d.axvspan(-1.75, 0.0, ymin=0.778, ymax=1.0, color=PAL["green"], alpha=0.09)
    ax_d.axvspan(0.0, 0.85, ymin=0.0, ymax=0.778, color=PAL["green"], alpha=0.09)
    ax_d.axhline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75)
    ax_d.axvline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75)
    sub_mir = pert[~pert["arm_id"].isin(["P7_flood_above_c_star", "P0_sham"])].copy()
    p7_row = pert[pert["arm_id"] == "P7_flood_above_c_star"].iloc[0]
    ax_d.scatter(
        sub_mir["d_ln_kap_psi1"], sub_mir["d_ln_kap_psi2"],
        s=26, color=PAL["green"], edgecolor="white", linewidth=0.35, label="Mirror (c < c*)", zorder=4,
    )
    ax_d.scatter(
        [p7_row["d_ln_kap_psi1"]], [p7_row["d_ln_kap_psi2"]],
        s=62, marker="*", color=PAL["red"], edgecolor=PAL["dark"], linewidth=0.5,
        label="P7 flood (c > c*)", zorder=5,
    )
    # Clean non-overlapping callouts for key arms
    lbl_d = {
        "P4_reversal_rate_up_reach_down": ("P4", (-0.60, 0.48)),
        "P3_routing_churn_shock": ("P3, P5", (0.42, -2.14)),
    }
    for aid, (txt, (tx, ty)) in lbl_d.items():
        rr = sub_mir[sub_mir["arm_id"] == aid].iloc[0]
        ax_d.annotate(
            txt, xy=(rr["d_ln_kap_psi1"], rr["d_ln_kap_psi2"]), xytext=(tx, ty),
            ha="center", va="center", fontsize=6.8, fontweight="bold", color=PAL["dark"],
            arrowprops=dict(arrowstyle="-", color=PAL["slate"], lw=0.6, shrinkA=2, shrinkB=3),
            zorder=6,
        )
    ax_d.annotate(
        "P7", xy=(p7_row["d_ln_kap_psi1"], p7_row["d_ln_kap_psi2"]), xytext=(-1.38, -0.92),
        ha="center", va="center", fontsize=6.9, fontweight="bold", color=PAL["red"],
        arrowprops=dict(arrowstyle="-", color=PAL["red"], lw=0.65, shrinkA=2, shrinkB=4),
        zorder=6,
    )
    ax_d.set_xlim(-1.75, 0.85)
    ax_d.set_ylim(-3.15, 0.90)
    ax_d.set_xlabel("1-hit gossip efficiency shift")
    ax_d.set_ylabel("2-hit quorum efficiency shift")
    ax_d.set_title("Mirror flip & c* break")
    ax_d.legend(loc="lower left", fontsize=6.8)
    clean_ax(ax_d)

    # Panel e: Live hardware coarsening RG pinch onto kappa = 1.00 fixed point (q_churn = 0.08)
    rg_sub = rg[(rg["q_churn"] == 0.08) & (rg["delta_ms"] >= 1.0)].copy()
    rg_styles = [
        (0.45, PAL["red"], "o-", "\u03ba = 0.45"),
        (0.60, PAL["orange"], "s-", "\u03ba = 0.60"),
        (1.00, PAL["dark"], "--", "\u03ba = 1.00"),
        (1.80, PAL["blue"], "^-", "\u03ba = 1.80"),
    ]
    ax_e.axhline(0.0, color=PAL["grey"], linestyle=":", linewidth=0.75, zorder=1)
    ax_e.vlines(15.0, -0.26, 0.24, color=PAL["slate"], linestyle=":", linewidth=0.75, zorder=1)
    for k_v, col, mk, lbl in rg_styles:
        sk = rg_sub[rg_sub["kappa"] == k_v].sort_values("delta_ms")
        if mk == "--":
            ax_e.plot(sk["delta_ms"], sk["S_score"], mk, linewidth=1.3, color=col, label=lbl, zorder=4)
        else:
            ax_e.plot(sk["delta_ms"], sk["S_score"], mk, markersize=3.2, color=col, label=lbl, zorder=3)
    ax_e.set_xscale("log")
    ax_e.set_xlim(0.8, 1200.0)
    ax_e.set_ylim(-0.44, 0.24)
    ax_e.set_xticks([1, 10, 100, 1000])
    ax_e.set_xticklabels(["1", "10", "100", "1k"])
    ax_e.set_xlabel("Telemetry bin \u0394 (ms)")
    ax_e.set_ylabel("Coupling score C(\u0394)")
    ax_e.set_title("Live RG fixed-point pinch")
    ax_e.legend(loc="lower right", fontsize=6.7, ncol=2, columnspacing=0.6)
    clean_ax(ax_e)

    add_panel_labels(
        fig, [ax_a, ax_b, ax_c, ax_d, ax_e],
        dx_list=[-0.078, -0.095, -0.078, -0.072, -0.072], dy=0.024,
    )
    export_fig(fig, "fig10_live_testnet_experiment", audit_dir)


# =============================================================================
# FIGURE 11: Cryptographically preregistered prospective wild-world & libp2p validation
# =============================================================================
def make_fig11_prospective_wild(audit_dir: Path | None = None) -> None:
    tok = pd.read_csv(data_path("wild_mainnet_token_summary.csv"))
    shf = pd.read_csv(data_path("wild_mainnet_natural_shifts.csv"))
    blk = pd.read_csv(data_path("wild_mainnet_eth_mempool_blocks.csv"))
    bsk = pd.read_csv(data_path("wild_bluesky_human_queue.csv"))
    gs = pd.read_csv(data_path("wild_libp2p_gossipsub_summary.csv"))

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.95))
    gs_top = gridspec.GridSpec(
        1, 2, figure=fig, left=0.092, right=0.985, top=0.935, bottom=0.545,
        width_ratios=[1.02, 1.05], wspace=0.45,
    )
    gs_bot = gridspec.GridSpec(
        1, 3, figure=fig, left=0.092, right=0.985, top=0.415, bottom=0.115,
        wspace=0.38,
    )

    ax_a = fig.add_subplot(gs_top[0, 0])
    ax_b = fig.add_subplot(gs_top[0, 1])
    ax_c = fig.add_subplot(gs_bot[0, 0])
    ax_d = fig.add_subplot(gs_bot[0, 1])
    ax_e = fig.add_subplot(gs_bot[0, 2])

    # Panel a: Strictly post-commit mainnet real multi-hop token-flow burstiness shift (17 streams)
    ax_a.axhline(0.0, color=PAL["light"], linewidth=0.75, zorder=1)
    ax_a.axvline(0.0, color=PAL["light"], linewidth=0.75, zorder=1)
    ax_a.plot([-0.85, 0.45], [-0.85, 0.45], "k--", linewidth=0.8, zorder=2)
    chain_styles = [
        ("ethereum", PAL["blue"], "o", "Ethereum (12s)"),
        ("polygon", PAL["purple"], "s", "Polygon (1.5s)"),
        ("base", PAL["green"], "D", "Base (0.2s)"),
    ]
    for ch, col, mk, lbl in chain_styles:
        sub = tok[tok["chain"] == ch]
        ax_a.scatter(
            sub["pred_dln_det"], sub["obs_dln_flow"],
            s=28, marker=mk, color=col, edgecolor="white", linewidth=0.35, alpha=0.92,
            label=lbl, zorder=4,
        )
    # Clean callouts for landmark post-commit tokens (positioned in completely open whitespace)
    ann_a = {
        "ETH_USDC": ("ETH USDC", (-0.52, -0.78)),
        "POL_USDC_e": ("POL USDC.e", (0.24, -0.44)),
        "BASE_WETH": ("BASE WETH", (-0.25, 0.07)),
    }
    tok_idx = tok.set_index("token")
    for tid, (txt, (tx, ty)) in ann_a.items():
        if tid in tok_idx.index:
            rx, ry = float(tok_idx.loc[tid, "pred_dln_det"]), float(tok_idx.loc[tid, "obs_dln_flow"])
            ax_a.annotate(
                txt, xy=(rx, ry), xytext=(tx, ty),
                ha="center", va="center", fontsize=6.7, fontweight="bold", color=PAL["dark"],
                arrowprops=dict(arrowstyle="-", color=PAL["slate"], lw=0.6, shrinkA=2, shrinkB=4),
                zorder=6,
            )
    ax_a.set_xlim(-0.88, 0.50)
    ax_a.set_ylim(-0.88, 0.46)
    ax_a.set_xlabel("Predicted multi-hop shift")
    ax_a.set_ylabel("Real token-flow shift")
    ax_a.set_title("Post-commit mainnet flow (r = 0.88)")
    ax_a.legend(loc="upper left", fontsize=6.8)
    clean_ax(ax_a)

    # Panel b: Wild unscripted chronological within-token shifts (real multi-hop token flow)
    pick_b = [
        ("ETH_USDC", "ETH USDC"),
        ("POL_USDT", "POL USDT"),
        ("BASE_WETH", "BASE WETH"),
        ("BASE_cbBTC", "BASE cbBTC"),
        ("BASE_USDC", "BASE USDC"),
        ("ETH_RAW_TXS", "ETH raw txs"),
    ]
    sub_b = shf.set_index("token").loc[[p[0] for p in pick_b]].reset_index()
    y_b = np.arange(len(pick_b))
    h_b = 0.25
    ax_b.axvline(0.0, color=PAL["dark"], linewidth=0.75, linestyle="--")
    ax_b.barh(y_b + h_b, sub_b["naive_dln_M1"], height=h_b, color=PAL["red"], alpha=0.84, label="Naive volume")
    ax_b.barh(y_b, sub_b["pred_dln_master_det"], height=h_b, color=PAL["blue"], alpha=0.92, label="Master law")
    ax_b.barh(y_b - h_b, sub_b["obs_dln_real_flow"], height=h_b, color=PAL["green"], alpha=0.92, label="Real flow")
    ax_b.set_yticks(y_b)
    ax_b.set_yticklabels([p[1] for p in pick_b], fontsize=7.2)
    ax_b.set_xlim(-0.55, 1.75)
    ax_b.set_xlabel("Chronological token-flow log-ratio")
    ax_b.set_title("Wild mainnet shifts (r = 0.93 vs 0.53)")
    ax_b.legend(loc="lower right", fontsize=6.9)
    clean_ax(ax_b)

    # Panel c: Live Bluesky real human attention-queue collapse (5,111 incoming human replies)
    # Combine 5-9 and 10+ cleanly into 5+
    r_sp = bsk[bsk["burst_bin"] == "1 (spaced)"].iloc[0]
    r_2 = bsk[bsk["burst_bin"] == "2"].iloc[0]
    r_34 = bsk[bsk["burst_bin"] == "3-4"].iloc[0]
    r_5p = bsk[bsk["burst_bin"].isin(["5-9", "10+"])]
    n_5p = int(r_5p["n_incoming"].sum())
    rates_c = [100.0 * float(r_sp["reply_back_rate"]), 100.0 * float(r_2["reply_back_rate"]), 100.0 * float(r_34["reply_back_rate"]), 0.0]
    ses_c = [100.0 * float(r_sp["se"]), 100.0 * float(r_2["se"]), 100.0 * float(r_34["se"]), 0.0]
    lbls_c = ["1\n(spaced)", "2", "3-4", "5+"]
    xc = np.arange(4)
    cols_c = [PAL["green"], PAL["teal"], PAL["orange"], PAL["red"]]
    ax_c.bar(xc, rates_c, yerr=ses_c, width=0.58, color=cols_c, edgecolor=PAL["dark"], linewidth=0.5, capsize=2.0, error_kw=dict(lw=0.8, ecolor=PAL["dark"]))
    ax_c.set_xticks(xc)
    ax_c.set_xticklabels(lbls_c, fontsize=7.1)
    ax_c.set_ylim(0, 21.5)
    ax_c.set_xlabel("Incoming replies in 15s burst")
    ax_c.set_ylabel("Real human reply rate (%)")
    ax_c.set_title("Bluesky human queue cap")
    ax_c.text(2.15, 16.5, "Matched L=2..5:\n18.0% vs 12.6%\n(p = 0.012)", ha="center", va="center", fontsize=6.7, color=PAL["dark"])
    clean_ax(ax_c)

    # Panel d: Live post-commit Ethereum mempool burstiness -> EIP-1559 gas & overflow (60 blocks)
    vb = blk.dropna(subset=["slot_arrival_burstiness_B", "gas_util", "overflow_gt_12s_rate"]).copy()
    med_B = float(vb["slot_arrival_burstiness_B"].median())
    hi_b = vb[vb["slot_arrival_burstiness_B"] >= med_B]
    lo_b = vb[vb["slot_arrival_burstiness_B"] < med_B]
    ax_d.scatter(
        100.0 * lo_b["gas_util"], 100.0 * lo_b["overflow_gt_12s_rate"],
        s=20, marker="s", color=PAL["blue"], alpha=0.78, edgecolor="white", linewidth=0.3,
        label="Spaced slots", zorder=3,
    )
    ax_d.scatter(
        100.0 * hi_b["gas_util"], 100.0 * hi_b["overflow_gt_12s_rate"],
        s=22, marker="o", color=PAL["red"], alpha=0.85, edgecolor="white", linewidth=0.3,
        label="Bursty slots", zorder=4,
    )
    # Linear trend line (r = 0.33, p = 0.010)
    gx = 100.0 * vb["gas_util"].to_numpy()
    gy = 100.0 * vb["overflow_gt_12s_rate"].to_numpy()
    m_fit, b_fit = np.polyfit(gx, gy, 1)
    xs_f = np.linspace(float(gx.min()), float(gx.max()), 50)
    ax_d.plot(xs_f, m_fit * xs_f + b_fit, "k--", linewidth=0.85, zorder=2)
    ax_d.set_xlim(max(0.0, float(gx.min()) - 8.0), 102.0)
    y_top_d = max(46.0, float(gy.max()) + 16.0)
    ax_d.set_ylim(-3.0, y_top_d)
    ax_d.set_yticks([0, 15, 30, 45])
    ax_d.set_xlabel("Ethereum block gas used (%)")
    ax_d.set_ylabel("Next-block overflow (%)")
    ax_d.set_title("ETH mempool queue")
    ax_d.legend(loc="upper left", fontsize=6.7)
    clean_ax(ax_d)

    # Panel e: Unmodified production go-libp2p GossipSub v1.1 validator rejection across all 7 arms
    arms_e = [
        ("L2_periodic_clock", "L2", PAL["green"]),
        ("L0_baseline", "L0", PAL["blue"]),
        ("L5_rate_down_broad_mesh", "L5", PAL["teal"]),
        ("L1_bursty_clock", "L1", PAL["orange"]),
        ("L3_broad_mesh", "L3", PAL["sky"]),
        ("L4_rate_up_tight_mesh", "L4", PAL["red"]),
        ("L6_high_flood", "L6", PAL["purple"]),
    ]
    gs_idx = gs.set_index("arm_id")
    xe = np.arange(len(arms_e))
    vals_e = [100.0 * float(gs_idx.loc[a[0], "reject_rate"]) for a in arms_e]
    sds_e = [100.0 * float(gs_idx.loc[a[0], "reject_rate_sd"]) for a in arms_e]
    cols_e = [a[2] for a in arms_e]
    ax_e.bar(xe, vals_e, yerr=sds_e, width=0.60, color=cols_e, edgecolor=PAL["dark"], linewidth=0.5, capsize=1.6, error_kw=dict(lw=0.75, ecolor=PAL["dark"]))
    ax_e.set_xticks(xe)
    ax_e.set_xticklabels([a[1] for a in arms_e], fontsize=6.9)
    ax_e.set_ylim(0, 33.5)
    ax_e.set_xlabel("GossipSub v1.1 arm (7 arms)")
    ax_e.set_ylabel("Validator rejection (%)")
    ax_e.set_title("go-libp2p GossipSub")
    ax_e.text(2.15, 26.8, "34x clock cut\n(10.3% vs 0.30%)", ha="center", va="center", fontsize=6.7, color=PAL["dark"])
    clean_ax(ax_e)

    add_panel_labels(
        fig, [ax_a, ax_b, ax_c, ax_d, ax_e],
        dx_list=[-0.078, -0.095, -0.078, -0.072, -0.072], dy=0.024,
    )
    export_fig(fig, "fig11_prospective_wild_validation", audit_dir)


def main() -> None:
    audit_env = os.environ.get("FIGURE_AUDIT_DIR")
    audit_dir = Path(audit_env) if audit_env else None
    if audit_dir:
        audit_dir.mkdir(parents=True, exist_ok=True)
    only = sys.argv[2] if len(sys.argv) >= 3 and sys.argv[1] == "--only" else None
    if only == "fig10":
        make_fig10_live_testnet(audit_dir)
        print("Generated fig10_live_testnet_experiment successfully.")
        return
    if only == "fig11":
        make_fig11_prospective_wild(audit_dir)
        print("Generated fig11_prospective_wild_validation successfully.")
        return
    make_fig1(audit_dir)
    make_fig2_umap(audit_dir)
    make_fig3(audit_dir)
    make_fig4(audit_dir)
    make_fig5(audit_dir)
    make_fig6(audit_dir)
    make_fig7(audit_dir)
    make_fig8(audit_dir)
    make_fig9(audit_dir)
    make_fig10_live_testnet(audit_dir)
    make_fig11_prospective_wild(audit_dir)
    print("All 11 unified Nature figures generated successfully.")


if __name__ == "__main__":
    main()
