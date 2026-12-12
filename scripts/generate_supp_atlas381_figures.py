#!/usr/bin/env python3
"""Generate publication-ready supplementary figures for the Atlas-381 Dynamical Programme:

  - figS19_atlas381_spreading_crossovers.pdf
  - figS20_atlas381_residuals_regime_robustness.pdf

Sized at exact 170 mm (6.693 in) Nature double-column width.
"""
from __future__ import annotations

import argparse
import json
import shutil
import warnings
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.gridspec as gridspec
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

warnings.filterwarnings("ignore")

REPO_ROOT = Path(__file__).resolve().parents[1]
TEXTWIDTH_IN = 6.693  # 170 mm

mpl.rcParams.update(
    {
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica", "sans-serif"],
        "font.size": 7.1,
        "axes.titlesize": 7.5,
        "axes.titleweight": "bold",
        "axes.titlepad": 4.5,
        "axes.labelsize": 7.2,
        "axes.labelpad": 2.6,
        "xtick.labelsize": 6.3,
        "ytick.labelsize": 6.3,
        "legend.fontsize": 5.8,
        "legend.frameon": False,
        "legend.handlelength": 1.25,
        "legend.handletextpad": 0.35,
        "legend.labelspacing": 0.22,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.linewidth": 0.75,
        "xtick.major.width": 0.65,
        "ytick.major.width": 0.65,
        "xtick.major.size": 2.3,
        "ytick.major.size": 2.3,
        "lines.linewidth": 1.35,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    }
)

PAL = {
    "blue": "#0F4D92",
    "sky": "#3775BA",
    "green": "#008B68",
    "teal": "#0D9488",
    "red": "#B64342",
    "orange": "#D97706",
    "purple": "#7E4E90",
    "slate": "#475569",
    "grey": "#94A3B8",
    "light": "#CBD5E1",
    "dark": "#1E293B",
}


def clean_ax(ax: plt.Axes, grid_axis: str = "y") -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    if grid_axis:
        ax.grid(axis=grid_axis, color="#E2E8F0", linewidth=0.45, linestyle="-", zorder=0)


def add_panel_label(ax: plt.Axes, label: str, x: float = -0.17, y: float = 1.08) -> None:
    ax.text(x, y, label, transform=ax.transAxes, fontsize=9.5, fontweight="bold", va="top", ha="left", color="#0F172A")


def make_fig_s19(data_dir: Path, out_path: Path) -> None:
    elig = pd.read_csv(data_dir / "atlas381_eligibility.csv")
    sp = pd.read_csv(data_dir / "atlas381_spreading.csv")
    resid = pd.read_csv(data_dir / "atlas381_residual_mechanisms.csv")
    with open(data_dir / "atlas381_summary.json") as f:
        summ = json.load(f)

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 6.25))
    gs = gridspec.GridSpec(
        2, 2, figure=fig, width_ratios=[1.08, 1.0], height_ratios=[1.05, 1.0],
        wspace=0.38, hspace=0.38, left=0.10, right=0.975, top=0.935, bottom=0.08,
    )

    # ------------------------------------------------------------------
    # Panel a: Full 381-network UMAP overlaid with Delta_SI (341 evaluated / 142 families)
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(gs[0, 0])
    clean_ax(ax_a, grid_axis="")
    prim_sp = sp[(sp["is_primary"] == True) & (sp["status"] == "evaluated")][["dataset_id", "delta_mc"]]
    umap_df = elig[["dataset_id", "umap_x", "umap_y", "region_k9"]].merge(prim_sp, on="dataset_id", how="left")
    un_ev = umap_df[umap_df["delta_mc"].isna()]
    ev_u = umap_df[umap_df["delta_mc"].notna()]
    ax_a.scatter(un_ev["umap_x"], un_ev["umap_y"], s=14, facecolors="none", edgecolors="#94A3B8", linewidths=0.65, label=f"Excluded / unres. ({len(un_ev)})", zorder=2)
    sc = ax_a.scatter(
        ev_u["umap_x"], ev_u["umap_y"],
        c=np.clip(ev_u["delta_mc"], -2.0, 2.0),
        cmap="RdBu_r", vmin=-2.0, vmax=2.0,
        s=15, edgecolors="#1E293B", linewidths=0.25, alpha=0.92, zorder=3,
    )
    cb = fig.colorbar(sc, ax=ax_a, fraction=0.044, pad=0.025, shrink=0.84)
    cb.ax.tick_params(labelsize=5.7)
    cb.set_label(r"$\Delta_{\mathrm{SI}} = \log(N_{\mathrm{shuf}}/N_{\mathrm{orig}})$", fontsize=6.1)
    ax_a.set_xlabel("UMAP 1 (harmonized 9D structural space)")
    ax_a.set_ylabel("UMAP 2")
    ax_a.set_title("Full-Atlas spreading (341 nets, 142 fam)", loc="left", pad=5.0)
    ax_a.legend(loc="lower right", fontsize=5.6, handletextpad=0.2, frameon=True, facecolor="white", framealpha=0.9, edgecolor="#CBD5E1")
    add_panel_label(ax_a, "a", x=-0.16, y=1.08)

    # ------------------------------------------------------------------
    # Panel b: Predicted vs Observed Delta_SI (Exact 2-hop & Sandwich Midpoint) + cert inset
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(gs[0, 1])
    clean_ax(ax_b, grid_axis="both")
    y = resid["delta_mc"].to_numpy(float)
    x_2h = resid["delta_2hop"].to_numpy(float)
    x_mid = resid["delta_sandwich_mid"].to_numpy(float)
    lim = 3.2
    ax_b.plot([-lim, lim], [-lim, lim], "--", color="#64748B", linewidth=0.9, zorder=1)
    ax_b.axhline(0, color="#CBD5E1", linewidth=0.5, zorder=1)
    ax_b.axvline(0, color="#CBD5E1", linewidth=0.5, zorder=1)
    ax_b.scatter(x_2h, y, s=11, color=PAL["orange"], alpha=0.38, edgecolors="none", label="Exact 2-hop (fam r=0.806)", zorder=2)
    ax_b.scatter(x_mid, y, s=13, color=PAL["blue"], alpha=0.78, edgecolors="white", linewidths=0.2, label="Sandwich mid. (fam r=0.976)", zorder=3)
    ax_b.set_xlim(-lim, lim)
    ax_b.set_ylim(-lim, lim)
    ax_b.set_xlabel(r"Parameter-free prediction $\hat{\Delta}_{\mathrm{sp}}$")
    ax_b.set_ylabel(r"Observed strict-time MC $\Delta_{\mathrm{SI}}$")
    ax_b.set_title(r"Zero-param predictions ($D=10\mu, p=0.20$)", loc="left", pad=5.0)
    ax_b.legend(loc="upper left", fontsize=5.7)

    ins = ax_b.inset_axes([0.55, 0.14, 0.42, 0.30])
    ins.patch.set_facecolor("white")
    ins.patch.set_alpha(0.95)
    cert_d = summ["stage2_spreading_and_bounds"]["certified_bounds_by_condition"]
    c_keys = [("D1_p0.20", "1μ"), ("D10_p0.05", "p.05"), ("D10_p0.20", "10μ"), ("D100_p0.20", "100μ")]
    c_vals = [100.0 * cert_d[k]["coverage_frac"] for k, _ in c_keys]
    ins.bar(np.arange(len(c_keys)), c_vals, color=[PAL["teal"], PAL["sky"], PAL["blue"], PAL["purple"]], edgecolor="#1E293B", linewidth=0.45, width=0.66)
    ins.set_xticks(np.arange(len(c_keys)))
    ins.set_xticklabels([lbl for _, lbl in c_keys], fontsize=5.0)
    ins.set_ylim(0, 68)
    ins.set_ylabel("Cert. %", fontsize=5.1, labelpad=1.2)
    ins.tick_params(axis="y", labelsize=4.9, length=1.8)
    ins.tick_params(axis="x", length=1.8, pad=1.5)
    ins.spines["top"].set_visible(False)
    ins.spines["right"].set_visible(False)
    ins.set_title("Certified (463/463 sound)", fontsize=5.2, fontweight="bold", pad=2.0)
    for i, v in enumerate(c_vals):
        ins.text(i, v + 2.2, f"{v:.0f}%", ha="center", va="bottom", fontsize=4.8, fontweight="bold", color="#0F172A")
    add_panel_label(ax_b, "b", x=-0.18, y=1.08)

    # ------------------------------------------------------------------
    # Panel c: Universal ordering across 8-horizon ladder (empirical vs simultaneous 95%)
    # ------------------------------------------------------------------
    ax_c = fig.add_subplot(gs[1, 0])
    clean_ax(ax_c, grid_axis="y")
    mh = summ["stage3_multiplicity_and_ordering"]["by_horizon"]
    hs = [1, 2, 5, 10, 20, 50, 100, 200]
    emp_fw = [100.0 * mh[f"D{h}"]["empirical_universal_dom_frac_famw"] for h in hs]
    emp_net = [100.0 * mh[f"D{h}"]["empirical_universal_dom_frac_net"] for h in hs]
    stat_95 = [100.0 * mh[f"D{h}"]["stat_supported_dom_frac_net"] for h in hs]
    ax_c.plot(hs, emp_fw, "o-", color=PAL["blue"], markersize=4.0, label="Empirical dom. (family-wt)")
    ax_c.plot(hs, emp_net, "s--", color=PAL["sky"], markersize=3.4, linewidth=1.0, label="Empirical dom. (all nets)")
    ax_c.plot(hs, stat_95, "^-", color=PAL["green"], markersize=4.0, label="Simul. 95% band (m=1..15)")
    ax_c.fill_between(hs, stat_95, emp_fw, color=PAL["sky"], alpha=0.10)
    ax_c.set_xscale("log")
    ax_c.set_xticks(hs)
    ax_c.set_xticklabels([str(h) for h in hs])
    ax_c.set_ylim(0, 82)
    ax_c.set_xlabel(r"Observation horizon $D / \mu$")
    ax_c.set_ylabel("Networks with universal ordering (%)")
    ax_c.set_title("Universal ordering (8 horizons, 2,051 pairs)", loc="left", pad=5.0)
    ax_c.legend(loc="center left", bbox_to_anchor=(0.02, 0.36), fontsize=5.6, frameon=True, facecolor="white", framealpha=0.88, edgecolor="#E2E8F0")
    ax_c.text(0.97, 0.95, "15-concave agree: 100.0%\nCrossing reversals: 817/817", transform=ax_c.transAxes, fontsize=5.5, va="top", ha="right", color=PAL["dark"], bbox=dict(boxstyle="round,pad=0.22", facecolor="#F8FAFC", edgecolor="#CBD5E1", linewidth=0.5))
    add_panel_label(ax_c, "c", x=-0.16, y=1.08)

    # ------------------------------------------------------------------
    # Panel d: Balanced 8-horizon crossover trajectory (66 nets / 63 fam)
    # ------------------------------------------------------------------
    ax_d = fig.add_subplot(gs[1, 1])
    clean_ax(ax_d, grid_axis="y")
    b8p = summ["stage5_crossovers"]["horizon_profile_balanced_8h"]
    obs_s = [100.0 * b8p[f"D{h}"]["obs_frac_suppressed_famw"] for h in hs]
    ex_s = [100.0 * b8p[f"D{h}"]["exact2hop_frac_suppressed_net"] for h in hs]
    c4_s = [100.0 * b8p[f"D{h}"]["cap4_frac_suppressed_net"] for h in hs]
    dmp_s = [100.0 * b8p[f"D{h}"]["dmp_frac_suppressed_net"] for h in hs]
    ax_d.plot(hs, obs_s, "o-", color=PAL["dark"], linewidth=1.7, markersize=4.3, label="Observed MC SI (fam-wt)", zorder=4)
    ax_d.plot(hs, dmp_s, "^--", color=PAL["green"], linewidth=1.2, markersize=3.5, label="Strict-time DMP", zorder=3)
    ax_d.plot(hs, ex_s, "s:", color=PAL["orange"], linewidth=1.2, markersize=3.4, label="Exact 2-hop", zorder=3)
    ax_d.plot(hs, c4_s, "d-.", color=PAL["purple"], linewidth=1.0, markersize=3.1, label="Cap-4 (frozen)", zorder=2)
    ax_d.axhline(50.0, color="#94A3B8", linestyle=":", linewidth=0.7)
    ax_d.set_xscale("log")
    ax_d.set_xticks(hs)
    ax_d.set_xticklabels([str(h) for h in hs])
    ax_d.set_ylim(0, 94)
    ax_d.set_xlabel(r"Observation horizon $D / \mu$")
    ax_d.set_ylabel("Networks suppressed by burstiness (%)")
    ax_d.set_title("Balanced 8-horizon crossover (66 nets)", loc="left", pad=5.0)
    ax_d.legend(loc="upper left", fontsize=5.6)
    ax_d.text(0.97, 0.06, "Single crossovers: 34:1\n1μ→200μ flips: 36:2\n(P = 5.4×10⁻⁹)", transform=ax_d.transAxes, ha="right", va="bottom", fontsize=5.5, color=PAL["dark"], bbox=dict(boxstyle="round,pad=0.22", facecolor="#F8FAFC", edgecolor="#CBD5E1", linewidth=0.5))
    add_panel_label(ax_d, "d", x=-0.18, y=1.08)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def make_fig_s20(data_dir: Path, out_path: Path) -> None:
    resid = pd.read_csv(data_dir / "atlas381_residual_mechanisms.csv")
    bench = pd.read_csv(data_dir / "atlas381_residual_cv_benchmark.csv")
    with open(data_dir / "atlas381_summary.json") as f:
        summ = json.load(f)

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 6.35))
    gs = gridspec.GridSpec(
        2, 2, figure=fig, width_ratios=[1.12, 1.0], height_ratios=[1.05, 1.0],
        wspace=0.52, hspace=0.40, left=0.095, right=0.975, top=0.935, bottom=0.09,
    )

    # ------------------------------------------------------------------
    # Panel a: Empirically Learned Structural Regime of Validity
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(gs[0, 0])
    clean_ax(ax_a, grid_axis="both")
    cut_u = summ["stage6_residuals_and_regime"]["learned_validity_boundary"]["learned_cutoffs_primary"]["U_over_N2_cutoff"]
    sat_sp = summ["stage6_residuals_and_regime"]["learned_validity_boundary"]["learned_cutoffs_primary"]["finite_sat_split_within_high_frontier"]
    log_u_cut = np.log10(cut_u)
    log_sat_cut = np.log10(sat_sp)

    x_u = resid["mech_ho_frontier_log"].to_numpy(float)
    y_s = resid["mech_finite_sat_log"].to_numpy(float)
    c_err = np.clip(resid["abs_eps_2hop"].to_numpy(float), 0.0, 1.0)
    sc = ax_a.scatter(x_u, y_s, c=c_err, cmap="magma_r", vmin=0.0, vmax=0.85, s=14, edgecolors="#1E293B", linewidths=0.22, alpha=0.90, zorder=3)
    ax_a.axvline(log_u_cut, color=PAL["blue"], linestyle="--", linewidth=1.25, zorder=4)
    ax_a.plot([log_u_cut, max(x_u) + 0.3], [log_sat_cut, log_sat_cut], color=PAL["red"], linestyle=":", linewidth=1.1, zorder=4)
    ax_a.axvspan(min(x_u) - 0.3, log_u_cut, color=PAL["green"], alpha=0.06, zorder=1)
    cb = fig.colorbar(sc, ax=ax_a, fraction=0.044, pad=0.02, shrink=0.84)
    cb.ax.tick_params(labelsize=5.6)
    cb.set_label(r"$|\varepsilon_{\mathrm{2hop}}|$", fontsize=6.2, labelpad=1.5)
    ax_a.set_xlim(min(x_u) - 0.25, max(x_u) + 0.25)
    ax_a.set_ylim(min(y_s) - 0.25, max(y_s) + 0.25)
    ax_a.text(-3.95, -0.35, "Regime I\nLocal 2-hop\nr = 0.936\nmed|ε| = 0.069\n48.8% cert.", fontsize=5.3, fontweight="bold", color=PAL["green"], va="top", ha="left", bbox=dict(boxstyle="round,pad=0.2", facecolor="white", edgecolor=PAL["green"], alpha=0.92, linewidth=0.55))
    ax_a.text(log_u_cut + 0.12, -0.05, "Regime II\nFinite-size\nr = 0.778", fontsize=5.1, fontweight="bold", color=PAL["red"], va="top", ha="left", bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor=PAL["red"], alpha=0.90, linewidth=0.5))
    ax_a.text(-3.95, -4.85, "Regime III (U/N₂ > 2.95, low N₂/N):\nDeep branching, r = 0.544", fontsize=5.0, fontweight="bold", color=PAL["purple"], va="bottom", ha="left", bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor=PAL["purple"], alpha=0.90, linewidth=0.5))
    ax_a.set_xlabel(r"Higher-order frontier $\log_{10}(U / N_2)$")
    ax_a.set_ylabel(r"Finite-size saturation $\log_{10}(N_2 / N)$")
    ax_a.set_title("Structural regime of validity (341 nets)", loc="left", pad=5.0)
    add_panel_label(ax_a, "a", x=-0.16, y=1.08)

    # ------------------------------------------------------------------
    # Panel b: Out-of-sample CV & LODO benchmark (M1-M7 + Sandwich Midpoint)
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(gs[0, 1])
    clean_ax(ax_b, grid_axis="x")
    cv_b = bench[bench["eval_scheme"] == "family_grouped_10x5_cv"].set_index("model")
    ld_b = bench[bench["eval_scheme"] == "leave_one_domain_out"].set_index("model")
    m_specs = [
        ("M1_size", "M1 Size"),
        ("M2_burstiness", "M2 Burst."),
        ("M3_structural_9", "M3 Struct. 9D"),
        ("M4_consensus_regions", "M4 Regions"),
        ("M5_exact_2hop_paramfree", "M5 2-hop*"),
        ("M5b_cap4_frozen_paramfree", "M5b Cap-4*"),
        ("M5c_sandwich_midpoint_paramfree", "M5c Midpt*"),
        ("M6_2hop_plus_mech_resid", "M6 2-hop+Res"),
        ("M7_dmp_paramfree", "M7 DMP*"),
    ]
    y_pos = np.arange(len(m_specs))
    h_bar = 0.36
    cv_r = [float(cv_b.loc[k, "famw_r"]) for k, _ in m_specs]
    cv_lo = [float(cv_b.loc[k, "famw_r"]) - float(cv_b.loc[k, "famw_r_ci_lo"]) for k, _ in m_specs]
    cv_hi = [float(cv_b.loc[k, "famw_r_ci_hi"]) - float(cv_b.loc[k, "famw_r"]) for k, _ in m_specs]
    ld_r = [float(ld_b.loc[k, "famw_r"]) for k, _ in m_specs]
    ax_b.barh(y_pos + h_bar / 2, cv_r, height=h_bar, xerr=[cv_lo, cv_hi], color=PAL["blue"], edgecolor="#1E293B", linewidth=0.4, error_kw=dict(lw=0.65, capsize=1.4, ecolor="#1E293B"), label="10×5-fold fam CV", zorder=3)
    ax_b.barh(y_pos - h_bar / 2, ld_r, height=h_bar, color=PAL["teal"], alpha=0.82, edgecolor="#1E293B", linewidth=0.4, label="LODO (10 dom.)", zorder=3)
    ax_b.set_yticks(y_pos)
    ax_b.set_yticklabels([lbl for _, lbl in m_specs], fontsize=5.8)
    ax_b.set_xlim(0, 1.15)
    ax_b.set_xlabel("Family-weighted Pearson r (95% CI)")
    ax_b.set_title("OOS benchmark (* = 0-param)", loc="left", pad=5.0)
    ax_b.legend(loc="lower right", fontsize=5.4, frameon=True, facecolor="white", framealpha=0.88, edgecolor="#E2E8F0")
    for i, rv in enumerate(cv_r):
        ax_b.text(min(1.13, rv + cv_hi[i] + 0.02), i + h_bar / 2, f"{rv:.2f}", va="center", ha="left", fontsize=5.2, fontweight="bold", color=PAL["dark"])
    add_panel_label(ax_b, "b", x=-0.30, y=1.08)

    # ------------------------------------------------------------------
    # Panel c: Freeze-and-Test Generalization Audit (4 zero-parameter methods!)
    # ------------------------------------------------------------------
    ax_c = fig.add_subplot(gs[1, 0])
    clean_ax(ax_c, grid_axis="y")
    ft = summ["stage8_independence_and_generalization"]["freeze_and_test_generalization"]
    strata = [
        ("legacy_benchmark_76", f"Legacy 76\n({ft['legacy_benchmark_76']['n_networks']}n/{ft['legacy_benchmark_76']['n_canonical_families']}f)"),
        ("new_obs_of_legacy_family", f"New obs.\nlegacy fam\n({ft['new_obs_of_legacy_family']['n_networks']}n/{ft['new_obs_of_legacy_family']['n_canonical_families']}f)"),
        ("brand_new_canonical_family", f"Brand-new\nfamilies\n({ft['brand_new_canonical_family']['n_networks']}n/{ft['brand_new_canonical_family']['n_canonical_families']}f)"),
    ]
    x_s = np.arange(len(strata))
    w_b = 0.19
    r_2h = [ft[k]["Exact_2hop"]["famw_r"] for k, _ in strata]
    r_c4 = [ft[k]["Cap4_frozen"]["famw_r"] for k, _ in strata]
    r_md = [ft[k]["Sandwich_mid_0param"]["famw_r"] for k, _ in strata]
    r_dm = [ft[k]["DMP_strict"]["famw_r"] for k, _ in strata]
    ax_c.bar(x_s - 1.5 * w_b, r_2h, width=w_b, color=PAL["orange"], edgecolor="#1E293B", linewidth=0.4, label="Exact 2-hop")
    ax_c.bar(x_s - 0.5 * w_b, r_c4, width=w_b, color=PAL["purple"], edgecolor="#1E293B", linewidth=0.4, label="Cap-4 (frozen)")
    ax_c.bar(x_s + 0.5 * w_b, r_md, width=w_b, color=PAL["teal"], edgecolor="#1E293B", linewidth=0.4, label="Sandwich mid.")
    ax_c.bar(x_s + 1.5 * w_b, r_dm, width=w_b, color=PAL["blue"], edgecolor="#1E293B", linewidth=0.4, label="DMP (strict)")
    for xi, vals in enumerate(zip(r_2h, r_c4, r_md, r_dm)):
        for off, v in zip((-1.5 * w_b, -0.5 * w_b, 0.5 * w_b, 1.5 * w_b), vals):
            ax_c.text(xi + off, v + 0.015, f"{v:.2f}", ha="center", va="bottom", fontsize=4.8, fontweight="bold")
    ax_c.set_xticks(x_s)
    ax_c.set_xticklabels([lbl for _, lbl in strata], fontsize=5.8)
    ax_c.set_ylim(0, 1.15)
    ax_c.set_ylabel("Family-weighted Pearson r")
    ax_c.set_title("Freeze-and-test generalization (unseen fam)", loc="left", pad=5.0)
    ax_c.legend(loc="lower left", fontsize=5.2, ncol=2, columnspacing=0.6, frameon=True, facecolor="white", framealpha=0.9, edgecolor="#E2E8F0")
    add_panel_label(ax_c, "c", x=-0.16, y=1.08)

    # ------------------------------------------------------------------
    # Panel d: Full-Atlas 5-Family Observation Robustness (Descriptors + Dynamics)
    # ------------------------------------------------------------------
    ax_d = fig.add_subplot(gs[1, 1])
    clean_ax(ax_d, grid_axis="y")
    ds_d = summ["stage7_observation_robustness"]["descriptor_stability_by_condition"]
    dy_d = summ["stage7_observation_robustness"]["dynamical_conclusion_robustness"]
    c_list = [
        ("op1_round_2mu", "Op1\nRound\n2μ"),
        ("op2_clip_2mu", "Op2\nClip\n2μ"),
        ("op3_union_2mu", "Op3\nUnion\n2μ"),
        ("thin_50pct", "Thin\n50%"),
        ("trunc_50pct", "Trunc\n50%"),
    ]
    x_c = np.arange(len(c_list))
    w_d = 0.19
    v_str = [ds_d[k]["struct_med_spline_size_adj"] for k, _ in c_list]
    v_tim = [ds_d[k]["timing_med_spline_size_adj"] for k, _ in c_list]
    v_sp = [dy_d[k].get("spreading_2hop_spearman_rho", 0.0) for k, _ in c_list]
    v_sgn = [dy_d[k].get("spreading_mc_sign_agree", 0.0) for k, _ in c_list]

    ax_d.bar(x_c - 1.5 * w_d, v_str, width=w_d, color=PAL["blue"], edgecolor="#1E293B", linewidth=0.4, label="Struct. (size-adj ρ)")
    ax_d.bar(x_c - 0.5 * w_d, v_tim, width=w_d, color=PAL["red"], edgecolor="#1E293B", linewidth=0.4, label="Timing (size-adj ρ)")
    ax_d.bar(x_c + 0.5 * w_d, v_sp, width=w_d, color=PAL["green"], edgecolor="#1E293B", linewidth=0.4, label="2-hop Δ pres. (ρ)")
    ax_d.bar(x_c + 1.5 * w_d, v_sgn, width=w_d, color=PAL["orange"], edgecolor="#1E293B", linewidth=0.4, label="MC sign agree")
    ax_d.text(2 + 1.15 * w_d, 0.05, "0/235\ndyn.", ha="center", va="bottom", fontsize=4.6, color=PAL["slate"], style="italic")
    ax_d.set_xticks(x_c)
    ax_d.set_xticklabels([lbl for _, lbl in c_list], fontsize=5.7)
    ax_d.set_ylim(0, 1.24)
    ax_d.set_ylabel("Stability / agreement (ρ or frac)")
    ax_d.set_title("5-family observation robustness", loc="left", pad=5.0)
    ax_d.legend(loc="upper center", ncol=2, fontsize=5.1, columnspacing=0.6)
    add_panel_label(ax_d, "d", x=-0.18, y=1.08)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate Supplementary Figs. S19-S20 for Atlas-381.")
    parser.add_argument("--latex-fig-dir", type=Path, default=None, help="Optional copy target for tn-atlas-latex/figures")
    args = parser.parse_args()

    data_dir = REPO_ROOT / "data"
    fig_dir = REPO_ROOT / "figures"
    f19 = fig_dir / "figS19_atlas381_spreading_crossovers.pdf"
    f20 = fig_dir / "figS20_atlas381_residuals_regime_robustness.pdf"
    make_fig_s19(data_dir, f19)
    make_fig_s20(data_dir, f20)
    print(f"Generated {f19.name} ({f19.stat().st_size // 1024} KB) and {f20.name} ({f20.stat().st_size // 1024} KB)")
    if args.latex_fig_dir:
        args.latex_fig_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(f19, args.latex_fig_dir / f19.name)
        shutil.copy2(f20, args.latex_fig_dir / f20.name)
        print(f"Copied Figs. S19-S20 to {args.latex_fig_dir}")


if __name__ == "__main__":
    main()
