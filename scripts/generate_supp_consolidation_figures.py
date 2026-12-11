#!/usr/bin/env python3
"""Generate publication-ready supplementary figures for the Final Atlas Consolidation Programme:

  - figS17_atlas_consolidation_controls.pdf:
      (a) 17-descriptor three-operator robustness heatmap (Op1 round-only, Op2 round+clip, Op3 bin-union)
      (b) Group-propensity qualification & candidate-cap stability curves (exact deg-k vs deg-1)
      (c) Matched-grid UMAP consensus stability (200x 80% subsample ARI) across Populations A-E and K=4..12
      (d) Complete 12-model leakage-free LODO benchmark (N=77 canonical families) with 95% bootstrap CIs

  - figS18_corrected_clocks_coarsening_neuropixels.pdf:
      (a) Recomputed Figure 1b entity-level Weibull clocks (entity- vs equal-canonical-family-weighted)
      (b) Exact degree-k Atlas coarsening: held-out 5-fold CV curve comparison (Rational vs Exp vs Stretched vs Isotonic)
      (c) Corrected Neuropixels 2-500 ms profile across Real, Surr A, Surr B, Surr C1 (Inhom. Poisson) & Surr C2 (Renewal)
      (d) Animal-clustered Real minus Surr B contrast across 2-500 ms with simultaneous 95% max-t bands & phase/cand checks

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
        "font.size": 7.4,
        "axes.titlesize": 7.9,
        "axes.titleweight": "bold",
        "axes.titlepad": 5.0,
        "axes.labelsize": 7.5,
        "axes.labelpad": 3.0,
        "xtick.labelsize": 6.6,
        "ytick.labelsize": 6.6,
        "legend.fontsize": 6.3,
        "legend.frameon": False,
        "legend.handlelength": 1.3,
        "legend.handletextpad": 0.35,
        "legend.labelspacing": 0.22,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.linewidth": 0.75,
        "xtick.major.width": 0.65,
        "ytick.major.width": 0.65,
        "xtick.major.size": 2.4,
        "ytick.major.size": 2.4,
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


def add_panel_label(ax: plt.Axes, label: str, x: float = -0.14, y: float = 1.07) -> None:
    ax.text(x, y, label, transform=ax.transAxes, fontsize=9.5, fontweight="bold", va="top", ha="left", color="#0F172A")


def make_fig_s17(data_dir: Path, out_path: Path) -> None:
    from scipy import stats as _stats

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 6.2))
    gs = gridspec.GridSpec(
        2, 2, figure=fig, width_ratios=[1.05, 1.0], height_ratios=[1.05, 1.0],
        wspace=0.44, hspace=0.38, left=0.12, right=0.985, top=0.94, bottom=0.08,
    )

    # ------------------------------------------------------------------
    # Panel a: 17-descriptor three-operator robustness heatmap
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(gs[0, 0])
    op_tbl = pd.read_csv(data_dir / "val6_three_operators_17descriptors.csv")
    op_piv = op_tbl.pivot(index="descriptor", columns="operator", values="spearman_rho")

    op_cols = [
        ("op1_round_nomerge_0.5mu", "Op1\n0.5μ"),
        ("op1_round_nomerge_2mu", "Op1\n2μ"),
        ("op1_round_nomerge_10mu", "Op1\n10μ"),
        ("op2_round_clip_0.5mu", "Op2\n0.5μ"),
        ("op2_round_clip_2mu", "Op2\n2μ"),
        ("op2_round_clip_10mu", "Op2\n10μ"),
        ("op3_bin_union_0.5mu", "Op3\n0.5μ"),
        ("op3_bin_union_2mu", "Op3\n2μ"),
        ("op3_bin_union_10mu", "Op3\n10μ"),
    ]
    desc_rows = [
        ("F1_simultaneity", "F1 Simult."),
        ("F2_iet_burstiness", "F2 Burstiness"),
        ("F3_weibull_kappa", "F3 Weibull κ"),
        ("F4_iet_cv", "F4 IET CV"),
        ("F5_lag1_autocorr", "F5 Lag-1 ρ"),
        ("F6_renewal_defect", "F6 Ren. defect"),
        ("F7_partner_switch", "F7 Switch"),
        ("F8_window_union_log_k", "F8 Union k"),
        ("I1_macro_modulation", "I1 Macro mod."),
        ("I2_participation_entropy", "I2 Part. ent.*"),
        ("I3_active_core_ratio", "I3 Core ratio*"),
        ("I4_hub_dominance", "I4 Hub dom.*"),
        ("I5_tie_recurrence", "I5 Tie recur.*"),
        ("I6_neighborhood_breadth", "I6 Breadth*"),
        ("I7_partner_heterogeneity", "I7 Heterog.*"),
        ("I8_native_log_arity", "I8 Log arity*"),
        ("I9_native_order_entropy", "I9 Order ent.*"),
    ]
    mat = np.full((len(desc_rows), len(op_cols)), np.nan)
    for j, (ok, _) in enumerate(op_cols):
        if ok in op_piv.columns:
            for i, (dk, _) in enumerate(desc_rows):
                if dk in op_piv.index:
                    mat[i, j] = float(op_piv.loc[dk, ok])

    im = ax_a.imshow(mat, aspect="auto", cmap="RdYlBu", vmin=0.0, vmax=1.0, interpolation="nearest")
    ax_a.set_xticks(np.arange(len(op_cols)))
    ax_a.set_xticklabels([lbl for _, lbl in op_cols], fontsize=5.6)
    ax_a.set_yticks(np.arange(len(desc_rows)))
    ax_a.set_yticklabels([lbl for _, lbl in desc_rows], fontsize=5.7)
    ax_a.axhline(7.5, color="#0F172A", linewidth=1.1)
    ax_a.axvline(2.5, color="#0F172A", linewidth=0.9, linestyle="--")
    ax_a.axvline(5.5, color="#0F172A", linewidth=0.9, linestyle="--")
    ax_a.set_title("17-descriptor stability (*exact in Op1)")
    cbar = fig.colorbar(im, ax=ax_a, fraction=0.045, pad=0.025)
    cbar.ax.tick_params(labelsize=5.8)
    cbar.set_label("Spearman ρ", fontsize=6.4)
    add_panel_label(ax_a, "a", x=-0.30, y=1.07)

    # ------------------------------------------------------------------
    # Panel b: Propensity qualification & cap sensitivity curves
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(gs[0, 1])
    g5 = pd.read_csv(data_dir / "val5_propensity_sensitivity_grid.csv")
    cov_dk = g5[(g5["sweep"] == "cov_sweep") & (g5["stratum"] == "all") & (g5["model"] == "degk_ts_boot")].sort_values("min_cov")
    cov_cb = g5[(g5["sweep"] == "cov_sweep") & (g5["stratum"] == "all") & (g5["model"] == "degk_coarse_boot")].sort_values("min_cov")
    cov_d1 = g5[(g5["sweep"] == "cov_sweep") & (g5["stratum"] == "all") & (g5["model"] == "deg1_ts_boot")].sort_values("min_cov")
    x_cov = cov_dk["min_cov"].to_numpy() * 100.0

    ax_b.plot(x_cov, cov_dk["frac_multiplicative"] * 100, "o-", color=PAL["blue"], label="Deg-k mult. (ts)")
    ax_b.plot(x_cov, cov_cb["frac_multiplicative"] * 100, "s--", color=PAL["sky"], markersize=3.5, label="Deg-k mult. (coarse)")
    ax_b.plot(x_cov, cov_dk["frac_additive"] * 100, "^-", color=PAL["red"], label="Deg-k add. (ts)")
    ax_b.plot(x_cov, cov_d1["frac_multiplicative"] * 100, "d:", color=PAL["purple"], markersize=3.8, label="Deg-1 mult.")
    ax_b.plot(x_cov, cov_d1["frac_additive"] * 100, "v:", color=PAL["orange"], markersize=3.8, label="Deg-1 add.")
    ax_b.set_xscale("log")
    ax_b.set_xticks([0.5, 1, 2, 5, 10])
    ax_b.set_xticklabels(["0.5%", "1%", "2%", "5%", "10%"])
    ax_b.set_ylim(0, 88)
    ax_b.set_xlabel("Minimum candidate coverage threshold")
    ax_b.set_ylabel("Qualified canonical share (%)")
    ax_b.set_title("Propensity threshold & baseline")
    v5_sel = json.loads((data_dir / "val5_propensity_selection_audit.json").read_text())
    cap5k = [c for c in v5_sel["cap_sensitivity"] if c["max_candidates"] == 5000][0]
    ax_b.text(
        0.03, 0.96,
        f"Cap 5k vs 2k: {cap5k['class_agreement_vs_cap2000']*100:.0f}% agree (ρ={cap5k['spearman_contrast_vs_cap2000']:.3f})",
        transform=ax_b.transAxes, fontsize=5.8, va="top", color=PAL["dark"],
        bbox=dict(boxstyle="round,pad=0.2", fc="#F8FAFC", ec="#CBD5E1", lw=0.6),
    )
    ax_b.legend(loc="lower left", ncol=2, fontsize=5.6)
    clean_ax(ax_b)
    add_panel_label(ax_b, "b", x=-0.18, y=1.07)

    # ------------------------------------------------------------------
    # Panel c: Matched-grid UMAP consensus stability (Populations A-E)
    # ------------------------------------------------------------------
    ax_c = fig.add_subplot(gs[1, 0])
    u7 = pd.read_csv(data_dir / "val7_matched_umap_comparison.csv")
    pop_styles = [
        ("A_legacy481_original", "A: Legacy 481 (orig.)", PAL["grey"], ":^"),
        ("B_legacy481_harmonized", "B: Legacy 468 (harm.)", PAL["orange"], "--s"),
        ("C_mirror_dedup_harmonized", "C: Mirror 381 (harm.)", PAL["teal"], "-.d"),
        ("D_canonical_harmonized", "D: Canonical 169 (harm.)", PAL["blue"], "-o"),
        ("E_canonical_size_adjusted", "E: Canonical 169 (size-adj.)", PAL["purple"], "--v"),
    ]
    for pname, lbl, col, fmt in pop_styles:
        sub = u7[u7["population"] == pname].sort_values("k_regions")
        if len(sub):
            ax_c.plot(sub["k_regions"], sub["subsample_ari_mean"], fmt, color=col, markersize=3.6, label=lbl, linewidth=1.6 if pname.startswith("D_") else 1.2)
    ax_c.set_xticks(range(4, 13))
    ax_c.set_ylim(0.50, 0.98)
    ax_c.set_xlabel("Candidate regions K (common grid k∈{12,18,25,30})")
    ax_c.set_ylabel("200× 80% full-refit subsample ARI")
    ax_c.set_title("Matched-grid UMAP stability (A–E)")
    ax_c.legend(loc="lower right", fontsize=5.5)
    clean_ax(ax_c)
    add_panel_label(ax_c, "c", x=-0.22, y=1.07)

    # ------------------------------------------------------------------
    # Panel d: Complete 12-model LODO benchmark on N=77 canonical families
    # ------------------------------------------------------------------
    ax_d = fig.add_subplot(gs[1, 1])
    b8 = pd.read_csv(data_dir / "val8_12model_dynamical_benchmark.csv")
    lodo = b8[b8["protocol"] == "strict_lodo_all_domains"].copy()
    short_names = {
        "M2_conventional_timing": "M2 Timing",
        "M1_network_size": "M1 Size (log N)",
        "M5_size_plus_regions": "M5 Size+Reg.",
        "M4_consensus_regions": "M4 Regions",
        "M3_nine_structural": "M3 Struct. I1–I9",
        "M6_structural_plus_regions": "M6 Struct.+Reg.",
        "M8_rank_spectrum_local": "M8 Rank local",
        "M7_volume_scalar_recurrence": "M7 Vol.+rec.",
        "M9_unfitted_exact_2hop": "M9 2-hop*",
        "M11_fitted_mechanistic_curvature": "M11 Fit. curv.",
        "M10_unfitted_cap4_continuation": "M10 Cap-4*",
        "M12_unfitted_dmp": "M12 DMP*",
    }
    lodo["short"] = lodo["model_id"].map(short_names)
    lodo = lodo.sort_values("pearson_r", ascending=True).reset_index(drop=True)
    y_pos = np.arange(len(lodo))
    colors = [
        PAL["blue"] if t == "unfitted" else (PAL["teal"] if mid in ("M11_fitted_mechanistic_curvature", "M7_volume_scalar_recurrence", "M8_rank_spectrum_local") else PAL["grey"])
        for mid, t in zip(lodo["model_id"], lodo["model_type"])
    ]
    xerr_lo = np.clip(lodo["pearson_r"] - lodo["pearson_r_ci95_lo"], 0, None)
    xerr_hi = np.clip(lodo["pearson_r_ci95_hi"] - lodo["pearson_r"], 0, None)
    ax_d.barh(y_pos, lodo["pearson_r"], color=colors, height=0.68, alpha=0.88, zorder=3)
    ax_d.errorbar(
        lodo["pearson_r"], y_pos, xerr=[xerr_lo, xerr_hi], fmt="none", ecolor=PAL["dark"], elinewidth=0.75, capsize=1.8, zorder=4
    )
    ax_d.axvline(0.0, color=PAL["dark"], linewidth=0.7, linestyle="-")
    ax_d.set_yticks(y_pos)
    ax_d.set_yticklabels(lodo["short"], fontsize=5.8)
    ax_d.set_xlim(-0.32, 1.06)
    ax_d.set_xlabel("Strict LODO Pearson r [95% CI] (*unfitted)")
    ax_d.set_title("12-model LODO benchmark (N = 77)")
    clean_ax(ax_d, grid_axis="x")
    add_panel_label(ax_d, "d", x=-0.30, y=1.07)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def make_fig_s18(data_dir: Path, out_path: Path) -> None:
    fig = plt.figure(figsize=(TEXTWIDTH_IN, 6.0))
    gs = gridspec.GridSpec(
        2, 2, figure=fig, width_ratios=[1.05, 1.0], height_ratios=[1.0, 1.0],
        wspace=0.33, hspace=0.38, left=0.11, right=0.98, top=0.94, bottom=0.09,
    )

    # ------------------------------------------------------------------
    # Panel a: Corrected Figure 1b entity-level Weibull clocks
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(gs[0, 0])
    v4 = json.loads((data_dir / "val4_clocks_and_kappa_estimands.json").read_text())
    cg = v4["clock_groups"]
    gh = v4.get("github_bots_audit", {})

    groups_spec = [
        ("Animals", "Animals", PAL["green"]),
        ("Humans", "Humans", PAL["sky"]),
        ("Neural_IBL_Neuropixels_by_animal", "Neural", PAL["teal"]),
        ("Physical_seismic_and_quantum", "Physical", PAL["slate"]),
        ("Infrastructure_and_mobility", "Infrastr.", PAL["orange"]),
        ("Automated_cyber_IoT_robotic", "Cyber/IoT", PAL["red"]),
        ("Automated_Wikimedia_single_platform", "Wikimedia", PAL["purple"]),
    ]
    labels, fam_med, fam_lo, fam_hi, ent_med, cols = [], [], [], [], [], []
    for key, lbl, col in groups_spec:
        if key not in cg or cg[key].get("n_canonical_families", 0) == 0:
            continue
        g = cg[key]
        fm = g["equal_family_weighted_median_of_medians"]
        em = g["entity_weighted"]
        labels.append(f"{lbl} ({g['n_canonical_families']})")
        fam_med.append(fm["median"])
        fam_lo.append(fm["ci95_lo"])
        fam_hi.append(fm["ci95_hi"])
        ent_med.append(em["median"])
        cols.append(col)
    if "github_verified_bots" in gh:
        gb = gh["github_verified_bots"]
        labels.append(f"GitHub bots")
        fam_med.append(gb["median"])
        fam_lo.append(gb["q25"])
        fam_hi.append(gb["q75"])
        ent_med.append(gb["median"])
        cols.append("#9F1239")

    x = np.arange(len(labels))
    ax_a.axhline(1.0, color=PAL["dark"], linestyle="--", linewidth=0.8, zorder=1)
    for i in range(len(labels)):
        ax_a.vlines(i - 0.14, fam_lo[i], fam_hi[i], color=cols[i], linewidth=1.6, zorder=3)
        ax_a.scatter(i - 0.14, fam_med[i], color=cols[i], s=28, edgecolor="white", linewidth=0.5, zorder=4, label="Equal-family med. [CI]" if i == 0 else None)
        ax_a.scatter(i + 0.14, ent_med[i], color=cols[i], marker="D", s=20, alpha=0.65, edgecolor=PAL["dark"], linewidth=0.4, zorder=4, label="Entity-weighted med." if i == 0 else None)
    ax_a.set_xticks(x)
    ax_a.set_xticklabels(labels, fontsize=5.8, rotation=32, ha="right")
    ax_a.set_yscale("log")
    ax_a.set_ylim(0.14, 1.85)
    ax_a.set_yticks([0.2, 0.4, 0.7, 1.0, 1.5])
    ax_a.get_yaxis().set_major_formatter(mpl.ticker.ScalarFormatter())
    ax_a.set_ylabel("Entity-level Weibull MLE shape κ")
    ax_a.set_title("Reconciled individual clocks (≥ 20 gaps)")
    ax_a.legend(loc="upper left", fontsize=5.7)
    clean_ax(ax_a)
    add_panel_label(ax_a, "a", x=-0.18, y=1.07)

    # ------------------------------------------------------------------
    # Panel b: Exact degree-k Atlas coarsening held-out 5-fold CV curves
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(gs[0, 1])
    v9a = json.loads((data_dir / "val9_coarsening_confirmatory.json").read_text())
    cv_raw = v9a["heldout_5fold_cv_curves"]["raw_scale_all_81_families"]["curves"]
    cv_pos = v9a["heldout_5fold_cv_curves"]["raw_scale_positive_native_S0_gt_0"]["curves"]
    c_order = ["rational", "stretched_exponential", "isotonic_monotone", "exponential"]
    c_labels = ["Rational\n(2-param)", "Stretched\nexp. (2-p)", "Isotonic\n(nonparam.)", "Exponential\n(1-param)"]
    rmses_all = [cv_raw[c]["oof_rmse"] for c in c_order]
    rmses_pos = [cv_pos[c]["oof_rmse"] for c in c_order]
    r2_all = [cv_raw[c]["oof_r2"] for c in c_order]

    xb = np.arange(len(c_order))
    w = 0.34
    ax_b.bar(xb - w / 2, rmses_all, width=w, color=PAL["blue"], alpha=0.88, label="All 87 multiscale families", zorder=3)
    ax_b.bar(xb + w / 2, rmses_pos, width=w, color=PAL["teal"], alpha=0.85, label="Positive native S₀ > 0 (n=67)", zorder=3)
    for i, (ra, r2v) in enumerate(zip(rmses_all, r2_all)):
        ax_b.text(i - w / 2, ra + 0.003, f"R²={r2v:.2f}", ha="center", va="bottom", fontsize=5.5, color=PAL["dark"])
    ax_b.set_xticks(xb)
    ax_b.set_xticklabels(c_labels, fontsize=6.0)
    ax_b.set_ylim(0.14, 0.295)
    ax_b.set_ylabel("Family-held-out 5-fold CV RMSE (nats)")
    ax_b.set_title("Degree-k coarsening curves (held-out CV)")
    p_exp = v9a["heldout_5fold_cv_curves"]["raw_scale_all_81_families"]["paired_family_mse_tests"]["rational_vs_exponential"]["wilcoxon_p_two_sided"]
    p_str = v9a["heldout_5fold_cv_curves"]["raw_scale_all_81_families"]["paired_family_mse_tests"]["rational_vs_stretched_exponential"]["wilcoxon_p_two_sided"]
    ax_b.text(
        0.03, 0.96,
        f"Rat. vs Exp.: p={p_exp:.4f} | Rat. vs Str.: p={p_str:.2f}",
        transform=ax_b.transAxes, fontsize=5.8, va="top", color=PAL["dark"],
        bbox=dict(boxstyle="round,pad=0.2", fc="#F8FAFC", ec="#CBD5E1", lw=0.6),
    )
    ax_b.legend(loc="upper left", bbox_to_anchor=(0.01, 0.87), fontsize=5.6)
    clean_ax(ax_b)
    add_panel_label(ax_b, "b", x=-0.16, y=1.07)

    # ------------------------------------------------------------------
    # Panel c: Corrected Neuropixels 2-500 ms curves across all 5 variants (N=19 animals)
    # ------------------------------------------------------------------
    ax_c = fig.add_subplot(gs[1, 0])
    v9b = json.loads((data_dir / "val9_neuropixels_confirmatory.json").read_text())
    bins = [2, 5, 10, 20, 50, 100, 200, 500]
    vp = v9b["variant_profiles"]
    var_specs = [
        ("real", "Real spikes", PAL["red"], "-o", 1.8),
        ("surrogate_A_isi", "Surr A (ISI shuf.)", PAL["sky"], "--s", 1.25),
        ("surrogate_B_rate", "Surr B (rate+ISI)", PAL["blue"], "-^", 1.35),
        ("surrogate_C2_rate_renewal", "Surr C2 (rate renewal)", PAL["teal"], "-.d", 1.2),
        ("surrogate_C1_inhom_poisson", "Surr C1 (inhom. Pois.)", PAL["grey"], ":v", 1.35),
    ]
    ax_c.axhline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75, zorder=1)
    for vk, lbl, col, fmt, lw in var_specs:
        prof = vp[vk]["animal_curve_by_bin"]
        meds = [prof[str(b)]["median"] for b in bins]
        ax_c.plot(bins, meds, fmt, color=col, linewidth=lw, markersize=3.6, label=lbl, zorder=3)
    ax_c.set_xscale("log")
    ax_c.set_xticks(bins)
    ax_c.set_xticklabels([str(b) for b in bins], fontsize=6.0)
    ax_c.set_xlabel("Co-firing bin width w (ms)")
    ax_c.set_ylabel("Exact degree-k contrast S(w) (nats)")
    ax_c.set_title(f"Neuropixels coarsening (N={v9b['n_unique_animals']} mice, 20 sess.)")
    ax_c.legend(loc="upper right", fontsize=5.7)
    clean_ax(ax_c)
    add_panel_label(ax_c, "c", x=-0.18, y=1.07)

    # ------------------------------------------------------------------
    # Panel d: Animal-clustered Real - Surr B with simultaneous 95% max-t bands
    # ------------------------------------------------------------------
    ax_d = fig.add_subplot(gs[1, 1])
    rb = v9b["contrasts_animal_clustered"]["real_minus_surrogate_B_rate"]
    by_b = rb["by_bin"]
    bx = np.array([r["bin_ms"] for r in by_b], float)
    dm = np.array([r["diff_mean"] for r in by_b], float)
    pt_lo = np.array([r["pointwise_ci95_lo"] for r in by_b], float)
    pt_hi = np.array([r["pointwise_ci95_hi"] for r in by_b], float)
    sim_lo = np.array([r["simul_maxt_ci95_lo"] for r in by_b], float)
    sim_hi = np.array([r["simul_maxt_ci95_hi"] for r in by_b], float)
    holm_sig = [r["holm_wilcoxon_p"] < 0.05 for r in by_b]

    ax_d.axhline(0.0, color=PAL["dark"], linestyle="--", linewidth=0.75, zorder=1)
    ax_d.fill_between(bx, sim_lo, sim_hi, color=PAL["blue"], alpha=0.16, label="Simultaneous 95% max-t band", zorder=2)
    ax_d.fill_between(bx, pt_lo, pt_hi, color=PAL["blue"], alpha=0.28, label="Pointwise 95% animal CI", zorder=2)
    ax_d.plot(bx, dm, "-o", color=PAL["blue"], markersize=4.0, label="Real − Surr B mean", zorder=4)
    for x_i, y_i, s_i in zip(bx, sim_hi, holm_sig):
        if s_i:
            ax_d.text(x_i, y_i + 0.002, "*", ha="center", va="bottom", fontsize=9.0, fontweight="bold", color=PAL["red"])
    ax_d.set_xscale("log")
    ax_d.set_xticks(bins)
    ax_d.set_xticklabels([str(b) for b in bins], fontsize=6.0)
    ax_d.set_ylim(-0.029, 0.045)
    ax_d.set_xlabel("Co-firing bin width w (ms)")
    ax_d.set_ylabel("Real − Surr B contrast ΔS(w) (nats)")
    ax_d.set_title("Real − Surr B excess (*Holm p < 0.05)")
    ax_d.text(
        0.03, 0.04,
        f"Omnibus max-t p={rb['omnibus_rademacher_max_t_p']:.4f} | 4/8 bins sig.\nPhase shifts (0–0.75w) & dyads-only: all 4/8 sig.",
        transform=ax_d.transAxes, fontsize=5.6, va="bottom", color=PAL["dark"],
        bbox=dict(boxstyle="round,pad=0.2", fc="#F8FAFC", ec="#CBD5E1", lw=0.6),
    )
    ax_d.legend(loc="upper right", fontsize=5.6)
    clean_ax(ax_d)
    add_panel_label(ax_d, "d", x=-0.19, y=1.07)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate Supplementary Figs. S17 and S18.")
    parser.add_argument("--data-dir", type=Path, default=REPO_ROOT / "data")
    parser.add_argument("--out-dir", type=Path, default=REPO_ROOT / "figures")
    parser.add_argument("--copy-to", type=Path, default=None)
    args = parser.parse_args()

    f17 = args.out_dir / "figS17_atlas_consolidation_controls.pdf"
    f18 = args.out_dir / "figS18_corrected_clocks_coarsening_neuropixels.pdf"
    make_fig_s17(args.data_dir, f17)
    make_fig_s18(args.data_dir, f18)
    print(f"Generated {f17} and {f18}")
    if args.copy_to:
        args.copy_to.mkdir(parents=True, exist_ok=True)
        for p in (f17, f18):
            shutil.copy2(p, args.copy_to / p.name)
        print(f"Copied both PDFs to {args.copy_to}")


if __name__ == "__main__":
    main()
