#!/usr/bin/env python3
"""Generate publication-ready 170 mm Nature-style vector supplementary figures
for the Figures 4 & 5 Strengthening Experimental Programme (Part N):

  - figures/figS21_bio_curvature_and_reinforcement.pdf
  - figures/figS22_ibl_surrogates_and_optogenetics.pdf
  - figures/figS23_certified_control_reversal_gossipsub.pdf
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
DATA_DIR = REPO_ROOT / "data"
FIG_DIR = REPO_ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
TEXTWIDTH_IN = 6.693  # 170 mm Nature double-column width

mpl.rcParams.update(
    {
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica", "sans-serif"],
        "font.size": 6.9,
        "axes.titlesize": 7.3,
        "axes.titleweight": "bold",
        "axes.titlepad": 4.2,
        "axes.labelsize": 7.0,
        "axes.labelpad": 2.4,
        "xtick.labelsize": 6.1,
        "ytick.labelsize": 6.1,
        "legend.fontsize": 5.6,
        "legend.frameon": False,
        "legend.handlelength": 1.3,
        "legend.handletextpad": 0.35,
        "legend.labelspacing": 0.22,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.linewidth": 0.72,
        "xtick.major.width": 0.62,
        "ytick.major.width": 0.62,
        "xtick.major.size": 2.2,
        "ytick.major.size": 2.2,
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


def panel_lbl(ax: plt.Axes, lbl: str) -> None:
    ax.text(
        -0.15, 1.09, lbl, transform=ax.transAxes,
        fontsize=8.6, fontweight="bold", va="top", ha="left", color="#0F172A",
    )


def make_fig_s21(out_path: Path) -> None:
    """Fig S21: Independent biological response learning (Exps 1-3)."""
    e1_j = json.loads((DATA_DIR / "fig45_exp1_ant_response_learning.json").read_text())
    e1_c = pd.read_csv(DATA_DIR / "fig45_exp1_ant_response_learning.csv")
    e2_j = json.loads((DATA_DIR / "fig45_exp2_trophallaxis.json").read_text())
    e2_c = pd.read_csv(DATA_DIR / "fig45_exp2_trophallaxis.csv")
    e3_j = json.loads((DATA_DIR / "fig45_exp3_bird_reinforcement.json").read_text())
    e3_c = pd.read_csv(DATA_DIR / "fig45_exp3_bird_reinforcement.csv")
    ant_raw = pd.read_csv(DATA_DIR / "stroeymeyt2018_ant_level_qpcr.csv")

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.45))
    gs = gridspec.GridSpec(2, 2, figure=fig, wspace=0.32, hspace=0.39, left=0.085, right=0.985, top=0.94, bottom=0.09)

    # --- Panel a: Exp 1 — Independently learned ant curvature (Unconstrained I-spline vs Exp Sat & Linear) ---
    ax = fig.add_subplot(gs[0, 0])
    clean_ax(ax)
    panel_lbl(ax, "a")
    # Empirical binned detection rates on c_seed <= 60
    bins = [0, 1, 3, 6, 10, 16, 24, 35, 50, 65]
    bx, by, bse = [], [], []
    for lo, hi in zip(bins[:-1], bins[1:]):
        sub = ant_raw[(ant_raw["c_seed"] >= lo) & (ant_raw["c_seed"] < hi)]["detected"].to_numpy()
        if len(sub) >= 10:
            bx.append(0.5 * (lo + hi))
            p = float(sub.mean())
            by.append(p)
            bse.append(1.96 * np.sqrt(p * (1.0 - p) / len(sub)))
    ax.errorbar(bx, by, yerr=bse, fmt="o", ms=3.5, color=PAL["dark"], elinewidth=0.8, capsize=1.5, label="Observed qPCR bins (95% CI)", zorder=5)
    c_x = e1_c["c"].to_numpy()
    ax.fill_between(c_x, e1_c["psi_unconstrained_lo95"], e1_c["psi_unconstrained_hi95"], color=PAL["blue"], alpha=0.18, zorder=2)
    ax.plot(c_x, e1_c["psi_unconstrained"], color=PAL["blue"], lw=1.6, label="Unconstrained monotone spline", zorder=4)
    ax.plot(c_x, e1_c["psi_exp_saturation"], color=PAL["green"], lw=1.2, ls="--", label="Exp. saturation (single-hit)", zorder=3)
    # Linear fit reference on c <= 60
    sub60 = ant_raw[ant_raw["c_seed"] <= 60]
    sl_l, ic_l = np.polyfit(sub60["c_seed"], sub60["detected"], 1)
    ax.plot(c_x, np.clip(ic_l + sl_l * c_x, 0, 1), color=PAL["red"], lw=1.0, ls=":", label="Linear exposure", zorder=2)
    cb = e1_j["inferred_curvature_bootstrap"]
    al_lin = e1_j["continuous_qpcr_and_tobit_controls"]["above_lod_continuous_linear_load"]
    tb_lrt = e1_j["continuous_qpcr_and_tobit_controls"]["tobit_lrt_vs_linear"]["exp_sat_chi2"]
    ax.text(
        0.97, 0.06,
        f"High/low slope = {cb['slope_ratio_high20_50_vs_low0_10']:.2f} (100% < 1)\n"
        f"Tobit LOD LRT $\\chi^2$ = {tb_lrt:.0f}\n"
        f"Above-LOD load $\\hat\\gamma$ = {al_lin['gamma_hat']:.2f} ({100*al_lin['frac_boot_concave_gamma_lt_1']:.0f}% < 1)",
        transform=ax.transAxes, ha="right", va="bottom", fontsize=5.3,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#CBD5E1", lw=0.6),
    )
    ax.set_xlim(-1, 61)
    ax.set_ylim(0.0, 1.03)
    ax.set_xlabel("Inoculated-seed contact count $c$")
    ax.set_ylabel("Fungal detection prob. $\\Psi(c)$")
    ax.set_title("Ant pathogen curvature (22 colonies, Exp. 1)", fontsize=6.9)
    ax.legend(loc="lower right", bbox_to_anchor=(0.98, 0.34), fontsize=5.2)

    # --- Panel b: Exp 1 — LOCO & Bidirectional Cross-Cohort Colony R^2 ---
    ax = fig.add_subplot(gs[0, 1])
    clean_ax(ax, grid_axis="x")
    panel_lbl(ax, "b")
    m_specs = [
        ("linear_logit", "Linear logit"),
        ("isotonic_pava", "Isotonic PAVA"),
        ("monotone_concave_spline", "Concave spline"),
        ("unconstrained_monotone_spline", "Free spline"),
        ("exp_saturation", "Exp. saturation"),
        ("exposure_tie_level", "Tie-level sat."),
        ("exposure_duration_combined", "Duration comb."),
    ]
    y_pos = np.arange(len(m_specs))
    h = 0.25
    r2_loco = [e1_j["loco_22fold"][m]["col_r2_oos"] for m, _ in m_specs]
    r2_ma = [e1_j["cross_cohort_freeze"][m]["main_experiment_to_age_experiment"]["col_r2_oos"] for m, _ in m_specs]
    r2_am = [e1_j["cross_cohort_freeze"][m]["age_experiment_to_main_experiment"]["col_r2_oos"] for m, _ in m_specs]
    ax.barh(y_pos + h, r2_loco, height=h, color=PAL["blue"], label="22-fold LOCO")
    ax.barh(y_pos, r2_ma, height=h, color=PAL["green"], label="Main $\\to$ Age (frozen)")
    ax.barh(y_pos - h, r2_am, height=h, color=PAL["orange"], label="Age $\\to$ Main (frozen)")
    ax.axvline(0.0, color=PAL["dark"], lw=0.7)
    ax.set_yticks(y_pos)
    ax.set_yticklabels([lbl for _, lbl in m_specs], fontsize=5.8)
    ax.set_xlim(-0.24, 0.72)
    ax.set_xlabel("Out-of-sample colony prevalence $R^2_{\\mathrm{OOS}}$")
    ax.set_title("Cross-cohort & LOCO generalization (Exp. 1)")
    ax.legend(loc="lower right", fontsize=5.3)

    # --- Panel c: Exp 2 — Greenwald 2018 Ant Trophallaxis Satiation Breakdown ---
    ax = fig.add_subplot(gs[1, 0])
    clean_ax(ax)
    panel_lbl(ax, "c")
    sx = e2_c["satiation_mid"].to_numpy()
    ax.plot(sx, e2_c["obs_mean_delta_q"], "o-", color=PAL["dark"], lw=1.6, ms=4.2, label="Observed $\\langle\\Delta Q\\rangle$", zorder=5)
    ax.plot(sx, e2_c["pred_signed_fixed_constant"], "s--", color=PAL["red"], lw=1.2, ms=3.4, label="Fixed-rate (early fit, +131% err)")
    ax.plot(sx, e2_c["pred_signed_recipient_saturation"], "^-", color=PAL["teal"], lw=1.2, ms=3.6, label="Recipient sat. $1-Q_i$")
    ax.plot(sx, e2_c["pred_signed_state_nonlinear_full"], "D-", color=PAL["blue"], lw=1.35, ms=3.4, label="State-dep. $\\Psi(Q_j, Q_i)$ (+5.8% err)")
    ax.axvline(0.40, color=PAL["grey"], ls=":", lw=0.9)
    ax.text(0.41, ax.get_ylim()[1] * 0.90 if ax.get_ylim()[1] > 0 else 0.145, "Held-out\nsatiating phase $\\rightarrow$", fontsize=5.2, color=PAL["slate"], va="top")
    ax.set_xlabel("Colony satiation state $S$")
    ax.set_ylabel("Mean food transfer $\\langle\\Delta Q\\rangle$")
    ax.set_title("Ant trophallaxis: satiation & state (Exp. 2)", fontsize=6.9)
    ax.legend(loc="lower left", fontsize=5.1)

    # --- Panel d: Exp 3 — Wild Great Tits: Same vs. Distinct Demonstrators & Frequency Curve ---
    ax = fig.add_subplot(gs[1, 1])
    clean_ax(ax)
    panel_lbl(ax, "d")
    fx = e3_c["f_right"].to_numpy()
    ax.plot([0, 1], [0, 1], color=PAL["grey"], ls=":", lw=1.0, label="Linear freq. ($\\lambda = 1$)")
    ax.fill_between(fx, e3_c["psi_early_lo95"], e3_c["psi_early_hi95"], color=PAL["purple"], alpha=0.18)
    ax.plot(fx, e3_c["psi_early_unconstrained"], color=PAL["purple"], lw=1.5, label="Early learners (free spline)")
    ax.fill_between(fx, e3_c["psi_fledg_lo95"], e3_c["psi_fledg_hi95"], color=PAL["orange"], alpha=0.14)
    ax.plot(fx, e3_c["psi_fledg_unconstrained"], color=PAL["orange"], lw=1.2, ls="--", label="Published fledglings")
    eb = e3_j["early_learning_choices"]["bootstrap_bird_clustered"]
    acq = e3_j["first_acquisition_hazard"]
    # Inset bar chart: Distinct demonstrators vs Same-demonstrator repeats (choice & skill acquisition!)
    ax_in = ax.inset_axes([0.55, 0.08, 0.42, 0.35])
    ax_in.set_facecolor("white")
    ax_in.patch.set_alpha(0.95)
    bars_x = np.array([0, 1, 2.3, 3.3])
    bars_v = [
        eb["beta_distinct_demos_hat"],
        eb["beta_same_demo_repeats_hat"],
        acq["decomposed_full"]["beta_log_distinct"],
        acq["decomposed_full"]["beta_log_repeat_same"],
    ]
    bars_c = [PAL["blue"], PAL["red"], PAL["blue"], PAL["red"]]
    ax_in.axhline(0.0, color=PAL["dark"], lw=0.55)
    ax_in.bar(bars_x, bars_v, width=0.72, color=bars_c, zorder=3)
    ax_in.set_xticks([0.5, 2.8])
    ax_in.set_xticklabels(["Choice", "Acq."], fontsize=4.9)
    ax_in.set_ylabel("Log-odds $\\beta$", fontsize=4.7, labelpad=1)
    ax_in.set_title("Distinct (blue) vs Same (red)", fontsize=4.8, pad=1.5)
    ax_in.tick_params(labelsize=4.5, length=1.5)
    ax_in.spines["top"].set_visible(False)
    ax_in.spines["right"].set_visible(False)
    ax.text(
        0.03, 0.96,
        f"Early ($n={e3_j['early_learning_choices']['n_events']}$, 184 birds):\n"
        f"  Count $\\hat\\alpha = {eb['alpha_count_hat']:.2f}$ (100% $<1$)\n"
        f"  Freq. $\\hat\\lambda = {eb['lambda_conf_hat']:.2f}$ [{eb['lambda_conf_ci95'][0]:.2f},{eb['lambda_conf_ci95'][1]:.2f}]\n"
        f"  $P(\\beta_{{\\mathrm{{dist}}}}>\\beta_{{\\mathrm{{same}}}})=100\\%$",
        transform=ax.transAxes, ha="left", va="top", fontsize=4.9,
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#CBD5E1", lw=0.6),
    )
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.02)
    ax.set_xlabel("Observed fraction of right demonstrations $f_R$")
    ax.set_ylabel("Choice probability $P(R \\mid f_R)$")
    ax.set_title("Great tits: diversity vs. conformity (Exp. 3)", fontsize=6.9)
    ax.legend(loc="upper right", bbox_to_anchor=(0.99, 0.98), fontsize=4.7)

    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def make_fig_s22(out_path: Path) -> None:
    """Fig S22: IBL 6-tier neural surrogates (Exp 4), optogenetics (Exp 5) & Section 3 perturbation upgrade."""
    e4_j = json.loads((DATA_DIR / "fig45_exp4_ibl_surrogates.json").read_text())
    e5_j = json.loads((DATA_DIR / "fig45_exp5_optogenetics.json").read_text())
    s3_j = json.loads((DATA_DIR / "fig45_perturbations_strict_upgrade.json").read_text())
    s3_df = pd.read_csv(DATA_DIR / "fig45_perturbations_strict_upgrade.csv")

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.45))
    gs = gridspec.GridSpec(2, 2, figure=fig, wspace=0.33, hspace=0.39, left=0.085, right=0.985, top=0.94, bottom=0.09)

    # --- Panel a: Exp 4 — IBL 6-Tier Surrogate Curves across 60 Mice & 12 Labs ---
    ax = fig.add_subplot(gs[0, 0])
    clean_ax(ax)
    panel_lbl(ax, "a")
    dts = np.array(e4_j["dt_grid_ms"], dtype=float)
    tiers_plot = [
        ("real", "Real spikes (60 mice, 12 labs)", PAL["dark"], "-", 1.75),
        ("surr_A_stationary_isi", "Tier A: Stationary ISI", PAL["grey"], ":", 1.05),
        ("surr_B_rate_timing", "Tier B: Rate + renewal", PAL["red"], "--", 1.15),
        ("surr_D_behaviour", "Tier D: Behaviour-cond.", PAL["orange"], "-.", 1.15),
        ("surr_E_shared_latent", "Tier E: Shared latent (rank-3)", PAL["purple"], "-", 1.3),
        ("surr_F_jitter_25ms", "Tier F: Jitter 25 ms", PAL["teal"], "--", 1.2),
    ]
    for tn, lbl, col, ls, lw in tiers_plot:
        d_by = e4_j["pooled_curves"][tn]["by_dt_ms"]
        ys = np.array([d_by[str(int(dt))]["mean"] for dt in dts])
        ses = np.array([d_by[str(int(dt))]["se"] for dt in dts])
        ax.plot(dts, ys, color=col, ls=ls, lw=lw, marker="o", ms=2.6 if tn == "real" else 2.0, label=lbl, zorder=5 if tn == "real" else 3)
        if tn == "real":
            ax.fill_between(dts, ys - 1.96 * ses, ys + 1.96 * ses, color=col, alpha=0.14, zorder=4)
    ax.axhline(0.0, color="#64748B", lw=0.65, ls="-")
    ax.set_xscale("log")
    ax.set_xticks(dts)
    ax.set_xticklabels([str(int(x)) for x in dts], fontsize=5.6)
    ax.set_xlabel("Observation bin width $\\Delta t$ (ms)")
    ax.set_ylabel("Degree-$k$ contrast $\\Delta\\ell_k(\\Delta t)$ (nats)")
    ax.set_title("IBL 6-tier surrogate hierarchy (Exp. 4)", fontsize=6.9)
    ax.legend(loc="lower left", fontsize=4.9, ncol=1)

    # --- Panel b: Exp 4 — Real minus Surrogate Residual Across Tiers & Jitter Scales (2 ms vs 20 ms vs 100 ms) ---
    ax = fig.add_subplot(gs[0, 1])
    clean_ax(ax)
    panel_lbl(ax, "b")
    cmp_tiers = [
        ("surr_B_rate_timing", "B:Rate"),
        ("surr_C_trial_stimulus", "C:Stim"),
        ("surr_D_behaviour", "D:Beh"),
        ("surr_E_shared_latent", "E:Lat"),
        ("surr_F_jitter_5ms", "F:J5"),
        ("surr_F_jitter_25ms", "F:J25"),
        ("surr_F_jitter_100ms", "F:J100"),
    ]
    x = np.arange(len(cmp_tiers))
    w = 0.25
    for idx_dt, (dt_s, col, lbl) in enumerate([("2", PAL["blue"], "$\\Delta t = 2$ ms"), ("20", PAL["green"], "$\\Delta t = 20$ ms"), ("100", PAL["orange"], "$\\Delta t = 100$ ms")]):
        vals = [e4_j["pooled_real_minus_surrogate"][tn]["by_dt_ms"][dt_s]["mean"] for tn, _ in cmp_tiers]
        ci_hi = [e4_j["pooled_real_minus_surrogate"][tn]["by_dt_ms"][dt_s]["sim_max_t_ci95"][1] - v for (tn, _), v in zip(cmp_tiers, vals)]
        sigs = [e4_j["pooled_real_minus_surrogate"][tn]["by_dt_ms"][dt_s]["sim_sig_pos"] for tn, _ in cmp_tiers]
        bars = ax.bar(x + (idx_dt - 1) * w, vals, width=w, color=col, yerr=ci_hi, error_kw=dict(lw=0.6, capsize=1.2), label=lbl, zorder=3)
        for bx_i, (bv, err_v, sg) in enumerate(zip(vals, ci_hi, sigs)):
            if sg:
                ax.text(x[bx_i] + (idx_dt - 1) * w, bv + err_v + 0.0005, "*", ha="center", va="bottom", fontsize=7.5, fontweight="bold", color=col)
    ax.axhline(0.0, color=PAL["dark"], lw=0.7)
    ax.set_xticks(x)
    ax.set_xticklabels([l for _, l in cmp_tiers], fontsize=5.5)
    ax.set_ylim(-0.014, 0.0255)
    ax.set_ylabel("Real $-$ Surrogate $\\Delta\\ell_k$ (nats, max-$t$ CI)")
    ax.set_title("Residual neural contrast (* = max-$t$ sig.)", fontsize=6.9)
    ax.legend(loc="upper right", fontsize=5.1)

    # --- Panel c: Exp 5 — Holographic Optogenetic Cortical Recruitment (Zero-Visual Trials, Bounds & Adesnik 2025) ---
    ax = fig.add_subplot(gs[1, 0])
    clean_ax(ax)
    panel_lbl(ax, "c")
    nv = e5_j["downstream_recruitment_lomo_zero_visual"]
    cb5 = nv["curvature_bootstrap"]
    xg = np.array(cb5["x_grid"])
    ax.fill_between(xg, cb5["psi_lo95"], cb5["psi_hi95"], color=PAL["teal"], alpha=0.18)
    ax.plot(xg, cb5["psi_unconstrained"], color=PAL["teal"], lw=1.6, label=f"Unconstrained spline (LOMO $R^2$={nv['unconstrained_ispline']['lomo_r2']:+.3f})")
    # Plot Hill and linear fits on same grid
    hp = nv["hill"]["full_params"]
    xn_h = np.power(np.maximum(xg, 0.0), hp["hill_n"])
    y_hill = hp["a0"] + hp["a1"] * xn_h / (hp["K"] ** hp["hill_n"] + xn_h + 1e-12)
    ax.plot(xg, y_hill, color=PAL["blue"], lw=1.25, ls="--", label=f"Hill fit (LOMO $R^2$={nv['hill']['lomo_r2']:+.3f})")
    lp = nv["linear"]["full_params"]
    ax.plot(xg, lp["a"] + lp["b"] * xg, color=PAL["red"], lw=1.05, ls=":", label=f"Linear fit (LOMO $R^2$={nv['linear']['lomo_r2']:+.3f})")
    ax.text(
        0.97, 0.06,
        f"Zero-visual holo ($n={e5_j['n_novis_holo_trials']}$, {e5_j['n_mice_total']} mice)\n"
        f"Non-target cells (excl. direct zone)\n"
        f"P(concave saturation) = {100*cb5['frac_boot_concave_slope_ratio_lt_1']:.0f}%",
        transform=ax.transAxes, ha="right", va="bottom", fontsize=5.2,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#CBD5E1", lw=0.6),
    )
    ax.set_xlabel("Stimulated target ensemble drive ($\\sum$ pos. zDFF)")
    ax.set_ylabel("Downstream non-target recruited fraction")
    ax.set_title("Holographic V1 optogenetics (Exp. 5)", fontsize=6.9)
    ax.legend(loc="upper left", fontsize=5.0)

    # --- Panel d: Section 3 — Strict-Time Perturbation Upgrade (47 Contrasts, 12 Source Groups) ---
    ax = fig.add_subplot(gs[1, 1])
    clean_ax(ax, grid_axis="both")
    panel_lbl(ax, "d")
    x_mid = s3_df["phys_pred_mid_geom"].to_numpy()
    y_mc = s3_df["phys_obs_mc"].to_numpy()
    hw = s3_df["phys_half_width"].to_numpy()
    cert = s3_df["phys_cert_dir"].to_numpy() != 0
    sham = (s3_df["role"] == "sham").to_numpy()
    lim = max(np.max(np.abs(x_mid)), np.max(np.abs(y_mc))) * 1.08
    ax.plot([-lim, lim], [-lim, lim], color=PAL["grey"], ls="--", lw=0.9, zorder=1)
    # Certified treatments vs uncertified vs sham
    ax.errorbar(x_mid[~cert & ~sham], y_mc[~cert & ~sham], xerr=hw[~cert & ~sham], fmt="o", ms=3.4, color=PAL["sky"], alpha=0.75, elinewidth=0.6, label="Uncertified treatment", zorder=3)
    ax.errorbar(x_mid[cert & ~sham], y_mc[cert & ~sham], xerr=hw[cert & ~sham], fmt="s", ms=3.8, color=PAL["blue"], elinewidth=0.8, label="Certified shift (17/17 agree)", zorder=4)
    ax.scatter(x_mid[sham], y_mc[sham], marker="^", s=18, color=PAL["orange"], edgecolor="white", lw=0.4, label="Sham control (0 wrong cert.)", zorder=5)
    m_mid = s3_j["horizon_phys"]["models"]["sandwich_midpoint_geom"]
    m_dmp = s3_j["horizon_phys"]["models"]["strict_dmp"]
    m_lin = s3_j["horizon_phys"]["models"]["linear_contact_rate"]
    ax.text(
        0.03, 0.97,
        f"47 contrasts (12 source groups)\n"
        f"Midpoint: $r={m_mid['pearson_r']:.4f}$, sign={100*m_mid['sign_acc_gt005']:.0f}%\n"
        f"Strict DMP: $r={m_dmp['pearson_r']:.4f}$, MAE={m_dmp['mae']:.3f}\n"
        f"Linear rate: $r={m_lin['pearson_r']:.3f}$, MAE={m_lin['mae']:.3f}",
        transform=ax.transAxes, ha="left", va="top", fontsize=5.1,
        bbox=dict(boxstyle="round,pad=0.24", fc="white", ec="#CBD5E1", lw=0.6),
    )
    ax.set_xlim(-lim, lim)
    ax.set_ylim(-lim, lim)
    ax.set_xlabel("Predicted $\\Delta\\ln N$ (Sandwich Midpoint $\\pm$ cert. half-width)")
    ax.set_ylabel("Strict-time MC cascade shift $\\Delta\\ln N_{\\mathrm{SI}}$")
    ax.set_title("Strict-time perturbation upgrade (Section 3)")
    ax.legend(loc="lower right", fontsize=5.0)

    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def make_fig_s23(out_path: Path) -> None:
    """Fig S23: Wireless bounds (Exp 6), certified control (Exp 7), reversal boundary (Exp 8) & adaptive GossipSub (Exp 9)."""
    e6_df = pd.read_csv(DATA_DIR / "fig45_exp6_wireless_multihop.csv")
    e6_j = json.loads((DATA_DIR / "fig45_exp6_wireless_multihop.json").read_text())
    e7_j = json.loads((DATA_DIR / "fig45_exp7_certified_control.json").read_text())
    e8_u = pd.read_csv(DATA_DIR / "fig45_exp8_reversal_boundary.csv")
    e8_r = pd.read_csv(DATA_DIR / "fig45_exp8_robotarium_boundary.csv")
    e8_j = json.loads((DATA_DIR / "fig45_exp8_reversal_boundary.json").read_text())
    e9_j = json.loads((DATA_DIR / "fig45_exp9_hetero_gossipsub.json").read_text())

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.55))
    gs = gridspec.GridSpec(2, 2, figure=fig, wspace=0.33, hspace=0.40, left=0.085, right=0.985, top=0.94, bottom=0.09)

    # --- Panel a: Exp 6 — Heterogeneous-p_e Multi-Hop Bounds + Live 40-Node Grenoble M3 (EXP 463692) ---
    ax = fig.add_subplot(gs[0, 0])
    clean_ax(ax, grid_axis="both")
    panel_lbl(ax, "a")
    s2 = e6_df[e6_df["topology_regime"] == "two_hop_sufficient"]
    s3 = e6_df[e6_df["topology_regime"] == "three_plus_hop"]
    live_csv = DATA_DIR / "fig45_exp6_7_live_iotlab_463692.csv"
    live_df = pd.read_csv(live_csv) if live_csv.exists() else None

    ax.plot([0.5, 24.5], [0.5, 24.5], color=PAL["grey"], ls="--", lw=0.9, zorder=1)
    # 2-hop independent (tight intervals!)
    ax.errorbar(
        s2["N_mid"], s2["N_mc_indep"], xerr=0.5 * s2["interval_width"],
        fmt="o", ms=2.6, color=PAL["blue"], alpha=0.60, elinewidth=0.55,
        label="2-hop indep. (100% in bounds, 58/58 cert.)", zorder=3,
    )
    # 2-hop correlated burst (falls below indep lower bound!)
    ax.scatter(
        s2["N_mid"], s2["N_mc_corr_burst"], marker="x", s=13, color=PAL["red"], alpha=0.65,
        label="2-hop burst-corr. (1.4% in indep. bounds)", zorder=4,
    )
    # 3+-hop independent (bounds widen 8x; DMP tracks closely!)
    ax.scatter(
        s3["N_dmp"], s3["N_mc_indep"], marker="^", s=14, color=PAL["green"], alpha=0.65,
        label="3+-hop Hetero-DMP ($r=0.988$, MAE 0.44)", zorder=2,
    )
    if live_df is not None:
        l4q = live_df[live_df["phase"] == "quiet_4hop"]
        l4j = live_df[live_df["phase"] == "jammer_4hop"]
        ax.errorbar(
            l4q["pred_mid_hat"], l4q["obs_per_sent_msg"], yerr=l4q["obs_per_sent_msg_se"],
            fmt="D", ms=4.2, color=PAL["orange"], markeredgecolor=PAL["dark"], markeredgewidth=0.5,
            elinewidth=0.75, capsize=1.5,
            label="Live 40-M3 4-hop quiet (8/8 in box, $r=0.98$)", zorder=6,
        )
        ax.scatter(
            l4j["pred_mid_hat"], l4j["obs_per_sent_msg"], marker="s", s=22,
            facecolors="white", edgecolors=PAL["red"], linewidths=0.9,
            label="Live 40-M3 4-hop + 8 jammers (0/8 quiet box)", zorder=6,
        )
    ax.set_xlim(0.5, 24.5)
    ax.set_ylim(0.5, 24.5)
    ax.set_xlabel("Predicted multi-hop reach (nodes)")
    ax.set_ylabel("Realized physical reach (nodes)")
    ax.set_title("Heterogeneous-$p_e$ bounds & live M3 (Exp. 6)")
    ax.legend(loc="upper left", fontsize=4.4, handletextpad=0.35, borderpad=0.3)

    # --- Panel b: Exp 7 — Certified Experimental Control (Calibrated + Live 40-Node M3 EXP 463692) ---
    ax = fig.add_subplot(gs[0, 1])
    clean_ax(ax, grid_axis="x")
    panel_lbl(ax, "b")
    st_order = [
        ("rate_link_strength", "Rate / Link-$p_e$"),
        ("random", "Random"),
        ("round_robin", "Round Robin"),
        ("certified_maximin", "Certified Maximin"),
        ("exact_2hop", "Exact 2-hop"),
        ("sandwich_midpoint", "Sandwich Mid."),
        ("hetero_dmp", "Hetero-DMP"),
    ]
    st_d = e7_j["strategies"]
    yp = np.arange(len(st_order))
    regs = [st_d[k]["mean_rel_regret_pct"] for k, _ in st_order]
    cols_b = [PAL["red"], PAL["grey"], PAL["slate"], PAL["purple"], PAL["sky"], PAL["blue"], PAL["green"]]
    bars = ax.barh(yp, regs, height=0.62, color=cols_b, zorder=3)
    for idx_b, (k, _) in enumerate(st_order):
        r_pct = regs[idx_b]
        ms_c = st_d[k]["mean_compute_ms"]
        ax.text(r_pct + 0.18, idx_b, f"{r_pct:.2f}% ({ms_c:.2f} ms)", va="center", ha="left", fontsize=5.3, color=PAL["dark"])
    ca = e7_j["robust_certificate_audit"]
    live_txt = ""
    if "live_hardware_exp463692" in e7_j:
        lh = e7_j["live_hardware_exp463692"]
        p2 = lh["phases"]["quiet_2hop"]
        p4 = lh["phases"]["quiet_4hop"]
        cm4 = p4["strategies"]["certified_maximin"]["obs_per_sent_msg"]
        ps4 = p4["strategies"]["persistent"]["obs_per_sent_msg"]
        live_txt = (
            f"\nLive 40-M3 (EXP {lh['iotlab_exp_id']}):\n"
            f"2-hop certs: {p2['frozen_robust_pairwise_certs_agreed_raw']}/{p2['frozen_robust_pairwise_certs_total']} (100%)\n"
            f"4-hop Maximin/Pers: {cm4/ps4:.2f}x (CV {p4['oml_energy_strategy_cv_pct']:.2f}%)"
        )
    ax.text(
        0.97, 0.96,
        f"30 Grenoble M3 instances\n"
        f"95% Clopper-Pearson box\n"
        f"Robust cert. acc.: {100*ca['mean_pool_cert_robust_accuracy']:.1f}%\n"
        f"Cert. upgrades: {ca['certified_upgrade_over_persistent_true_wins']}/{ca['certified_upgrade_over_persistent_count']} wins"
        + live_txt,
        transform=ax.transAxes, ha="right", va="top", fontsize=4.8,
        bbox=dict(boxstyle="round,pad=0.24", fc="white", ec="#CBD5E1", lw=0.6),
    )
    ax.set_yticks(yp)
    ax.set_yticklabels([l for _, l in st_order], fontsize=5.7)
    ax.set_xlim(0, 11.8)
    ax.set_xlabel("Mean regret vs. oracle (% of max reach)")
    ax.set_title("Certified control under link uncertainty (Exp. 7)")

    # --- Panel c: Exp 8 — Continuous Reversal Boundaries (Live 64-Node UDP & Robotarium) ---
    ax = fig.add_subplot(gs[1, 0])
    clean_ax(ax)
    panel_lbl(ax, "c")
    # Plot Live UDP Delta_eff(p) curves for r=1,2,3,4 on q=0.08 vs q=0.25 with predicted vertical crossings p*(r)
    u_sub = e8_u[e8_u["sweep"] == "q008_vs_q025"]
    r_cols = {1: PAL["grey"], 2: PAL["blue"], 3: PAL["green"], 4: PAL["orange"]}
    for rv in [1, 2, 3, 4]:
        g = u_sub[u_sub["r"] == rv].sort_values("p")
        ax.plot(g["p"], g["pred_delta_eff"], color=r_cols[rv], lw=1.35, label=f"$r={rv}$ pred.")
        ax.scatter(g["p"], g["obs_delta_eff"], color=r_cols[rv], s=12, zorder=4)
    ax.axhline(0.0, color=PAL["dark"], lw=0.75, ls="--")
    ax.text(0.97, 0.96, "Conc. wins ($>0$)", transform=ax.transAxes, fontsize=5.1, color=PAL["dark"], va="top", ha="right")
    ax.text(0.97, 0.25, "Broader wins ($<0$)", transform=ax.transAxes, fontsize=5.1, color=PAL["slate"], va="bottom", ha="right")
    # Inset in empty bottom-left whitespace: Full-Physics Robotarium threshold-free policy margin vs unseen noise sigma!
    ax_in = ax.inset_axes([0.13, 0.14, 0.42, 0.37])
    ax_in.set_facecolor("white")
    ax_in.patch.set_alpha(0.96)
    r4 = e8_r[e8_r["n_epochs"] == 4].sort_values("sigma_m")
    ax_in.axhline(0.0, color=PAL["dark"], lw=0.55, ls="--")
    ax_in.plot(r4["sigma_m"], r4["pred_margin_conc_minus_broad"], "-", color=PAL["purple"], lw=1.1, label="Pred")
    ax_in.plot(r4["sigma_m"], r4["obs_margin_conc_minus_broad"], "o", color=PAL["purple"], ms=2.6, label="Phys")
    ax_in.axvline(0.160, color=PAL["red"], lw=0.75, ls=":")
    ax_in.set_title("Robotarium $\\sigma^*$=0.160 m", fontsize=4.9, pad=1.5)
    ax_in.set_xlabel("$\\sigma$ (m)", fontsize=4.6, labelpad=1)
    ax_in.set_ylabel("Margin", fontsize=4.6, labelpad=1)
    ax_in.tick_params(labelsize=4.4, length=1.5)
    ax_in.spines["top"].set_visible(False)
    ax_in.spines["right"].set_visible(False)

    ax.set_ylim(-0.148, 0.034)
    ax.set_xlabel("Per-contact success probability $p$")
    ax.set_ylabel("Efficiency shift $\\Delta e_\\Psi(p)$ (Live UDP)")
    ax.set_title("Reversal boundaries (UDP & Robotarium, Exp. 8)", fontsize=6.9)
    ax.legend(loc="lower right", fontsize=4.8, ncol=2)

    # --- Panel d: Exp 9 — Adaptive Control Under 3-Phase Regime Shifts (Unmodified go-libp2p GossipSub) ---
    ax = fig.add_subplot(gs[1, 1])
    clean_ax(ax)
    panel_lbl(ax, "d")
    p9 = e9_j["part9b_dynamic_3phase_regime_shifts"]["none"]
    phases = [1, 2, 3]
    ctrl_specs = [
        ("static_uniform_stagger", "Static uniform (413 del/s)", PAL["grey"], "s--"),
        ("static_latency_aware", "Static lat.-aware (446 del/s)", PAL["red"], "^-."),
        ("adaptive_rate_control", "AIMD rate ctrl (225 del/s!)", PAL["orange"], "d:"),
        ("curvature_adaptive_phase", "Curvature adapt. (501 del/s)", PAL["blue"], "o-"),
    ]
    for ck, lbl, col, fmt in ctrl_specs:
        rejs = [100.0 * p9[ck]["by_phase"][f"phase{ph}"]["reject_rate"] for ph in phases]
        ax.plot(phases, rejs, fmt, color=col, lw=1.45 if ck == "curvature_adaptive_phase" else 1.15, ms=4.0, label=lbl, zorder=5 if ck == "curvature_adaptive_phase" else 3)
    ax.set_xticks(phases)
    ax.set_xticklabels(["Phase 1\n(Nominal)", "Phase 2\n(Cong.+Shift)", "Phase 3\n(Inverted)"], fontsize=5.6)
    ax.set_ylim(-1.5, 38.0)
    ax.set_ylabel("Validator rejection rate (%)")
    ax.set_title("Adaptive GossipSub across regime shifts (Exp. 9)")
    ax.text(
        0.97, 0.96,
        "Exact hetero. identity:\nmax $|\\mathrm{obs}-G|=0.00$\nAuto switches: 2.0/run",
        transform=ax.transAxes, ha="right", va="top", fontsize=5.1,
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#CBD5E1", lw=0.6),
    )
    ax.legend(loc="upper left", fontsize=4.9)

    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate Supplementary Figs. S21-S23 for Part N.")
    parser.add_argument("--latex-fig-dir", type=Path, default=None)
    args = parser.parse_args()

    p21 = FIG_DIR / "figS21_bio_curvature_and_reinforcement.pdf"
    p22 = FIG_DIR / "figS22_ibl_surrogates_and_optogenetics.pdf"
    p23 = FIG_DIR / "figS23_certified_control_reversal_gossipsub.pdf"
    make_fig_s21(p21)
    make_fig_s22(p22)
    make_fig_s23(p23)
    print(f"Generated:\n  {p21}\n  {p22}\n  {p23}")

    if args.latex_fig_dir is not None:
        args.latex_fig_dir.mkdir(parents=True, exist_ok=True)
        for p in (p21, p22, p23):
            shutil.copy2(p, args.latex_fig_dir / p.name)
        print(f"Copied Figs. S21-S23 to {args.latex_fig_dir}")


if __name__ == "__main__":
    main()
