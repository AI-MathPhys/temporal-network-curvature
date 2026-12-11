#!/usr/bin/env python3
"""Generate publication-ready supplementary figures for the three validation programmes:

  - figS12_alt_reference_models.pdf        (Experiment 1: Alternative reference models)
  - figS13_songbird_information_diffusion.pdf (Experiment 2: Firth et al. 2016 wild songbirds)
  - figS14_gossipsub_capacity_scaling.pdf  (Experiment 3: Distributed GossipSub v1.1 capacity sweep)

Sized at exact 170 mm (6.693 in) Nature width using the repository's house style.
Saves vector PDFs into output/figures/ (and optionally copies to --copy-to <dir>).
"""
from __future__ import annotations

import argparse
import shutil
import warnings
from pathlib import Path

import matplotlib as mpl

mpl.use("Agg")
import matplotlib.gridspec as gridspec
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
from scipy import stats

warnings.filterwarnings("ignore")

from temporal_curvature.paths import get_paths

TEXTWIDTH_IN = 6.693  # 170 mm

mpl.rcParams.update(
    {
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica", "sans-serif"],
        "font.size": 7.6,
        "axes.titlesize": 8.0,
        "axes.titleweight": "bold",
        "axes.titlepad": 5.5,
        "axes.labelsize": 7.8,
        "axes.labelpad": 3.2,
        "xtick.labelsize": 7.0,
        "ytick.labelsize": 7.0,
        "legend.fontsize": 6.8,
        "legend.frameon": False,
        "legend.handlelength": 1.3,
        "legend.handletextpad": 0.4,
        "legend.labelspacing": 0.25,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.linewidth": 0.8,
        "xtick.major.width": 0.7,
        "ytick.major.width": 0.7,
        "xtick.major.size": 2.5,
        "ytick.major.size": 2.5,
        "lines.linewidth": 1.4,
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
}


def clean_ax(ax: plt.Axes) -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(axis="y", color="#E2E8F0", linewidth=0.5, linestyle="-", zorder=0)
    ax.set_axisbelow(True)


def panel_label(ax: plt.Axes, letter: str, x: float = -0.14, y: float = 1.07) -> None:
    ax.text(
        x,
        y,
        letter,
        transform=ax.transAxes,
        fontsize=9.5,
        fontweight="bold",
        va="top",
        ha="left",
        color="#0F172A",
    )


def make_fig_s12_alt_refs(data_dir: Path, out_dir: Path) -> Path:
    df_raw = pd.read_csv(data_dir / "exp1_alt_reference_models.csv")
    df_bench = pd.read_csv(data_dir / "exp1_alt_reference_benchmarks.csv")
    df_dom = pd.read_csv(data_dir / "exp1_alt_reference_dominance.csv")

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 6.25))
    gs = gridspec.GridSpec(2, 2, figure=fig, hspace=0.56, wspace=0.30, left=0.09, right=0.98, top=0.94, bottom=0.08)

    ref_order = ["global_shuffle", "node_lifetime", "edge_lifetime", "activity_redistribution"]
    ref_labels = ["Global\nshuffle", "Node\nlifetime", "Edge\nlifetime", "Activity\nredistr."]

    # --- Panel a: Rank-tail dominance & randomization freedom at D = 10*mu ---
    ax_a = fig.add_subplot(gs[0, 0])
    clean_ax(ax_a)
    d10 = df_dom[df_dom["d_over_mu"] == 10.0].set_index("ref_model").reindex(ref_order)
    x = np.arange(len(ref_order))
    w = 0.56
    p_nat = d10["frac_native_dominates"].to_numpy() * 100
    p_ref = d10["frac_ref_dominates"].to_numpy() * 100
    p_crs = d10["frac_crossing"].to_numpy() * 100
    p_idn = d10["frac_identical"].to_numpy() * 100

    ax_a.bar(x, p_nat, width=w, color=PAL["blue"], label=r"$L_{\mathrm{nat}}\geq L_{\mathrm{ref}}$")
    ax_a.bar(x, p_ref, width=w, bottom=p_nat, color=PAL["teal"], label=r"$L_{\mathrm{ref}}\geq L_{\mathrm{nat}}$")
    ax_a.bar(x, p_crs, width=w, bottom=p_nat + p_ref, color=PAL["orange"], label="Crossing")
    ax_a.bar(x, p_idn, width=w, bottom=p_nat + p_ref + p_crs, color=PAL["light"], label="Identical")
    for i, rm in enumerate(ref_order):
        fr = d10.loc[rm, "median_frac_randomized"] * 100
        ax_a.text(i, 102.5, f"{fr:.0f}%", ha="center", va="bottom", fontsize=6.5, color=PAL["slate"], fontweight="bold")
    ax_a.text(1.5, 112.0, "Median % events randomized", ha="center", va="bottom", fontsize=6.4, color=PAL["slate"])
    ax_a.set_xticks(x)
    ax_a.set_xticklabels(ref_labels)
    ax_a.set_ylim(0, 122)
    ax_a.set_ylabel("Streams at $D=10\\mu$ (%)")
    ax_a.set_title("Rank-tail ordering across references")
    ax_a.legend(loc="upper center", bbox_to_anchor=(0.5, -0.22), ncol=2, columnspacing=0.8, fontsize=6.5)
    panel_label(ax_a, "a")

    # --- Panel b: Family-level Pearson r across predictors x reference models (D=10*mu, p=0.20) ---
    ax_b = fig.add_subplot(gs[0, 1])
    clean_ax(ax_b)
    bsub = df_bench[
        (df_bench["level"] == "family")
        & (df_bench["subset"] == "all_eligible")
        & (df_bench["target"] == "mc_r1_total_reach")
        & (df_bench["d_over_mu"] == 10.0)
        & (df_bench["p"] == 0.20)
    ]
    preds = [
        ("contact_volume_dlnM", "Volume", PAL["red"]),
        ("timing_plus_volume_cv", "Timing CV", PAL["grey"]),
        ("rank_spectrum_local_e1", "Rank spec.", PAL["orange"]),
        ("exact_twohop_master", "2-hop master", PAL["sky"]),
        ("temporal_dmp_si", "Temporal DMP", PAL["blue"]),
    ]
    bw = 0.155
    offsets = (np.arange(len(preds)) - (len(preds) - 1) / 2.0) * bw
    for idx_p, (pkey, plab, pcol) in enumerate(preds):
        vals = []
        for rm in ref_order:
            row = bsub[(bsub["ref_model"] == rm) & (bsub["predictor"] == pkey)]
            vals.append(float(row["pearson_r"].iloc[0]) if len(row) else np.nan)
        ax_b.bar(x + offsets[idx_p], vals, width=bw * 0.92, color=pcol, label=plab, edgecolor="white", linewidth=0.3)
    ax_b.axhline(0.0, color="#334155", linewidth=0.7)
    ax_b.set_xticks(x)
    ax_b.set_xticklabels(ref_labels)
    ax_b.set_ylim(-0.65, 1.08)
    ax_b.set_ylabel("Family-level Pearson $r$")
    ax_b.set_title("Single-hit cascade shift ($D=10\\mu, p=0.20$)")
    ax_b.legend(loc="upper center", bbox_to_anchor=(0.5, -0.22), ncol=3, columnspacing=0.65, fontsize=6.3)
    panel_label(ax_b, "b")

    # --- Panel c: Activity-preserving partner redistribution (zero volume shift!) scatter ---
    ax_c = fig.add_subplot(gs[1, 0])
    clean_ax(ax_c)
    ar = df_raw[
        (df_raw["ref_model"] == "activity_redistribution")
        & (df_raw["d_over_mu"] == 10.0)
        & (df_raw["p"] == 0.20)
    ].groupby("family", as_index=False)[["obs_dln_r1", "pred_dln_master", "pred_dln_dmp", "dln_M"]].mean()
    lo = min(ar["obs_dln_r1"].min(), ar["pred_dln_dmp"].min()) - 0.12
    hi = max(ar["obs_dln_r1"].max(), ar["pred_dln_dmp"].max()) + 0.12
    ax_c.plot([lo, hi], [lo, hi], "--", color=PAL["grey"], linewidth=0.9, zorder=1, label="Identity $y=x$")
    ax_c.scatter(ar["pred_dln_master"], ar["obs_dln_r1"], s=14, alpha=0.55, color=PAL["sky"], edgecolors="none", label="2-hop master")
    ax_c.scatter(ar["pred_dln_dmp"], ar["obs_dln_r1"], s=16, alpha=0.75, color=PAL["blue"], edgecolors="white", linewidth=0.3, label="Temporal DMP")
    r_dmp = stats.pearsonr(ar["pred_dln_dmp"], ar["obs_dln_r1"])[0]
    r_m = stats.pearsonr(ar["pred_dln_master"], ar["obs_dln_r1"])[0]
    mae_dmp = np.mean(np.abs(ar["pred_dln_dmp"] - ar["obs_dln_r1"]))
    ax_c.text(
        0.04,
        0.95,
        f"Families $n={len(ar)}$\nDMP: $r={r_dmp:.3f}$, MAE $={mae_dmp:.3f}$\n2-hop: $r={r_m:.3f}$\nmed $|\\Delta\\ln M|={np.median(np.abs(ar['dln_M'])):.3f}$",
        transform=ax_c.transAxes,
        va="top",
        ha="left",
        fontsize=6.5,
        bbox=dict(boxstyle="round,pad=0.25", facecolor="white", edgecolor="#CBD5E1", alpha=0.9),
    )
    ax_c.set_xlim(lo, hi)
    ax_c.set_ylim(lo, hi)
    ax_c.set_xlabel(r"Predicted $\Delta\ln N_{\mathrm{SI}}$ (ref / native)")
    ax_c.set_ylabel(r"Observed $\Delta\ln N_{\mathrm{SI}}$")
    ax_c.set_title("Partner redistribution at fixed timing")
    ax_c.legend(loc="lower right", fontsize=6.4)
    panel_label(ax_c, "c")

    # --- Panel d: Horizon & response-class sign contrast across reference models ---
    ax_d = fig.add_subplot(gs[1, 1])
    clean_ax(ax_d)
    # Show median obs_dln_r1 (native suppression > 0) vs median obs_dln_same_r2 (native amplification > 0) across refs at D=10*mu, p=0.20
    sub_r = df_raw[(df_raw["d_over_mu"] == 10.0) & (df_raw["p"] == 0.20)].groupby(["family", "ref_model"], as_index=False)[
        ["obs_dln_r1", "obs_dln_eff_r1", "obs_dln_same_r2", "obs_dln_dist_r2"]
    ].mean()
    metrics_d = [
        ("obs_dln_r1", "1-hit reach (ref/nat)", PAL["blue"]),
        ("obs_dln_eff_r1", "1-hit eff. (ref/nat)", PAL["sky"]),
        ("obs_dln_same_r2", "Same 2-hit (nat/ref)", PAL["orange"]),
        ("obs_dln_dist_r2", "Distinct 2-hit (nat/ref)", PAL["purple"]),
    ]
    bw2 = 0.18
    off2 = (np.arange(len(metrics_d)) - (len(metrics_d) - 1) / 2.0) * bw2
    for idx_m, (mcol, mlab, mcolr) in enumerate(metrics_d):
        meds, q25, q75 = [], [], []
        for rm in ref_order:
            vals = sub_r[sub_r["ref_model"] == rm][mcol].dropna().to_numpy()
            meds.append(float(np.median(vals)))
            q25.append(float(np.percentile(vals, 25)))
            q75.append(float(np.percentile(vals, 75)))
        meds_a = np.array(meds)
        yerr = np.vstack([meds_a - np.array(q25), np.array(q75) - meds_a])
        ax_d.bar(x + off2[idx_m], meds_a, width=bw2 * 0.9, color=mcolr, label=mlab, edgecolor="white", linewidth=0.3)
        ax_d.errorbar(x + off2[idx_m], meds_a, yerr=yerr, fmt="none", ecolor="#334155", elinewidth=0.7, capsize=1.5)
    ax_d.axhline(0.0, color="#334155", linewidth=0.7)
    ax_d.set_xticks(x)
    ax_d.set_xticklabels(ref_labels)
    ax_d.set_ylabel("Median log-ratio (IQR)")
    ax_d.set_title("1-hit suppression vs. 2-hit amplification")
    ax_d.legend(loc="upper right", fontsize=6.1, ncol=1)
    panel_label(ax_d, "d")

    out_pdf = out_dir / "figS12_alt_reference_models.pdf"
    fig.savefig(out_pdf, dpi=300)
    fig.savefig(out_dir / "figS12_alt_reference_models.png", dpi=220)
    plt.close(fig)
    return out_pdf


def make_fig_s13_songbirds(data_dir: Path, out_dir: Path) -> Path:
    df_sum = pd.read_csv(data_dir / "exp2_songbird_nbda_summary.csv")
    df_patch = pd.read_csv(data_dir / "exp2_songbird_nbda_patches.csv")

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 6.10))
    gs = gridspec.GridSpec(2, 2, figure=fig, hspace=0.44, wspace=0.48, left=0.20, right=0.98, top=0.94, bottom=0.09)

    # --- Panel a: LOTO-5 held-out Delta OADA LL vs asocial null (effort-normalized & count models) ---
    ax_a = fig.add_subplot(gs[0, 0])
    clean_ax(ax_a)
    m_order = [
        ("sri_tie_concave", "SRI tie-concave", PAL["blue"]),
        ("linear_nbda_sri", "Linear NBDA (SRI)", PAL["slate"]),
        ("sri_tie_convex", "SRI tie-convex", PAL["red"]),
        ("sri_recipient_concave", "SRI recip.-sat.", PAL["grey"]),
        ("tie_level_saturation", "Tie-level sat.", PAL["green"]),
        ("distinct_informed_partners", "Distinct tutors", PAL["teal"]),
        ("linear_exposure", "Linear count", PAL["orange"]),
        ("reinforcement_same_partner_r2", "Same r=2 reinf.", PAL["purple"]),
    ]
    sub_nc = df_sum[(df_sum["exposure_regime"] == "pretrial_14d") & (df_sum["cov_mode"] == "none") & (df_sum["split"] == "LOTO_all5")].set_index("model")
    y = np.arange(len(m_order))[::-1]
    vals_a = [float(sub_nc.loc[m[0], "delta_oada_vs_null"]) for m in m_order]
    cols_a = [m[2] for m in m_order]
    ax_a.barh(y, vals_a, height=0.68, color=cols_a, edgecolor="white", linewidth=0.4)
    for yi, v in zip(y, vals_a):
        ax_a.text(v + 4.0, yi, f"+{v:.1f}", va="center", ha="left", fontsize=6.2, color="#0F172A")
    ax_a.set_yticks(y)
    ax_a.set_yticklabels([m[1] for m in m_order], fontsize=6.5)
    ax_a.set_xlim(0, max(vals_a) * 1.24)
    ax_a.set_xlabel(r"Held-out $\Delta\mathrm{OADA\ LL}$ vs. null")
    ax_a.set_title("LOTO-5 (no cov.; 14 d)")
    panel_label(ax_a, "a", x=-0.42)

    # --- Panel b: With ALL 5 biological covariates (species, attendance, spatial, parity) ---
    ax_b = fig.add_subplot(gs[0, 1])
    clean_ax(ax_b)
    m_order_b = [
        ("sri_tie_concave", "SRI tie-concave", PAL["blue"]),
        ("linear_nbda_sri", "Linear NBDA (SRI)", PAL["slate"]),
        ("sri_tie_convex", "SRI tie-convex", PAL["red"]),
        ("sri_recipient_concave", "SRI recip.-sat.", PAL["grey"]),
        ("distinct_informed_partners", "Distinct tutors", PAL["teal"]),
        ("tie_level_saturation", "Tie-level sat.", PAL["green"]),
        ("linear_exposure", "Linear count", PAL["orange"]),
        ("reinforcement_same_partner_r2", "Same r=2 reinf.", PAL["purple"]),
    ]
    sub_ac = df_sum[(df_sum["exposure_regime"] == "causal_rolling_168h") & (df_sum["cov_mode"] == "all_covariates") & (df_sum["split"] == "LOTO_all5")].set_index("model")
    vals_b = [float(sub_ac.loc[m[0], "delta_oada_vs_null"]) for m in m_order_b]
    cols_b = [m[2] for m in m_order_b]
    ax_b.barh(y, vals_b, height=0.68, color=cols_b, edgecolor="white", linewidth=0.4)
    for yi, v in zip(y, vals_b):
        ax_b.text(v + 0.8, yi, f"+{v:.1f}", va="center", ha="left", fontsize=6.2, color="#0F172A")
    ax_b.set_yticks(y)
    ax_b.set_yticklabels([m[1] for m in m_order_b], fontsize=6.5)
    ax_b.set_xlim(0, max(vals_b) * 1.24)
    ax_b.set_xlabel(r"Held-out $\Delta\mathrm{OADA\ LL}$ vs. cov. null")
    ax_b.set_title("LOTO-5 + 5 cov. (7 d)")
    panel_label(ax_b, "b", x=-0.38)

    # --- Panel c: Causal observation-window sensitivity (OADA LL gain of concave tie vs linear counts) ---
    ax_c = fig.add_subplot(gs[1, 0])
    clean_ax(ax_c)
    regs = [
        ("contemporaneous_post", "Post-\ndisc."),
        ("causal_rolling_24h", "24 h"),
        ("causal_rolling_72h", "72 h"),
        ("causal_rolling_168h", "7 d"),
        ("pretrial_14d", "Pre 14 d"),
        ("causal_rolling_full_phase", "Full\nphase"),
    ]
    xr = np.arange(len(regs))
    for mkey, mlab, mcol, mk in [
        ("distinct_informed_partners", "Distinct partners", PAL["teal"], "o"),
        ("tie_level_saturation", "Tie-level saturation", PAL["blue"], "s"),
        ("linear_exposure", "Linear exposure", PAL["orange"], "^"),
        ("recipient_level_saturation", "Recipient saturation", PAL["grey"], "d"),
        ("reinforcement_same_partner_r2", "Same r=2 reinf.", PAL["purple"], "v"),
    ]:
        ys = []
        for rkey, _ in regs:
            row = df_sum[(df_sum["exposure_regime"] == rkey) & (df_sum["cov_mode"] == "all_covariates") & (df_sum["split"] == "LOTO_all5") & (df_sum["model"] == mkey)]
            ys.append(float(row["delta_oada_vs_null"].iloc[0]) if len(row) else np.nan)
        ax_c.plot(xr, ys, marker=mk, markersize=4.2, color=mcol, label=mlab)
    sri_ref = float(
        df_sum[(df_sum["exposure_regime"] == "pretrial_14d") & (df_sum["cov_mode"] == "all_covariates") & (df_sum["split"] == "LOTO_all5") & (df_sum["model"] == "sri_tie_concave")]["delta_oada_vs_null"].iloc[0]
    )
    ax_c.axhline(sri_ref, linestyle="--", color=PAL["blue"], linewidth=0.9, label="SRI tie-concave")
    ax_c.set_xticks(xr)
    ax_c.set_xticklabels([r[1] for r in regs], fontsize=6.6)
    ax_c.set_ylim(-14.0, 62.0)
    ax_c.set_ylabel(r"$\Delta\mathrm{OADA\ LL}$ (+ all cov.)")
    ax_c.set_title("Exposure-window sensitivity")
    ax_c.legend(loc="lower center", fontsize=5.6, ncol=2, columnspacing=0.6)
    panel_label(ax_c, "c", x=-0.24)

    # --- Panel d: Patch-level paired LL difference across 18 patches (5 trials) ---
    ax_d = fig.add_subplot(gs[1, 1])
    clean_ax(ax_d)
    p_cont = df_patch[
        (df_patch["exposure_regime"] == "contemporaneous_post")
        & (df_patch["cov_mode"] == "none")
        & (df_patch["split"] == "LOTO_all5")
    ].pivot_table(index=["replica", "unit"], columns="model", values="oada_ll")
    diff_cnt = (p_cont["tie_level_saturation"] - p_cont["linear_exposure"]).reset_index(name="d_cnt")
    diff_sri = (p_cont["sri_tie_concave"] - p_cont["linear_nbda_sri"]).reset_index(name="d_sri")
    merged = diff_cnt.merge(diff_sri, on=["replica", "unit"]).sort_values(["replica", "unit"]).reset_index(drop=True)
    xp = np.arange(len(merged))
    ax_d.bar(xp - 0.18, merged["d_cnt"], width=0.35, color=PAL["green"], label="Tie-sat vs. linear (post-disc.)")
    ax_d.bar(xp + 0.18, merged["d_sri"], width=0.35, color=PAL["blue"], label="SRI concave vs. linear NBDA")
    ax_d.axhline(0.0, color="#334155", linewidth=0.7)
    # Mark trial boundaries
    rep_vals = merged["replica"].to_numpy()
    for i in range(1, len(rep_vals)):
        if rep_vals[i] != rep_vals[i - 1]:
            ax_d.axvline(i - 0.5, color="#94A3B8", linestyle=":", linewidth=0.7)
    # Trial tick labels at group centers
    centers, clabs = [], []
    for r in sorted(merged["replica"].unique()):
        idxs = np.flatnonzero(rep_vals == r)
        centers.append(idxs.mean())
        clabs.append(f"T{r}" + (" (pre)" if r == 1 else ""))
    ax_d.set_xticks(centers)
    ax_d.set_xticklabels(clabs, fontsize=6.6)
    ax_d.set_ylabel(r"Per-patch $\Delta\mathrm{OADA\ LL}$")
    ax_d.set_title("Patch-level held-out gains ($n=18$)")
    ax_d.legend(loc="upper right", fontsize=6.0)
    panel_label(ax_d, "d", x=-0.24)

    out_pdf = out_dir / "figS13_songbird_information_diffusion.pdf"
    fig.savefig(out_pdf, dpi=300)
    fig.savefig(out_dir / "figS13_songbird_information_diffusion.png", dpi=220)
    plt.close(fig)
    return out_pdf


def make_fig_s14_gossipsub(data_dir: Path, out_dir: Path) -> Path:
    df_cond = pd.read_csv(data_dir / "exp3_gossipsub_capacity_summary.csv")
    df_bench = pd.read_csv(data_dir / "exp3_gossipsub_stage_b_benchmarks.csv")

    fig = plt.figure(figsize=(TEXTWIDTH_IN, 5.75))
    gs = gridspec.GridSpec(2, 2, figure=fig, hspace=0.40, wspace=0.30, left=0.09, right=0.98, top=0.94, bottom=0.10)

    sched_styles = [
        ("bursty", "Bursty (Weibull)", PAL["red"], "o"),
        ("synchronized", "Synchronized (CV=0)", PAL["orange"], "s"),
        ("poisson", "Poisson", PAL["purple"], "^"),
        ("staggered", "Staggered (CV=0)", PAL["teal"], "D"),
        ("regular", "Regular paced", PAL["blue"], "v"),
    ]
    k_order = [1, 2, 4, 8, 0]
    k_labels = ["1", "2", "4", "8", r"$\infty$"]
    xk = np.arange(len(k_order))

    # --- Panel a: Capacity response curves across all 5 schedules (localhost N=32, solid=obs, dashed=L_pub) ---
    ax_a = fig.add_subplot(gs[0, 0])
    clean_ax(ax_a)
    loc32 = df_cond[(df_cond["suite"] == "localhost_primary") & (df_cond["n_nodes"] == 32) & (df_cond["d_mesh"] == 4)]
    for sc, lab, col, mk in sched_styles:
        sub = loc32[loc32["schedule"] == sc].set_index("val_cap").reindex(k_order)
        if sub["reject_rate"].isna().all():
            continue
        ax_a.errorbar(
            xk,
            sub["reject_rate"] * 100,
            yerr=sub["reject_rate_sd"].fillna(0) * 100,
            marker=mk,
            markersize=4.2,
            color=col,
            label=lab,
            capsize=1.8,
            elinewidth=0.7,
        )
    ax_a.set_xticks(xk)
    ax_a.set_xticklabels(k_labels)
    ax_a.set_xlabel("Validator capacity $K$ (msgs / 50 ms)")
    ax_a.set_ylabel("Validator rejection rate (%)")
    ax_a.set_title("Capacity response curves ($N=32$)")
    ax_a.legend(loc="upper right", fontsize=6.0)
    panel_label(ax_a, "a")

    # --- Panel b: Synchronized vs. Staggered (identical per-publisher CV=0) across N and tc netem ---
    ax_b = fig.add_subplot(gs[0, 1])
    clean_ax(ax_b)
    regimes_b = [
        ("localhost_primary", 32, 4, "Local\n$N=32$"),
        ("localhost_bridge_n64", 64, 4, "Local\n$N=64$"),
        ("localhost_primary", 128, 4, "Local\n$N=128$"),
        ("netem_delayed", 32, 4, "netem\n$N=32$"),
        ("netem_delayed", 64, 4, "netem\n$N=64$"),
        ("netem_delayed", 128, 4, "netem\n$N=128$"),
    ]
    xb = np.arange(len(regimes_b))
    sync_del, stag_del, sync_sd, stag_sd = [], [], [], []
    for su, nn, dm, _ in regimes_b:
        r_sy = df_cond[(df_cond["suite"] == su) & (df_cond["n_nodes"] == nn) & (df_cond["d_mesh"] == dm) & (df_cond["val_cap"] == 2) & (df_cond["schedule"] == "synchronized")]
        r_st = df_cond[(df_cond["suite"] == su) & (df_cond["n_nodes"] == nn) & (df_cond["d_mesh"] == dm) & (df_cond["val_cap"] == 2) & (df_cond["schedule"] == "staggered")]
        sync_del.append(float(r_sy["frac_reached_deadline"].iloc[0]) * 100 if len(r_sy) else np.nan)
        stag_del.append(float(r_st["frac_reached_deadline"].iloc[0]) * 100 if len(r_st) else np.nan)
        sync_sd.append(float(r_sy["frac_reached_deadline_sd"].iloc[0]) * 100 if len(r_sy) else 0.0)
        stag_sd.append(float(r_st["frac_reached_deadline_sd"].iloc[0]) * 100 if len(r_st) else 0.0)
    ax_b.bar(xb - 0.18, sync_del, width=0.34, yerr=sync_sd, capsize=1.8, color=PAL["orange"], label="Synchronized (CV=0)")
    ax_b.bar(xb + 0.18, stag_del, width=0.34, yerr=stag_sd, capsize=1.8, color=PAL["teal"], label="Staggered (CV=0)")
    ax_b.axvline(2.5, color="#94A3B8", linestyle=":", linewidth=0.8)
    ax_b.set_xticks(xb)
    ax_b.set_xticklabels([r[3] for r in regimes_b], fontsize=6.4)
    ax_b.set_ylim(0, 112)
    ax_b.set_ylabel("Peers reached by deadline (%)")
    ax_b.set_title("Phase control at $K=2$ (matched clocks)")
    ax_b.legend(loc="upper right", fontsize=6.0)
    panel_label(ax_b, "b")

    # --- Panel c: Stage B genuinely held-out prediction (frozen calibration -> unseen K, N, netem) ---
    ax_c = fig.add_subplot(gs[1, 0])
    clean_ax(ax_c)
    cal = df_cond[(df_cond["suite"] == "localhost_primary") & (df_cond["n_nodes"] == 32) & (df_cond["d_mesh"] == 4) & (df_cond["val_cap"].isin([2, 8]))]
    sl, ic = np.polyfit(cal["L_pub_at_K"], cal["total_delivery_success"], 1)
    held_sets = [
        ("Unseen $K$ ($N=32$)", df_cond[(df_cond["suite"] == "localhost_primary") & (df_cond["n_nodes"] == 32) & (df_cond["d_mesh"] == 4) & (df_cond["val_cap"].isin([1, 4, 0]))], PAL["sky"], "o"),
        ("Unseen scale ($N=64,128$)", df_cond[(df_cond["suite"].isin(["localhost_primary", "localhost_bridge_n64"])) & (df_cond["n_nodes"].isin([64, 128]))], PAL["blue"], "s"),
        ("Unseen netem delayed", df_cond[df_cond["suite"] == "netem_delayed"], PAL["green"], "^"),
    ]
    ax_c.plot([0, 100], [0, 100], "--", color=PAL["grey"], linewidth=0.9)
    all_yp, all_yt = [], []
    for hlab, hdf, hcol, hmk in held_sets:
        yp = np.clip(ic + sl * hdf["L_pub_at_K"].to_numpy(), 0, 1) * 100
        yt = hdf["total_delivery_success"].to_numpy() * 100
        all_yp.append(yp)
        all_yt.append(yt)
        ax_c.scatter(yp, yt, s=18, alpha=0.78, color=hcol, marker=hmk, edgecolors="white", linewidth=0.3, label=hlab)
    yp_c = np.concatenate(all_yp)
    yt_c = np.concatenate(all_yt)
    r_all = stats.pearsonr(yp_c, yt_c)[0]
    mae_all = np.mean(np.abs(yp_c - yt_c))
    ax_c.text(
        0.04,
        0.95,
        f"All held-out ($n={len(yt_c)}$)\n$r={r_all:.3f}$\nMAE $={mae_all:.1f}$ pp",
        transform=ax_c.transAxes,
        va="top",
        ha="left",
        fontsize=6.5,
        bbox=dict(boxstyle="round,pad=0.25", facecolor="white", edgecolor="#CBD5E1", alpha=0.9),
    )
    ax_c.set_xlim(0, 105)
    ax_c.set_ylim(0, 105)
    ax_c.set_xlabel("Frozen $L_{\\mathrm{pub}}(K)$ predicted delivery (%)")
    ax_c.set_ylabel("Observed delivery success (%)")
    ax_c.set_title("Stage B: zero-shot held-out prediction")
    ax_c.legend(loc="lower right", fontsize=5.9)
    panel_label(ax_c, "c")

    # --- Panel d: Engineering baseline comparison on ALL held-out conditions (within-capacity schedule ordering) ---
    ax_d = fig.add_subplot(gs[1, 1])
    clean_ax(ax_d)
    hb = df_bench[df_bench["cohort"] == "all_heldout_combined"]
    b_models = [
        ("curvature_L_pub_frozen_cal", "Curvature $L_{\\mathrm{pub}}(K)$", PAL["blue"]),
        ("baseline_poisson_queue", "Poisson queue", PAL["grey"]),
        ("baseline_rate_only", "Rate-only", PAL["orange"]),
        ("baseline_per_pub_clock_cv", "Per-pub CV + $K$", PAL["red"]),
    ]
    outs = [
        ("reject_rate", "Rejection\nrate"),
        ("total_delivery_success", "Delivery\nsuccess"),
        ("frac_reached_deadline", "Deadline\nreach"),
        ("useful_deliveries_per_kb", "Deliveries\nper kB"),
    ]
    xo = np.arange(len(outs))
    bw = 0.18
    off = (np.arange(len(b_models)) - (len(b_models) - 1) / 2.0) * bw
    for i_m, (mkey, mlab, mcol) in enumerate(b_models):
        vals = []
        for ocol, _ in outs:
            row = hb[(hb["outcome"] == ocol) & (hb["predictor"] == mkey)]
            vals.append(float(row["pairwise_sign_acc"].iloc[0]) * 100.0 if len(row) else np.nan)
        ax_d.bar(xo + off[i_m], vals, width=bw * 0.9, color=mcol, label=mlab, edgecolor="white", linewidth=0.3)
    ax_d.axhline(50.0, linestyle="--", color="#64748B", linewidth=0.8)
    ax_d.set_xticks(xo)
    ax_d.set_xticklabels([o[1] for o in outs], fontsize=6.5)
    ax_d.set_ylim(0, 118)
    ax_d.set_ylabel("Pairwise schedule-order acc. (%)")
    ax_d.set_title("Schedule ranking vs. baselines ($n=150$)")
    ax_d.legend(loc="upper center", ncol=2, fontsize=5.6, columnspacing=0.7)
    panel_label(ax_d, "d")

    out_pdf = out_dir / "figS14_gossipsub_capacity_scaling.pdf"
    fig.savefig(out_pdf, dpi=300)
    fig.savefig(out_dir / "figS14_gossipsub_capacity_scaling.png", dpi=220)
    plt.close(fig)
    return out_pdf


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate Supplementary Figures S12-S14")
    parser.add_argument("--copy-to", type=str, default="", help="Optional directory to copy vector PDFs into")
    args = parser.parse_args()

    paths = get_paths()
    out_dir = paths.output_figures_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    pdfs = []
    if (paths.data_dir / "exp1_alt_reference_models.csv").exists():
        pdfs.append(make_fig_s12_alt_refs(paths.data_dir, out_dir))
    if (paths.data_dir / "exp2_songbird_nbda_summary.csv").exists():
        pdfs.append(make_fig_s13_songbirds(paths.data_dir, out_dir))
    if (paths.data_dir / "exp3_gossipsub_capacity_summary.csv").exists():
        pdfs.append(make_fig_s14_gossipsub(paths.data_dir, out_dir))

    for p in pdfs:
        shutil.copy2(p, paths.figures_dir / p.name)
        if args.copy_to:
            dest = Path(args.copy_to)
            dest.mkdir(parents=True, exist_ok=True)
            shutil.copy2(p, dest / p.name)
        print(f"[Figures] Saved {p.name} -> {paths.figures_dir / p.name}")


if __name__ == "__main__":
    main()
