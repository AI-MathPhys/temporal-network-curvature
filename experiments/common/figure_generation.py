"""Publication-grade figure generation for the three physical & distributed experimental programmes.

Follows the house style of the Temporal Network Curvature manuscript (muted Okabe-Ito /
scientific palette, clean top/right despining, readable 8-9 pt typography at column width,
vector PDF export with embedded TrueType fonts).
"""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

PALETTE = {
    "navy": "#1B365D",
    "blue": "#2B6CB0",
    "teal": "#1D8A72",
    "amber": "#D97706",
    "brick": "#C0564B",
    "purple": "#7C3AED",
    "slate": "#64748B",
    "light_bg": "#F8FAFC",
    "grid": "#E2E8F0",
}


def apply_house_style() -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "font.size": 8.5,
        "axes.titlesize": 9.0,
        "axes.titleweight": "bold",
        "axes.labelsize": 8.5,
        "xtick.labelsize": 7.8,
        "ytick.labelsize": 7.8,
        "legend.fontsize": 7.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.linewidth": 0.8,
        "axes.edgecolor": "#334155",
        "axes.grid": True,
        "grid.color": "#E2E8F0",
        "grid.linewidth": 0.6,
        "grid.alpha": 0.75,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "savefig.dpi": 300,
    })


def build_three_programmes_figure(
    wireless_summary_path: Path,
    robotarium_summary_path: Path,
    gossipsub_summary_path: Path,
    output_pdf: Path,
    output_png: Path | None = None,
) -> Path:
    """Build Supplementary Figure S12 (6-panel 3x2 overview of the three experimental programmes)."""
    apply_house_style()
    w = json.loads(wireless_summary_path.read_text(encoding="utf-8"))
    r = json.loads(robotarium_summary_path.read_text(encoding="utf-8"))
    g = json.loads(gossipsub_summary_path.read_text(encoding="utf-8"))

    fig, axes = plt.subplots(3, 2, figsize=(7.2, 8.2), constrained_layout=True)

    # --- Panel a: FIT IoT-LAB Exp A (Synchronized vs Random vs Staggered) ---
    ax = axes[0, 0]
    is_live_hw = w.get("execution_mode") == "live_fit_iotlab_grenoble_m3"
    if is_live_hw and "exp_a_by_cell" in w:
        cells = w["exp_a_by_cell"]
        exp_a = w["exp_a_by_n_tx"]
        # Separate n=16 non-saturated (T=100,250ms) from the physical sink-saturation wall (T=50ms)
        group_labels = ["n = 4", "n = 8", "n = 16\n(T≥100ms)", "n = 16\n(T=50ms)"]
        x = np.arange(len(group_labels))
        width = 0.25
        for idx, (cond, label, color) in enumerate([
            ("synchronized", "Synchronized", PALETTE["brick"]),
            ("random_phase", "Random phase", PALETTE["amber"]),
            ("staggered", "Staggered", PALETTE["teal"]),
        ]):
            # Combine T=100 and T=250 at n=16 cleanly
            m16_unsat = 0.5 * (
                cells["n16_T100"][cond]["delivery_fraction_mean"]
                + cells["n16_T250"][cond]["delivery_fraction_mean"]
            ) * 100.0
            e16_unsat = 0.5 * np.hypot(
                cells["n16_T100"][cond]["delivery_fraction_ci_half"],
                cells["n16_T250"][cond]["delivery_fraction_ci_half"],
            ) * 100.0
            means = [
                exp_a["4"][cond]["delivery_fraction_mean"] * 100.0,
                exp_a["8"][cond]["delivery_fraction_mean"] * 100.0,
                m16_unsat,
                cells["n16_T50"][cond]["delivery_fraction_mean"] * 100.0,
            ]
            errs = [
                exp_a["4"][cond]["delivery_fraction_ci_half"] * 100.0,
                exp_a["8"][cond]["delivery_fraction_ci_half"] * 100.0,
                e16_unsat,
                cells["n16_T50"][cond]["delivery_fraction_ci_half"] * 100.0,
            ]
            ax.bar(x + (idx - 1) * width, means, width, yerr=errs, capsize=2.2,
                   color=color, edgecolor="white", linewidth=0.5, label=label, zorder=3)
        ax.axvline(2.5, color="#94A3B8", linestyle=":", linewidth=0.9, zorder=1)
        ax.text(3.0, 56, "sink\nsat.", ha="center", va="bottom", fontsize=6.8, color="#64748B", style="italic")
        ax.set_xticks(x)
        ax.set_xticklabels(group_labels, fontsize=7.3)
    else:
        exp_a = w["exp_a_by_n_tx"]
        n_list = sorted(int(k) for k in exp_a.keys())
        x = np.arange(len(n_list))
        width = 0.25
        for idx, (cond, label, color) in enumerate([
            ("synchronized", "Synchronized", PALETTE["brick"]),
            ("random_phase", "Random phase", PALETTE["amber"]),
            ("staggered", "Staggered", PALETTE["teal"]),
        ]):
            means = [exp_a[str(n)][cond]["delivery_fraction_mean"] * 100.0 for n in n_list]
            errs = [exp_a[str(n)][cond]["delivery_fraction_ci_half"] * 100.0 for n in n_list]
            ax.bar(x + (idx - 1) * width, means, width, yerr=errs, capsize=2.5,
                   color=color, edgecolor="white", linewidth=0.5, label=label, zorder=3)
        ax.set_xticks(x)
        ax.set_xticklabels([f"n = {n}" for n in n_list])
    ax.set_ylabel("Packet delivery (%)")
    ax.set_ylim(0, 122)
    title_a = (
        "a  IoT-LAB M3 Exp A: phase control (live)"
        if is_live_hw
        else "a  Wireless Exp A: identical clocks, phase control"
    )
    ax.set_title(title_a, loc="left")
    ax.legend(frameon=False, loc="upper center", ncol=3, handlelength=1.1, columnspacing=0.8)

    # --- Panel b: FIT IoT-LAB Exp B (Curvature-guided vs baselines: Unique deliveries per Joule) ---
    ax = axes[0, 1]
    exp_b = w["exp_b_policies"]
    if "strength_round_robin" in exp_b:
        pols = ["persistent", "uniform_random", "round_robin", "strength_round_robin", "curvature_guided"]
        pol_labels = ["Persistent", "Uniform\nrand.", "Round\nrobin", "Strength\nRR", "Curvature-\nguided"]
        pol_colors = [PALETTE["brick"], PALETTE["slate"], PALETTE["amber"], PALETTE["blue"], PALETTE["navy"]]
    else:
        pols = ["persistent", "uniform_random", "round_robin", "curvature_guided"]
        pol_labels = ["Persistent", "Uniform\nrandom", "Round\nrobin", "Curvature-\nguided"]
        pol_colors = [PALETTE["brick"], PALETTE["slate"], PALETTE["amber"], PALETTE["navy"]]
    eff_means = [exp_b[p]["deliveries_per_joule_mean"] for p in pols]
    eff_errs = [exp_b[p]["deliveries_per_joule_ci_half"] for p in pols]
    xp = np.arange(len(pols))
    bars = ax.bar(xp, eff_means, width=0.58, yerr=eff_errs, capsize=2.5,
                  color=pol_colors, edgecolor="white", linewidth=0.6, zorder=3)
    for bar, val in zip(bars, eff_means):
        ax.text(bar.get_x() + bar.get_width() / 2.0, val + max(eff_errs) * 1.15 + max(eff_means) * 0.02,
                f"{val:.2f}" if is_live_hw else f"{val:.1f}",
                ha="center", va="bottom", fontsize=7.1, fontweight="bold", color="#1E293B")
    if is_live_hw and "exp_b_prediction_calibration" in w:
        cal_hw = w["exp_b_prediction_calibration"]
        ax.text(
            0.03, 0.96,
            f"Frozen pred. r = {cal_hw['r']:.4f}\nMAE = {cal_hw['mae']:.3f} deliv/msg",
            transform=ax.transAxes, va="top", ha="left", fontsize=7.0,
            bbox=dict(boxstyle="round,pad=0.25", facecolor="white", edgecolor="#CBD5E1", alpha=0.92),
        )
    ax.set_xticks(xp)
    ax.set_xticklabels(pol_labels)
    ax.set_ylabel("Unique deliveries / J (OML)" if is_live_hw else "Unique deliveries / J")
    ax.set_ylim(0, max(eff_means) * (1.36 if is_live_hw else 1.26))
    title_b = (
        "b  IoT-LAB M3 Exp B: energy efficiency (live)"
        if is_live_hw
        else "b  Wireless Exp B: energy efficiency (pre-deploy)"
    )
    ax.set_title(title_b, loc="left")

    # --- Panel c: Robotarium Empirical Response Curves (Task A vs Task B) ---
    ax = axes[1, 0]
    curves = r["response_curves"]
    c_vals = np.array(curves["c_values"], dtype=float)
    ax.plot(c_vals, np.array(curves["task_a_theory"]) * 100, "-o", ms=4, color=PALETTE["blue"],
            label="Task A: single cue (concave)")
    ax.plot(c_vals, np.array(curves["task_b_theory"]) * 100, "-s", ms=4, color=PALETTE["amber"],
            label="Task B: Gaussian obs. (S-shaped)")
    if "task_a_empirical" in curves and "task_b_empirical" in curves:
        ax.scatter(c_vals, np.array(curves["task_a_empirical"]) * 100, s=18, facecolors="none",
                   edgecolors=PALETTE["navy"], linewidths=1.0, zorder=5)
        ax.scatter(c_vals, np.array(curves["task_b_empirical"]) * 100, s=18, facecolors="none",
                   edgecolors=PALETTE["brick"], linewidths=1.0, zorder=5)
    ax.set_xlabel("Encounters with informed partner(s), c")
    ax.set_ylabel("Information acquisition (%)")
    ax.set_ylim(-4, 108)
    ax.set_title("c  Robotarium: empirical response curvature", loc="left")
    ax.legend(frameon=False, loc="lower right")

    # --- Panel d: Robotarium 2x2 Physical Navigation Reversal (360 official simulator trials) ---
    ax = axes[1, 1]
    fact = r["factorial_summary"]
    orgs = ["persistent", "random", "rotating"]
    org_labels = ["Persistent", "Random", "Rotating"]
    xo = np.arange(len(orgs))
    w_bar = 0.34
    a_means = [fact["single_cue"][o]["arrival_fraction_mean"] * 100 for o in orgs]
    a_errs = [fact["single_cue"][o]["arrival_fraction_ci_half"] * 100 for o in orgs]
    b_means = [fact["uncertain_evidence"][o]["arrival_fraction_mean"] * 100 for o in orgs]
    b_errs = [fact["uncertain_evidence"][o]["arrival_fraction_ci_half"] * 100 for o in orgs]
    ax.bar(xo - w_bar / 2, a_means, w_bar, yerr=a_errs, capsize=2.5,
           color=PALETTE["blue"], edgecolor="white", label="Task A (single cue)", zorder=3)
    ax.bar(xo + w_bar / 2, b_means, w_bar, yerr=b_errs, capsize=2.5,
           color=PALETTE["amber"], edgecolor="white", label="Task B (uncertain obs.)", zorder=3)
    ax.set_xticks(xo)
    ax.set_xticklabels(org_labels)
    ax.set_ylabel("Physical target arrival (%)")
    ax.set_ylim(0, 112)
    ax.set_title("d  Robotarium: physical navigation reversal (n = 360)", loc="left")
    ax.legend(frameon=False, loc="upper left")

    # --- Panel e: GossipSub Capacity-Dependent Admission (Frozen Prediction vs Observed) ---
    ax = axes[2, 0]
    cal_pts = g["holdout_prediction_points"]
    pred_x = np.array([pt["predicted_admit"] * 100 for pt in cal_pts])
    obs_y = np.array([pt["observed_admit"] * 100 for pt in cal_pts])
    sched_colors = {
        "bursty": PALETTE["brick"],
        "regular": PALETTE["slate"],
        "synchronized": PALETTE["purple"],
        "staggered": PALETTE["amber"],
        "curvature_guided": PALETTE["teal"],
    }
    ax.plot([0, 102], [0, 102], "--", color="#94A3B8", linewidth=1.0, zorder=1)
    for sched, col in sched_colors.items():
        pts = [pt for pt in cal_pts if pt["schedule"] == sched]
        if pts:
            ax.scatter(
                [pt["predicted_admit"] * 100 for pt in pts],
                [pt["observed_admit"] * 100 for pt in pts],
                s=28, color=col, alpha=0.88, edgecolor="white", linewidth=0.4,
                label=sched.replace("_", " ").capitalize(), zorder=4,
            )
    diag = g["holdout_calibration"]
    ax.text(
        0.04, 0.94,
        f"Held-out r = {diag['r']:.3f}\nMAE = {diag['mae'] * 100:.2f} pp\nSign acc. = {diag['sign_accuracy'] * 100:.1f}%",
        transform=ax.transAxes, va="top", ha="left", fontsize=7.5,
        bbox=dict(boxstyle="round,pad=0.3", facecolor="white", edgecolor="#CBD5E1", alpha=0.92),
    )
    ax.set_xlabel("Frozen predicted admission, 1 - L_recv(K) (%)")
    ax.set_ylabel("Observed go-libp2p admission (%)")
    ax.set_xlim(0, 104)
    ax.set_ylim(0, 104)
    ax.set_title("e  GossipSub v1.1: held-out capacity transfer", loc="left")
    ax.legend(frameon=False, loc="lower right", fontsize=6.8)

    # --- Panel f: GossipSub Fixed-Budget Control (Curvature-Guided vs Baselines) ---
    ax = axes[2, 1]
    ctrl = g["control_comparison_k2"]
    c_scheds = ["bursty", "synchronized", "regular", "staggered", "curvature_guided"]
    c_labels = ["Bursty", "Sync.", "Regular", "Staggered", "Curvature-\nguided"]
    c_cols = [PALETTE["brick"], PALETTE["purple"], PALETTE["slate"], PALETTE["amber"], PALETTE["teal"]]
    reach_m = [ctrl[s]["deadline_reach_mean"] * 100 for s in c_scheds]
    reach_e = [ctrl[s]["deadline_reach_ci_half"] * 100 for s in c_scheds]
    xc = np.arange(len(c_scheds))
    bars = ax.bar(xc, reach_m, width=0.60, yerr=reach_e, capsize=2.5,
                  color=c_cols, edgecolor="white", linewidth=0.5, zorder=3)
    for bar, val in zip(bars, reach_m):
        ax.text(bar.get_x() + bar.get_width() / 2.0, val + max(reach_e) * 1.2 + 1.2,
                f"{val:.1f}%", ha="center", va="bottom", fontsize=7.0, fontweight="bold", color="#1E293B")
    ax.set_xticks(xc)
    ax.set_xticklabels(c_labels)
    ax.set_ylabel("Deadline reach (%)")
    ax.set_ylim(0, 114)
    ax.set_title("f  GossipSub v1.1 (K = 2, WAN): fixed-budget control", loc="left")

    output_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output_pdf, bbox_inches="tight")
    if output_png is not None:
        output_png.parent.mkdir(parents=True, exist_ok=True)
        fig.savefig(output_png, dpi=220, bbox_inches="tight")
    plt.close(fig)
    return output_pdf


def build_wireless_followups_figure(
    wireless_hw_summary_path: Path,
    output_pdf: Path,
    output_png: Path | None = None,
) -> Path:
    """Build Supplementary Figure S16 (2x2 live Grenoble M3 follow-ups: burst interference & 2-hop forwarding)."""
    apply_house_style()
    w = json.loads(wireless_hw_summary_path.read_text(encoding="utf-8"))
    b2 = w["exp_b2_burst"]
    b3 = w["exp_b3_twohop"]

    fig, axes = plt.subplots(2, 2, figsize=(7.2, 5.7), constrained_layout=True)

    # --- Panel a: Exp B2 (physical co-channel burst interference) unique deliveries / J ---
    ax = axes[0, 0]
    pols2 = ["persistent", "uniform_random", "round_robin", "strength_round_robin", "curvature_guided"]
    lbls2 = ["Persistent", "Uniform\nrand.", "Round\nrobin", "Strength\nRR", "Curvature-\nguided"]
    cols2 = [PALETTE["brick"], PALETTE["slate"], PALETTE["amber"], PALETTE["blue"], PALETTE["navy"]]
    eff2 = [b2["policies"][p]["deliveries_per_joule_mean"] for p in pols2]
    err2 = [b2["policies"][p]["deliveries_per_joule_ci_half"] for p in pols2]
    x2 = np.arange(len(pols2))
    bars = ax.bar(x2, eff2, width=0.58, yerr=err2, capsize=2.5, color=cols2, edgecolor="white", linewidth=0.6, zorder=3)
    for bar, val, err in zip(bars, eff2, err2):
        ax.text(bar.get_x() + bar.get_width() / 2.0, val + err + 0.18, f"{val:.2f}",
                ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#1E293B")
    ax.text(
        0.03, 0.96,
        "+21.7% vs RR (P = 1.3e-4)\n+21.9% L2 ACK/tx vs SRR (P = 8.3e-7)",
        transform=ax.transAxes, va="top", ha="left", fontsize=6.9,
        bbox=dict(boxstyle="round,pad=0.25", facecolor="white", edgecolor="#CBD5E1", alpha=0.92),
    )
    ax.set_xticks(x2)
    ax.set_xticklabels(lbls2)
    ax.set_ylabel("Unique deliveries / J (OML)")
    ax.set_ylim(0, max(eff2) * 1.44)
    ax.set_title("a  Exp B2: burst load (77.7% trans. links)", loc="left")

    # --- Panel b: Quiet (Exp B1) vs physical burst (Exp B2) frozen prediction vs observed ---
    ax = axes[0, 1]
    pts1 = w["exp_b_calibration_points"]
    pts2 = b2["calibration_points"]
    cal1 = w["exp_b_prediction_calibration"]
    cal2 = b2["prediction_calibration"]
    ax.plot([0, 10.5], [0, 10.5], "--", color="#94A3B8", linewidth=1.0, zorder=1, label="Independent-attempt y = x")
    ax.scatter(
        [p["predicted"] for p in pts1], [p["observed"] for p in pts1],
        s=32, color=PALETTE["teal"], edgecolor="white", linewidth=0.5, zorder=4,
        label=f"Quiet ch. 26 (B1: r={cal1['r']:.4f}, slope={cal1['slope']:.2f})",
    )
    ax.scatter(
        [p["predicted"] for p in pts2], [p["observed"] for p in pts2],
        s=36, marker="s", color=PALETTE["brick"], edgecolor="white", linewidth=0.5, zorder=5,
        label=f"Burst load (B2: r={cal2['r']:.3f}, slope={cal2['slope']:.2f})",
    )
    ax.set_xlabel("Frozen independent-attempt prediction (uniq./msg)")
    ax.set_ylabel("Observed AT86RF231 delivery (uniq./msg)")
    ax.set_xlim(0, 10.5)
    ax.set_ylim(0, 10.5)
    ax.set_title("b  Physical burst departure from independence", loc="left")
    ax.legend(frameon=True, facecolor="white", edgecolor="#CBD5E1", framealpha=0.92, loc="upper left", fontsize=6.8)

    # --- Panel c: Exp B3 (live physical 2-hop forwarding) Hop-1 vs Hop-2-only stacked decomposition ---
    ax = axes[1, 0]
    pols3 = ["persistent", "uniform_random", "round_robin", "curvature_1hop", "curvature_2hop"]
    lbls3 = ["Persistent", "Uniform\nrand.", "Round\nrobin", "Curv.\n1-hop", "Curv.\n2-hop"]
    h1_m = np.array([b3["policies"][p]["hop1_unique_per_msg_mean"] for p in pols3])
    h2_m = np.array([b3["policies"][p]["hop2_only_unique_per_msg_mean"] for p in pols3])
    tot_e = np.array([b3["policies"][p]["total_unique_per_msg_ci_half"] for p in pols3])
    x3 = np.arange(len(pols3))
    ax.bar(x3, h1_m, width=0.56, color=PALETTE["navy"], edgecolor="white", linewidth=0.5, label="Hop-1 direct", zorder=3)
    ax.bar(x3, h2_m, width=0.56, bottom=h1_m, yerr=tot_e, capsize=2.5,
           color=PALETTE["teal"], edgecolor="white", linewidth=0.5, label="Hop-2 relayed only", zorder=3)
    for xi, t_val, h2_val, e_val in zip(x3, h1_m + h2_m, h2_m, tot_e):
        ax.text(xi, t_val + e_val + 0.22, f"{t_val:.2f}", ha="center", va="bottom",
                fontsize=7.2, fontweight="bold", color="#1E293B")
        ax.text(xi, (t_val - h2_val / 2.0), f"+{h2_val:.2f}", ha="center", va="center",
                fontsize=6.6, fontweight="bold", color="white")
    ax.set_xticks(x3)
    ax.set_xticklabels(lbls3)
    ax.set_ylabel("Unique nodes reached / message")
    ax.set_ylim(0, max(h1_m + h2_m + tot_e) * 1.25)
    ax.set_title("c  Exp B3: live 2-hop corridor spreading (B = 3)", loc="left")
    ax.legend(frameon=False, loc="upper left", ncol=2, handlelength=1.1, columnspacing=0.8)

    # --- Panel d: Exp B3 real OML 2-hop energy efficiency ---
    ax = axes[1, 1]
    cols3 = [PALETTE["brick"], PALETTE["slate"], PALETTE["amber"], PALETTE["blue"], PALETTE["teal"]]
    eff3 = [b3["policies"][p]["deliveries_per_joule_mean"] for p in pols3]
    err3 = [b3["policies"][p]["deliveries_per_joule_ci_half"] for p in pols3]
    bars3 = ax.bar(x3, eff3, width=0.56, yerr=err3, capsize=2.5, color=cols3, edgecolor="white", linewidth=0.6, zorder=3)
    for bar, val, err in zip(bars3, eff3, err3):
        ax.text(bar.get_x() + bar.get_width() / 2.0, val + err + 0.24, f"{val:.2f}",
                ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#1E293B")
    cal3 = b3["prediction_calibration"]
    ax.text(
        0.03, 0.96,
        f"Frozen 2-hop pred. r = {cal3['r']:.3f}\nSign acc. = {cal3['sign_accuracy']*100:.1f}%\n32,603 live hop-2 RX frames",
        transform=ax.transAxes, va="top", ha="left", fontsize=6.9,
        bbox=dict(boxstyle="round,pad=0.25", facecolor="white", edgecolor="#CBD5E1", alpha=0.92),
    )
    ax.set_xticks(x3)
    ax.set_xticklabels(lbls3)
    ax.set_ylabel("Unique 2-hop deliveries / J (OML)")
    ax.set_ylim(0, max(eff3) * 1.40)
    ax.set_title("d  Exp B3: 2-hop energy efficiency (live)", loc="left")

    output_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output_pdf, bbox_inches="tight")
    if output_png is not None:
        output_png.parent.mkdir(parents=True, exist_ok=True)
        fig.savefig(output_png, dpi=220, bbox_inches="tight")
    plt.close(fig)
    return output_pdf
