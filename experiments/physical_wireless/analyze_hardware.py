"""Analyze LIVE FIT IoT-LAB Grenoble M3 hardware Experiments A & B.

Ingests real serial telemetry CSVs, hardware OML voltage/current/power integrations,
SHA-256 frozen prediction locks, and attempt-level EventRecord streams from
``experiments/physical_wireless/results_hardware/`` and writes
``wireless_hardware_summary.json``.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd

from experiments.common.prediction_lock import verify_prediction_artifact
from experiments.common.statistics import calibration_diagnostics, paired_wilcoxon_summary


def mean_and_ci_half(vals: np.ndarray) -> tuple[float, float]:
    arr = np.asarray(vals, dtype=np.float64)
    arr = arr[~np.isnan(arr)]
    if arr.size == 0:
        return 0.0, 0.0
    m = float(arr.mean())
    se = float(arr.std(ddof=1) / np.sqrt(arr.size)) if arr.size > 1 else 0.0
    return m, 1.96 * se


def analyze_hardware(hw_dir: Path) -> dict[str, Any]:
    df_a = pd.read_csv(hw_dir / "hw_exp_a_trials.csv")
    meta_a = json.loads((hw_dir / "hw_exp_a_meta.json").read_text(encoding="utf-8"))
    df_b = pd.read_csv(hw_dir / "hw_exp_b_trials.csv")
    meta_b = json.loads((hw_dir / "hw_exp_b_meta.json").read_text(encoding="utf-8"))

    # --- Verify all per-topology SHA-256 frozen prediction locks ---
    lock_results: list[dict[str, Any]] = []
    all_locks_ok = True
    for m in meta_b:
        t_idx = int(m["topology_idx"])
        lock_path = hw_dir / f"hw_exp_b_topo{t_idx}_frozen_lock.json"
        ok, env = verify_prediction_artifact(lock_path)
        all_locks_ok = all_locks_ok and ok
        lock_results.append({
            "topology_idx": t_idx,
            "iotlab_exp_id": int(m["iotlab_exp_id"]),
            "tx_power_dbm": int(m["tx_power_dbm"]),
            "idle_power_mw_per_node": float(m["idle_power_mw_per_node"]),
            "sha256_verified": ok,
            "sha256": env["payload_sha256"],
        })

    # --- Audit attempt-level EventRecord stream (retains failed & delivered physical RF attempts) ---
    ev_path = hw_dir / "hw_exp_b_events_sample.jsonl"
    ev_total = 0
    ev_ok = 0
    ev_fail = 0
    if ev_path.exists():
        with ev_path.open("r", encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    rec = json.loads(line)
                    ev_total += 1
                    if rec.get("delivered"):
                        ev_ok += 1
                    else:
                        ev_fail += 1

    # --- Live Experiment A summary ---
    df_a["active_delivery_fraction"] = df_a["delivered_at_sink"] / df_a["queued_packets"].clip(lower=1)
    df_a["active_deliv_per_j"] = df_a["delivered_at_sink"] / df_a["energy_total_j"].clip(lower=1e-6)
    full_part_trials = int((df_a["active_tx_reporting"] == df_a["n_tx"]).sum())

    exp_a_by_n: dict[str, Any] = {}
    for n_tx, g_n in df_a.groupby("n_tx"):
        exp_a_by_n[str(int(n_tx))] = {}
        for cond, g_c in g_n.groupby("condition"):
            m_del, ci_del = mean_and_ci_half(g_c["active_delivery_fraction"].to_numpy())
            m_raw, ci_raw = mean_and_ci_half(g_c["delivery_fraction"].to_numpy())
            m_ack, ci_ack = mean_and_ci_half(g_c["l2_ack_fraction"].to_numpy())
            m_eff, ci_eff = mean_and_ci_half(g_c["active_deliv_per_j"].to_numpy())
            exp_a_by_n[str(int(n_tx))][str(cond)] = {
                "n_trials": int(len(g_c)),
                "delivery_fraction_mean": m_del,
                "delivery_fraction_ci_half": ci_del,
                "raw_delivery_fraction_mean": m_raw,
                "raw_delivery_fraction_ci_half": ci_raw,
                "l2_ack_fraction_mean": m_ack,
                "l2_ack_fraction_ci_half": ci_ack,
                "l2_fail_rate_mean": float(g_c["l2_fail_rate"].mean()),
                "deliveries_per_joule_mean": m_eff,
                "deliveries_per_joule_ci_half": ci_eff,
                "mean_power_w": float(g_c["mean_power_w"].mean()),
                "mean_energy_total_j": float(g_c["energy_total_j"].mean()),
            }

    exp_a_by_cell: dict[str, Any] = {}
    for (n_tx, period_ms), g_cell in df_a.groupby(["n_tx", "period_ms"]):
        key = f"n{int(n_tx)}_T{int(period_ms)}"
        exp_a_by_cell[key] = {}
        for cond, g_c in g_cell.groupby("condition"):
            m_del, ci_del = mean_and_ci_half(g_c["active_delivery_fraction"].to_numpy())
            m_eff, ci_eff = mean_and_ci_half(g_c["active_deliv_per_j"].to_numpy())
            exp_a_by_cell[key][str(cond)] = {
                "n_trials": int(len(g_c)),
                "delivery_fraction_mean": m_del,
                "delivery_fraction_ci_half": ci_del,
                "l2_ack_fraction_mean": float(g_c["l2_ack_fraction"].mean()),
                "l2_fail_rate_mean": float(g_c["l2_fail_rate"].mean()),
                "deliveries_per_joule_mean": m_eff,
                "deliveries_per_joule_ci_half": ci_eff,
                "mean_power_w": float(g_c["mean_power_w"].mean()),
            }

    piv_a = df_a.pivot_table(
        index=["n_tx", "period_ms", "rep_idx"],
        columns="condition",
        values=["active_delivery_fraction", "delivery_fraction", "l2_ack_fraction", "l2_fail_rate", "active_deliv_per_j"],
    )
    a_paired_del = paired_wilcoxon_summary(
        piv_a[("active_delivery_fraction", "staggered")].to_numpy(),
        piv_a[("active_delivery_fraction", "synchronized")].to_numpy(),
    )
    a_paired_ack = paired_wilcoxon_summary(
        piv_a[("l2_ack_fraction", "staggered")].to_numpy(),
        piv_a[("l2_ack_fraction", "synchronized")].to_numpy(),
    )
    a_paired_eff = paired_wilcoxon_summary(
        piv_a[("active_deliv_per_j", "staggered")].to_numpy(),
        piv_a[("active_deliv_per_j", "synchronized")].to_numpy(),
    )
    a_paired_vs_rand = paired_wilcoxon_summary(
        piv_a[("active_delivery_fraction", "staggered")].to_numpy(),
        piv_a[("active_delivery_fraction", "random_phase")].to_numpy(),
    )

    # Non-saturated operating regime (excluding physical single-sink saturation wall n=16, T=50ms)
    df_a_unsat = df_a[~((df_a["n_tx"] == 16) & (df_a["period_ms"] == 50))]
    piv_a_unsat = df_a_unsat.pivot_table(
        index=["n_tx", "period_ms", "rep_idx"],
        columns="condition",
        values=["active_delivery_fraction", "active_deliv_per_j"],
    )
    a_unsat_del = paired_wilcoxon_summary(
        piv_a_unsat[("active_delivery_fraction", "staggered")].to_numpy(),
        piv_a_unsat[("active_delivery_fraction", "synchronized")].to_numpy(),
    )
    a_unsat_eff = paired_wilcoxon_summary(
        piv_a_unsat[("active_deliv_per_j", "staggered")].to_numpy(),
        piv_a_unsat[("active_deliv_per_j", "synchronized")].to_numpy(),
    )

    # --- Live Experiment B summary ---
    link_stats = []
    tot_active_links = 0
    tot_inter_links = 0
    for m in meta_b:
        p_mat = np.asarray(m["P_hat"], dtype=np.float64)
        np.fill_diagonal(p_mat, 0.0)
        pos = p_mat[p_mat > 0.02]
        inter = p_mat[(p_mat >= 0.10) & (p_mat <= 0.85)]
        tot_active_links += int(pos.size)
        tot_inter_links += int(inter.size)
        link_stats.append({
            "topology_idx": int(m["topology_idx"]),
            "iotlab_exp_id": int(m["iotlab_exp_id"]),
            "tx_power_dbm": int(m["tx_power_dbm"]),
            "n_active_links": int(pos.size),
            "n_intermediate_links": int(inter.size),
            "mean_active_p": float(pos.mean()) if pos.size else 0.0,
        })

    exp_b_policies: dict[str, Any] = {}
    for pol, g_p in df_b.groupby("policy"):
        m_u, ci_u = mean_and_ci_half(g_p["unique_deliveries_per_msg"].to_numpy())
        m_e, ci_e = mean_and_ci_half(g_p["deliveries_per_joule"].to_numpy())
        exp_b_policies[str(pol)] = {
            "n_blocks": int(len(g_p)),
            "n_topologies": int(g_p["topology_idx"].nunique()),
            "unique_deliveries_per_msg_mean": m_u,
            "unique_deliveries_per_msg_ci_half": ci_u,
            "predicted_unique_per_msg_mean": float(g_p["predicted_unique_per_msg"].mean()),
            "mean_prediction_error_unique": float(g_p["prediction_error_unique"].mean()),
            "physical_reach_fraction_mean": float(g_p["physical_reach_fraction"].mean()),
            "deliveries_per_joule_mean": m_e,
            "deliveries_per_joule_ci_half": ci_e,
            "mean_energy_total_j": float(g_p["energy_total_j"].mean()),
            "mean_power_w": float(g_p["mean_power_w"].mean()),
            "mean_offered_tx": float(g_p["offered_transmissions"].mean()),
            "sent_confirmed_frac": float((g_p["sent_confirmed"] / g_p["offered_transmissions"]).mean()),
        }

    exp_b_by_topology: dict[str, Any] = {}
    for t_idx, g_t in df_b.groupby("topology_idx"):
        exp_b_by_topology[str(int(t_idx))] = {}
        for pol, g_p in g_t.groupby("policy"):
            exp_b_by_topology[str(int(t_idx))][str(pol)] = {
                "unique_deliveries_per_msg_mean": float(g_p["unique_deliveries_per_msg"].mean()),
                "predicted_unique_per_msg_mean": float(g_p["predicted_unique_per_msg"].mean()),
                "deliveries_per_joule_mean": float(g_p["deliveries_per_joule"].mean()),
            }

    piv_b_eff = df_b.pivot_table(index=["topology_idx", "block_idx"], columns="policy", values="deliveries_per_joule")
    piv_b_uniq = df_b.pivot_table(index=["topology_idx", "block_idx"], columns="policy", values="unique_deliveries_per_msg")

    b_contrasts: dict[str, Any] = {}
    for base_pol in ["persistent", "uniform_random", "round_robin", "strength_round_robin"]:
        if base_pol in piv_b_eff.columns:
            b_contrasts[f"curvature_vs_{base_pol}_deliv_per_j"] = paired_wilcoxon_summary(
                piv_b_eff["curvature_guided"].to_numpy(), piv_b_eff[base_pol].to_numpy()
            )
            b_contrasts[f"curvature_vs_{base_pol}_unique"] = paired_wilcoxon_summary(
                piv_b_uniq["curvature_guided"].to_numpy(), piv_b_uniq[base_pol].to_numpy()
            )

    cell_means = (
        df_b.groupby(["topology_idx", "policy"], as_index=False)[
            ["predicted_unique_per_msg", "unique_deliveries_per_msg"]
        ].mean()
    )
    cal_b = calibration_diagnostics(
        cell_means["predicted_unique_per_msg"].to_numpy(),
        cell_means["unique_deliveries_per_msg"].to_numpy(),
    )

    summary = {
        "programme": "fit_iotlab_physical_wireless",
        "execution_mode": "live_fit_iotlab_grenoble_m3",
        "site": "grenoble",
        "hardware": "IoT-LAB M3 (STM32F103REY + AT86RF231 IEEE 802.15.4, RIOT OS 2022.07 unmodified GNRC MAC)",
        "hardware_status": "Live physical FIT IoT-LAB Grenoble M3 hardware execution complete with real OML power traces",
        "exp_a_iotlab_exp_id": int(meta_a["iotlab_exp_id"]),
        "exp_a_n_active_nodes": 1 + len(meta_a["tx_nodes"]),
        "exp_a_oml_nodes_monitored": int(meta_a["oml_nodes_monitored_idle"]),
        "exp_a_idle_power_w_total": float(meta_a["idle_power_w_total"]),
        "exp_a_idle_power_mw_per_node": float(meta_a["idle_power_mw_per_node"]),
        "exp_a_total_trials": int(len(df_a)),
        "exp_a_full_participation_trials": full_part_trials,
        "exp_a_by_n_tx": exp_a_by_n,
        "exp_a_by_cell": exp_a_by_cell,
        "exp_a_staggered_vs_synchronized_delivery": a_paired_del,
        "exp_a_staggered_vs_synchronized_l2_ack": a_paired_ack,
        "exp_a_staggered_vs_synchronized_energy_eff": a_paired_eff,
        "exp_a_staggered_vs_random_delivery": a_paired_vs_rand,
        "exp_a_unsat_staggered_vs_synchronized_delivery": a_unsat_del,
        "exp_a_unsat_staggered_vs_synchronized_energy_eff": a_unsat_eff,
        "exp_b_iotlab_exp_ids": [int(m["iotlab_exp_id"]) for m in meta_b],
        "exp_b_n_topologies": len(meta_b),
        "exp_b_distinct_m3_boards": 16 * len(meta_b),
        "exp_b_total_runs": int(len(df_b)),
        "exp_b_total_transmissions": int(df_b["offered_transmissions"].sum()),
        "exp_b_sent_confirmed_all": bool((df_b["sent_confirmed"] == df_b["offered_transmissions"]).all()),
        "exp_b_oml_coverage_all": bool((df_b["oml_nodes_monitored"] == 16).all()),
        "exp_b_prediction_locks_all_verified": all_locks_ok,
        "exp_b_prediction_locks": lock_results,
        "exp_b_link_topology_stats": {
            "total_active_links": tot_active_links,
            "total_intermediate_links_0p10_0p85": tot_inter_links,
            "per_topology": link_stats,
        },
        "exp_b_policies": exp_b_policies,
        "exp_b_by_topology": exp_b_by_topology,
        "exp_b_contrasts": b_contrasts,
        "exp_b_prediction_calibration": cal_b,
        "event_schema_audit": {
            "n_total": ev_total,
            "n_success": ev_ok,
            "n_failure": ev_fail,
            "failure_rate": ev_fail / max(1, ev_total),
            "retains_failures": ev_fail > 0,
        },
    }

    out_path = hw_dir / "wireless_hardware_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Analyze live FIT IoT-LAB Grenoble M3 hardware results")
    parser.add_argument(
        "--hw-dir",
        type=Path,
        default=Path(__file__).parent / "results_hardware",
    )
    args = parser.parse_args()
    summary = analyze_hardware(args.hw_dir)
    print(f"Wrote live hardware summary -> {args.hw_dir / 'wireless_hardware_summary.json'}")
    a_d = summary["exp_a_staggered_vs_synchronized_delivery"]
    a_e = summary["exp_a_staggered_vs_synchronized_energy_eff"]
    print(
        f"  Live Exp A (EXP_ID={summary['exp_a_iotlab_exp_id']}, n={summary['exp_a_total_trials']}, "
        f"full_part={summary['exp_a_full_participation_trials']}/{summary['exp_a_total_trials']}): "
        f"Staggered - Sync = +{a_d['mean_diff']*100:.2f} pp (p={a_d['wilcoxon_p']:.2e}), "
        f"+{a_e['mean_diff']:.2f} deliv/J (p={a_e['wilcoxon_p']:.2e})"
    )
    for pol in ["persistent", "uniform_random", "round_robin", "strength_round_robin", "curvature_guided"]:
        if pol in summary["exp_b_policies"]:
            p = summary["exp_b_policies"][pol]
            print(
                f"  Live Exp B {pol:21s}: {p['unique_deliveries_per_msg_mean']:.3f} uniq/msg "
                f"(pred={p['predicted_unique_per_msg_mean']:.3f}), {p['deliveries_per_joule_mean']:.2f} deliv/J"
            )
    cal = summary["exp_b_prediction_calibration"]
    print(
        f"  Live Exp B calibration (20 cells): r={cal['r']:.4f}, MAE={cal['mae']:.4f}, "
        f"slope={cal['slope']:.3f}, sign_acc={cal['sign_accuracy']*100:.1f}%"
    )


if __name__ == "__main__":
    main()
