"""Analyze LIVE FIT IoT-LAB Grenoble M3 hardware Experiments A, B1, B2 (burst), and B3 (2-hop).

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


def _verify_locks(hw_dir: Path, meta_list: list[dict[str, Any]], prefix: str) -> tuple[bool, list[dict[str, Any]]]:
    lock_results: list[dict[str, Any]] = []
    all_ok = True
    for m in meta_list:
        t_idx = int(m["topology_idx"])
        lock_path = hw_dir / f"{prefix}_topo{t_idx}_frozen_lock.json"
        ok, env = verify_prediction_artifact(lock_path)
        all_ok = all_ok and ok
        lock_results.append({
            "topology_idx": t_idx,
            "iotlab_exp_id": int(m["iotlab_exp_id"]),
            "idle_power_mw_per_node": float(m["idle_power_mw_per_node"]),
            "sha256_verified": ok,
            "sha256": env["payload_sha256"],
        })
    return all_ok, lock_results


def _audit_jsonl(ev_path: Path) -> dict[str, Any]:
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
    return {
        "n_total": ev_total,
        "n_success": ev_ok,
        "n_failure": ev_fail,
        "failure_rate": ev_fail / max(1, ev_total),
        "retains_failures": ev_fail > 0,
    }


def _link_stats(meta_list: list[dict[str, Any]]) -> dict[str, Any]:
    per_topo = []
    tot_active = 0
    tot_inter = 0
    for m in meta_list:
        p_mat = np.asarray(m["P_hat"], dtype=np.float64)
        np.fill_diagonal(p_mat, 0.0)
        pos = p_mat[p_mat > 0.02]
        inter = p_mat[(p_mat >= 0.10) & (p_mat <= 0.85)]
        tot_active += int(pos.size)
        tot_inter += int(inter.size)
        per_topo.append({
            "topology_idx": int(m["topology_idx"]),
            "iotlab_exp_id": int(m["iotlab_exp_id"]),
            "n_active_links": int(pos.size),
            "n_intermediate_links": int(inter.size),
            "mean_active_p": float(pos.mean()) if pos.size else 0.0,
        })
    return {
        "total_active_links": tot_active,
        "total_intermediate_links_0p10_0p85": tot_inter,
        "intermediate_fraction": tot_inter / max(1, tot_active),
        "per_topology": per_topo,
    }


def analyze_hardware(hw_dir: Path) -> dict[str, Any]:
    df_a = pd.read_csv(hw_dir / "hw_exp_a_trials.csv")
    meta_a = json.loads((hw_dir / "hw_exp_a_meta.json").read_text(encoding="utf-8"))
    df_b = pd.read_csv(hw_dir / "hw_exp_b_trials.csv")
    meta_b = json.loads((hw_dir / "hw_exp_b_meta.json").read_text(encoding="utf-8"))

    all_locks_ok, lock_results = _verify_locks(hw_dir, meta_b, "hw_exp_b")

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

    # --- Live Experiment B1 (quiet corridors) summary ---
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

    cell_means_b1 = (
        df_b.groupby(["topology_idx", "policy"], as_index=False)[
            ["predicted_unique_per_msg", "unique_deliveries_per_msg"]
        ].mean()
    )
    cal_b1 = calibration_diagnostics(
        cell_means_b1["predicted_unique_per_msg"].to_numpy(),
        cell_means_b1["unique_deliveries_per_msg"].to_numpy(),
    )
    b1_cal_points = [
        {
            "topology_idx": int(r["topology_idx"]),
            "policy": str(r["policy"]),
            "predicted": float(r["predicted_unique_per_msg"]),
            "observed": float(r["unique_deliveries_per_msg"]),
        }
        for _, r in cell_means_b1.iterrows()
    ]

    # --- Live Experiment B2 (Follow-Up 1: transitional links + real co-channel burst interference) ---
    exp_b2_summary: dict[str, Any] | None = None
    b2_csv = hw_dir / "hw_exp_b2_trials.csv"
    if b2_csv.exists():
        df_b2 = pd.read_csv(b2_csv)
        meta_b2 = json.loads((hw_dir / "hw_exp_b2_meta.json").read_text(encoding="utf-8"))
        b2_locks_ok, b2_locks = _verify_locks(hw_dir, meta_b2, "hw_exp_b2")
        df_b2["uniq_per_sent"] = df_b2["unique_deliveries_total"] / df_b2["sent_confirmed"].clip(lower=1)
        df_b2["ack_per_sent"] = df_b2["l2_ack_success"] / df_b2["sent_confirmed"].clip(lower=1)

        b2_policies: dict[str, Any] = {}
        for pol, g_p in df_b2.groupby("policy"):
            m_u, ci_u = mean_and_ci_half(g_p["unique_deliveries_per_msg"].to_numpy())
            m_e, ci_e = mean_and_ci_half(g_p["deliveries_per_joule"].to_numpy())
            m_as, ci_as = mean_and_ci_half(g_p["ack_per_sent"].to_numpy())
            b2_policies[str(pol)] = {
                "n_blocks": int(len(g_p)),
                "unique_deliveries_per_msg_mean": m_u,
                "unique_deliveries_per_msg_ci_half": ci_u,
                "predicted_unique_per_msg_mean": float(g_p["predicted_unique_per_msg"].mean()),
                "mean_prediction_error_unique": float(g_p["prediction_error_unique"].mean()),
                "deliveries_per_joule_mean": m_e,
                "deliveries_per_joule_ci_half": ci_e,
                "mean_energy_total_j": float(g_p["energy_total_j"].mean()),
                "mean_sent_confirmed": float(g_p["sent_confirmed"].mean()),
                "mean_offered_tx": float(g_p["offered_transmissions"].mean()),
                "mean_l2_ack_success": float(g_p["l2_ack_success"].mean()),
                "ack_per_sent_mean": m_as,
                "ack_per_sent_ci_half": ci_as,
                "uniq_per_sent_mean": float(g_p["uniq_per_sent"].mean()),
            }

        piv_b2_eff = df_b2.pivot_table(index=["topology_idx", "block_idx"], columns="policy", values="deliveries_per_joule")
        piv_b2_uniq = df_b2.pivot_table(index=["topology_idx", "block_idx"], columns="policy", values="unique_deliveries_per_msg")
        piv_b2_acks = df_b2.pivot_table(index=["topology_idx", "block_idx"], columns="policy", values="ack_per_sent")
        piv_b2_us = df_b2.pivot_table(index=["topology_idx", "block_idx"], columns="policy", values="uniq_per_sent")

        b2_contrasts: dict[str, Any] = {}
        for bp in ["persistent", "uniform_random", "round_robin", "strength_round_robin"]:
            b2_contrasts[f"curvature_vs_{bp}_deliv_per_j"] = paired_wilcoxon_summary(
                piv_b2_eff["curvature_guided"].to_numpy(), piv_b2_eff[bp].to_numpy()
            )
            b2_contrasts[f"curvature_vs_{bp}_unique"] = paired_wilcoxon_summary(
                piv_b2_uniq["curvature_guided"].to_numpy(), piv_b2_uniq[bp].to_numpy()
            )
        b2_contrasts["curvature_vs_strength_round_robin_ack_per_sent"] = paired_wilcoxon_summary(
            piv_b2_acks["curvature_guided"].to_numpy(), piv_b2_acks["strength_round_robin"].to_numpy()
        )
        b2_contrasts["curvature_vs_strength_round_robin_uniq_per_sent"] = paired_wilcoxon_summary(
            piv_b2_us["curvature_guided"].to_numpy(), piv_b2_us["strength_round_robin"].to_numpy()
        )

        cell_means_b2 = (
            df_b2.groupby(["topology_idx", "policy"], as_index=False)[
                ["predicted_unique_per_msg", "unique_deliveries_per_msg"]
            ].mean()
        )
        cal_b2 = calibration_diagnostics(
            cell_means_b2["predicted_unique_per_msg"].to_numpy(),
            cell_means_b2["unique_deliveries_per_msg"].to_numpy(),
        )
        b2_cal_points = [
            {
                "topology_idx": int(r["topology_idx"]),
                "policy": str(r["policy"]),
                "predicted": float(r["predicted_unique_per_msg"]),
                "observed": float(r["unique_deliveries_per_msg"]),
            }
            for _, r in cell_means_b2.iterrows()
        ]

        exp_b2_summary = {
            "iotlab_exp_ids": [int(m["iotlab_exp_id"]) for m in meta_b2],
            "n_topologies": len(meta_b2),
            "distinct_m3_boards": 20 * len(meta_b2),
            "proto_boards_per_wing": 16,
            "bg_interferer_boards_per_wing": 4,
            "total_runs": int(len(df_b2)),
            "oml_coverage_all": bool((df_b2["oml_nodes_monitored"] == 16).all()),
            "prediction_locks_all_verified": b2_locks_ok,
            "prediction_locks": b2_locks,
            "link_topology_stats": _link_stats(meta_b2),
            "policies": b2_policies,
            "contrasts": b2_contrasts,
            "prediction_calibration": cal_b2,
            "calibration_points": b2_cal_points,
            "event_schema_audit": _audit_jsonl(hw_dir / "hw_exp_b2_events_sample.jsonl"),
        }

    # --- Live Experiment B3 (Follow-Up 2: live physical 2-hop multi-hop forwarding) ---
    exp_b3_summary: dict[str, Any] | None = None
    b3_csv = hw_dir / "hw_exp_b3_trials.csv"
    if b3_csv.exists():
        df_b3 = pd.read_csv(b3_csv)
        meta_b3 = json.loads((hw_dir / "hw_exp_b3_meta.json").read_text(encoding="utf-8"))
        b3_locks_ok, b3_locks = _verify_locks(hw_dir, meta_b3, "hw_exp_b3")

        b3_policies: dict[str, Any] = {}
        for pol, g_p in df_b3.groupby("policy"):
            m_t, ci_t = mean_and_ci_half(g_p["total_unique_per_msg"].to_numpy())
            m_h1, ci_h1 = mean_and_ci_half(g_p["hop1_unique_per_msg"].to_numpy())
            m_h2, ci_h2 = mean_and_ci_half(g_p["hop2_only_unique_per_msg"].to_numpy())
            m_e, ci_e = mean_and_ci_half(g_p["deliveries_per_joule"].to_numpy())
            b3_policies[str(pol)] = {
                "n_blocks": int(len(g_p)),
                "hop1_unique_per_msg_mean": m_h1,
                "hop1_unique_per_msg_ci_half": ci_h1,
                "hop2_only_unique_per_msg_mean": m_h2,
                "hop2_only_unique_per_msg_ci_half": ci_h2,
                "total_unique_per_msg_mean": m_t,
                "total_unique_per_msg_ci_half": ci_t,
                "predicted_twohop_unique_per_msg_mean": float(g_p["predicted_twohop_unique_per_msg"].mean()),
                "deliveries_per_joule_mean": m_e,
                "deliveries_per_joule_ci_half": ci_e,
                "mean_energy_total_j": float(g_p["energy_total_j"].mean()),
                "mean_hop2_rx_frames": float(g_p["n_hop2_rx_frames"].mean()),
            }

        piv_b3_tot = df_b3.pivot_table(index=["topology_idx", "block_idx"], columns="policy", values="total_unique_per_msg")
        piv_b3_h2 = df_b3.pivot_table(index=["topology_idx", "block_idx"], columns="policy", values="hop2_only_unique_per_msg")
        piv_b3_eff = df_b3.pivot_table(index=["topology_idx", "block_idx"], columns="policy", values="deliveries_per_joule")
        b3_contrasts: dict[str, Any] = {}
        for bp in ["persistent", "uniform_random", "round_robin", "curvature_1hop"]:
            b3_contrasts[f"curv2_vs_{bp}_total_unique"] = paired_wilcoxon_summary(
                piv_b3_tot["curvature_2hop"].to_numpy(), piv_b3_tot[bp].to_numpy()
            )
            b3_contrasts[f"curv2_vs_{bp}_hop2_only"] = paired_wilcoxon_summary(
                piv_b3_h2["curvature_2hop"].to_numpy(), piv_b3_h2[bp].to_numpy()
            )
            b3_contrasts[f"curv2_vs_{bp}_deliv_per_j"] = paired_wilcoxon_summary(
                piv_b3_eff["curvature_2hop"].to_numpy(), piv_b3_eff[bp].to_numpy()
            )

        cell_means_b3 = (
            df_b3.groupby(["topology_idx", "policy"], as_index=False)[
                ["predicted_twohop_unique_per_msg", "total_unique_per_msg"]
            ].mean()
        )
        cal_b3 = calibration_diagnostics(
            cell_means_b3["predicted_twohop_unique_per_msg"].to_numpy(),
            cell_means_b3["total_unique_per_msg"].to_numpy(),
        )

        exp_b3_summary = {
            "iotlab_exp_ids": [int(m["iotlab_exp_id"]) for m in meta_b3],
            "n_corridors": len(meta_b3),
            "distinct_m3_boards": 16 * len(meta_b3),
            "total_runs": int(len(df_b3)),
            "total_hop2_rx_frames": int(df_b3["n_hop2_rx_frames"].sum()),
            "oml_coverage_all": bool((df_b3["oml_nodes_monitored"] == 16).all()),
            "prediction_locks_all_verified": b3_locks_ok,
            "prediction_locks": b3_locks,
            "policies": b3_policies,
            "contrasts": b3_contrasts,
            "prediction_calibration": cal_b3,
        }

    summary = {
        "programme": "fit_iotlab_physical_wireless",
        "execution_mode": "live_fit_iotlab_grenoble_m3",
        "site": "grenoble",
        "hardware": "IoT-LAB M3 (STM32F103REY + AT86RF231 IEEE 802.15.4, RIOT OS 2022.07 unmodified GNRC MAC)",
        "hardware_status": "Live physical FIT IoT-LAB Grenoble M3 hardware execution complete (Exp A, B1 quiet, B2 burst, B3 2-hop) with real OML power traces",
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
        "exp_b_link_topology_stats": _link_stats(meta_b),
        "exp_b_policies": exp_b_policies,
        "exp_b_contrasts": b_contrasts,
        "exp_b_prediction_calibration": cal_b1,
        "exp_b_calibration_points": b1_cal_points,
        "event_schema_audit": _audit_jsonl(hw_dir / "hw_exp_b_events_sample.jsonl"),
        "exp_b2_burst": exp_b2_summary,
        "exp_b3_twohop": exp_b3_summary,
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
    s = analyze_hardware(args.hw_dir)
    print(f"Wrote live hardware summary -> {args.hw_dir / 'wireless_hardware_summary.json'}")
    print(f"  Exp A  (EXP {s['exp_a_iotlab_exp_id']}): {s['exp_a_total_trials']} trials, +{s['exp_a_staggered_vs_synchronized_delivery']['mean_diff']*100:.2f} pp")
    print(f"  Exp B1 (EXPs {s['exp_b_iotlab_exp_ids']}): {s['exp_b_total_runs']} runs, pred r={s['exp_b_prediction_calibration']['r']:.4f}")
    if s["exp_b2_burst"]:
        b2 = s["exp_b2_burst"]
        print(f"  Exp B2 (EXPs {b2['iotlab_exp_ids']}): {b2['total_runs']} runs, locks_ok={b2['prediction_locks_all_verified']}, inter={b2['link_topology_stats']['intermediate_fraction']*100:.1f}%, curv vs RR={b2['contrasts']['curvature_vs_round_robin_deliv_per_j']['mean_diff']/b2['contrasts']['curvature_vs_round_robin_deliv_per_j']['mean_y']*100:+.1f}%, r={b2['prediction_calibration']['r']:.3f}")
    if s["exp_b3_twohop"]:
        b3 = s["exp_b3_twohop"]
        print(f"  Exp B3 (EXPs {b3['iotlab_exp_ids']}): {b3['total_runs']} runs, locks_ok={b3['prediction_locks_all_verified']}, hop2_rx={b3['total_hop2_rx_frames']}, curv2 vs curv1 h2+={b3['contrasts']['curv2_vs_curvature_1hop_hop2_only']['mean_diff']:+.3f} (p={b3['contrasts']['curv2_vs_curvature_1hop_hop2_only']['wilcoxon_p']:.3f}), r={b3['prediction_calibration']['r']:.3f}")


if __name__ == "__main__":
    main()
