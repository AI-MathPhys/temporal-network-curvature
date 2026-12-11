"""Analyze FIT IoT-LAB Experiments A & B and export summary JSON with paired statistical tests."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd

from experiments.common.event_schema import load_event_stream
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


def main() -> None:
    parser = argparse.ArgumentParser(description="Analyze FIT IoT-LAB Experiments A & B")
    parser.add_argument("--results-dir", type=Path, default=Path(__file__).parent / "results")
    args = parser.parse_args()

    df_a = pd.read_csv(args.results_dir / "exp_a_trials.csv")
    df_b = pd.read_csv(args.results_dir / "exp_b_trials.csv")
    ok_lock, frozen_env = verify_prediction_artifact(args.results_dir / "frozen_predictions_expB.json")
    stream = load_event_stream(args.results_dir / "sample_events.jsonl")

    # --- Experiment A summary ---
    exp_a_by_n: dict[str, Any] = {}
    for n_tx, g_n in df_a.groupby("n_tx"):
        exp_a_by_n[str(int(n_tx))] = {}
        for cond, g_c in g_n.groupby("condition"):
            m_del, ci_del = mean_and_ci_half(g_c["delivery_fraction"].to_numpy())
            m_eff, ci_eff = mean_and_ci_half(g_c["deliveries_per_joule"].to_numpy())
            m_lat, _ = mean_and_ci_half(g_c["p95_latency_ms"].to_numpy())
            exp_a_by_n[str(int(n_tx))][str(cond)] = {
                "n_trials": int(len(g_c)),
                "delivery_fraction_mean": m_del,
                "delivery_fraction_ci_half": ci_del,
                "deliveries_per_joule_mean": m_eff,
                "deliveries_per_joule_ci_half": ci_eff,
                "mac_retry_rate_mean": float(g_c["mac_retry_rate"].mean()),
                "cca_failure_rate_mean": float(g_c["cca_failure_rate"].mean()),
                "p95_latency_ms_mean": m_lat,
            }

    # Paired comparison across all 90 matched (n_tx, period_ms, rep_idx) strata: staggered vs synchronized
    piv_a = df_a.pivot_table(
        index=["n_tx", "period_ms", "rep_idx"],
        columns="condition",
        values=["delivery_fraction", "deliveries_per_joule", "mac_retry_rate"],
    )
    a_paired_del = paired_wilcoxon_summary(
        piv_a[("delivery_fraction", "staggered")].to_numpy(),
        piv_a[("delivery_fraction", "synchronized")].to_numpy(),
    )
    a_paired_eff = paired_wilcoxon_summary(
        piv_a[("deliveries_per_joule", "staggered")].to_numpy(),
        piv_a[("deliveries_per_joule", "synchronized")].to_numpy(),
    )
    a_paired_del_vs_rand = paired_wilcoxon_summary(
        piv_a[("delivery_fraction", "staggered")].to_numpy(),
        piv_a[("delivery_fraction", "random_phase")].to_numpy(),
    )

    # --- Experiment B summary (primary unit: 20 independent held-out topologies) ---
    topo_means = (
        df_b.groupby(["topology_id", "policy"], as_index=False)
        .agg({
            "unique_deliveries_per_msg": "mean",
            "predicted_unique_per_msg": "mean",
            "prediction_error_unique": "mean",
            "physical_reach_fraction": "mean",
            "deliveries_per_joule": "mean",
            "deliveries_per_incremental_joule": "mean",
            "energy_total_j": "mean",
            "energy_incremental_j": "mean",
            "offered_transmissions": "mean",
        })
    )

    exp_b_policies: dict[str, Any] = {}
    for pol, g_p in topo_means.groupby("policy"):
        m_u, ci_u = mean_and_ci_half(g_p["unique_deliveries_per_msg"].to_numpy())
        m_e, ci_e = mean_and_ci_half(g_p["deliveries_per_joule"].to_numpy())
        m_ei, ci_ei = mean_and_ci_half(g_p["deliveries_per_incremental_joule"].to_numpy())
        m_pred = float(g_p["predicted_unique_per_msg"].mean())
        exp_b_policies[str(pol)] = {
            "n_topologies": int(len(g_p)),
            "unique_deliveries_per_msg_mean": m_u,
            "unique_deliveries_per_msg_ci_half": ci_u,
            "predicted_unique_per_msg_mean": m_pred,
            "mean_burst_channel_departure": float(g_p["prediction_error_unique"].mean()),
            "physical_reach_fraction_mean": float(g_p["physical_reach_fraction"].mean()),
            "deliveries_per_joule_mean": m_e,
            "deliveries_per_joule_ci_half": ci_e,
            "deliveries_per_incremental_joule_mean": m_ei,
            "deliveries_per_incremental_joule_ci_half": ci_ei,
            "mean_energy_total_j": float(g_p["energy_total_j"].mean()),
            "mean_offered_tx": float(g_p["offered_transmissions"].mean()),
        }

    piv_b_eff = topo_means.pivot(index="topology_id", columns="policy", values="deliveries_per_joule")
    piv_b_uniq = topo_means.pivot(index="topology_id", columns="policy", values="unique_deliveries_per_msg")

    b_contrasts = {
        "curvature_vs_round_robin_deliv_per_j": paired_wilcoxon_summary(
            piv_b_eff["curvature_guided"].to_numpy(), piv_b_eff["round_robin"].to_numpy()
        ),
        "curvature_vs_uniform_random_deliv_per_j": paired_wilcoxon_summary(
            piv_b_eff["curvature_guided"].to_numpy(), piv_b_eff["uniform_random"].to_numpy()
        ),
        "curvature_vs_persistent_deliv_per_j": paired_wilcoxon_summary(
            piv_b_eff["curvature_guided"].to_numpy(), piv_b_eff["persistent"].to_numpy()
        ),
        "curvature_vs_round_robin_unique": paired_wilcoxon_summary(
            piv_b_uniq["curvature_guided"].to_numpy(), piv_b_uniq["round_robin"].to_numpy()
        ),
    }

    # Pre-execution independent-attempt calibration vs observed burst-channel deliveries across 80 (topology, policy) cells
    cal_b = calibration_diagnostics(
        topo_means["predicted_unique_per_msg"].to_numpy(),
        topo_means["unique_deliveries_per_msg"].to_numpy(),
    )

    summary = {
        "programme": "fit_iotlab_physical_wireless",
        "execution_mode": "predeploy_sim",
        "hardware_status": "RIOT OS firmware & deploy scripts ready; physical Grenoble M3 execution pending FIT IoT-LAB account credentials",
        "prediction_lock_verified": ok_lock,
        "prediction_lock_sha256": frozen_env["payload_sha256"],
        "event_schema_audit": stream.audit_failed_attempt_retention(),
        "exp_a_total_trials": int(len(df_a)),
        "exp_a_by_n_tx": exp_a_by_n,
        "exp_a_staggered_vs_synchronized_delivery": a_paired_del,
        "exp_a_staggered_vs_synchronized_energy_eff": a_paired_eff,
        "exp_a_staggered_vs_random_delivery": a_paired_del_vs_rand,
        "exp_b_total_trials": int(len(df_b)),
        "exp_b_n_topologies": int(topo_means["topology_id"].nunique()),
        "exp_b_policies": exp_b_policies,
        "exp_b_contrasts": b_contrasts,
        "exp_b_prediction_calibration": cal_b,
    }

    out_path = args.results_dir / "wireless_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote wireless analysis summary -> {out_path}")
    print(f"  Exp A (n=270): Staggered - Synchronized delivery = +{a_paired_del['mean_diff']*100:.2f} pp (p={a_paired_del['wilcoxon_p']:.2e})")
    for pol in ["persistent", "uniform_random", "round_robin", "curvature_guided"]:
        info = exp_b_policies[pol]
        print(f"  Exp B {pol:18s}: {info['unique_deliveries_per_msg_mean']:.3f} unique/msg, {info['deliveries_per_joule_mean']:.1f} deliv/J (pred={info['predicted_unique_per_msg_mean']:.3f})")
    c_rr = b_contrasts["curvature_vs_round_robin_deliv_per_j"]
    print(f"  Exp B Curvature vs Round-Robin: +{c_rr['mean_diff']:.2f} deliv/J ({c_rr['mean_diff']/c_rr['mean_y']*100:.1f}%, p={c_rr['wilcoxon_p']:.2e}), pred r={cal_b['r']:.3f}, sign_acc={cal_b['sign_accuracy']*100:.1f}%")


if __name__ == "__main__":
    main()
