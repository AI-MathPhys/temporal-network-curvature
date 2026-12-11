"""Analyze official Robotarium 360-trial factorial results and test the 2x2 physical navigation interaction."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd

from experiments.common.event_schema import load_event_stream
from experiments.common.prediction_lock import verify_prediction_artifact
from experiments.common.response_curvature import (
    empirical_gaussian_localization_response,
    single_hit_response,
)
from experiments.common.statistics import interaction_contrast_test, paired_wilcoxon_summary


def mean_ci(arr: np.ndarray) -> tuple[float, float]:
    a = np.asarray(arr, dtype=np.float64)
    a = a[~np.isnan(a)]
    if a.size == 0:
        return 0.0, 0.0
    m = float(a.mean())
    se = float(a.std(ddof=1) / np.sqrt(a.size)) if a.size > 1 else 0.0
    return m, 1.96 * se


def main() -> None:
    parser = argparse.ArgumentParser(description="Analyze official Robotarium simulator trials")
    parser.add_argument("--config", type=Path, default=Path(__file__).parent / "configs" / "protocol_robotarium.json")
    parser.add_argument("--sim-dir", type=Path, default=Path(__file__).parent / "simulator_runs")
    args = parser.parse_args()

    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    df = pd.read_csv(args.sim_dir / "robotarium_factorial_trials.csv")
    stream = load_event_stream(args.sim_dir / "sample_events.jsonl")
    ok_lock, frozen_env = verify_prediction_artifact(args.sim_dir / "frozen_predictions_robotarium.json")

    # Factorial summary pooled across low & high encounter rates, plus rate-stratified breakdown
    factorial_summary: dict[str, Any] = {}
    rate_summary: dict[str, Any] = {}
    for mech in ("single_cue", "uncertain_evidence"):
        factorial_summary[mech] = {}
        rate_summary[mech] = {}
        for org in ("persistent", "random", "rotating"):
            sub = df[(df["mechanism"] == mech) & (df["organization"] == org)]
            m_arr, ci_arr = mean_ci(sub["uninformed_arrival_fraction"].to_numpy())
            m_all, _ = mean_ci(sub["all_arrival_fraction"].to_numpy())
            m_err, _ = mean_ci(sub["mean_nav_error_m"].to_numpy())
            m_dist, _ = mean_ci(sub["mean_travel_info_m"].to_numpy())
            m_bar, _ = mean_ci(sub["barrier_correction_mean"].to_numpy())
            factorial_summary[mech][org] = {
                "n_trials": int(len(sub)),
                "arrival_fraction_mean": m_arr,
                "arrival_fraction_ci_half": ci_arr,
                "all_robots_arrival_mean": m_all,
                "confident_fraction_mean": float(sub["uninformed_confident_fraction"].mean()),
                "mean_nav_error_m": m_err,
                "mean_beacon_encounters": float(sub["beacon_encounters_total"].mean()),
                "mean_distinct_recipients": float(sub["beacon_distinct_recipients"].mean()),
                "mean_L1": float(sub["encounter_L1"].mean()),
                "mean_L2": float(sub["encounter_L2"].mean()),
                "mean_travel_info_m": m_dist,
                "mean_barrier_correction": m_bar,
            }
            rate_summary[mech][org] = {}
            for rl in ("low", "high"):
                sr = sub[sub["rate_label"] == rl]
                mr, cir = mean_ci(sr["uninformed_arrival_fraction"].to_numpy())
                rate_summary[mech][org][rl] = {
                    "n_trials": int(len(sr)),
                    "arrival_fraction_mean": mr,
                    "arrival_fraction_ci_half": cir,
                    "mean_nav_error_m": float(sr["mean_nav_error_m"].mean()),
                    "mean_beacon_encounters": float(sr["beacon_encounters_total"].mean()),
                    "mean_travel_info_m": float(sr["mean_travel_info_m"].mean()),
                }

    # Primary 2x2 interaction test: (Task A: rotating - persistent) - (Task B: rotating - persistent)
    a_rot = df[(df["mechanism"] == "single_cue") & (df["organization"] == "rotating")]["uninformed_arrival_fraction"].to_numpy()
    a_pers = df[(df["mechanism"] == "single_cue") & (df["organization"] == "persistent")]["uninformed_arrival_fraction"].to_numpy()
    b_rot = df[(df["mechanism"] == "uncertain_evidence") & (df["organization"] == "rotating")]["uninformed_arrival_fraction"].to_numpy()
    b_pers = df[(df["mechanism"] == "uncertain_evidence") & (df["organization"] == "persistent")]["uninformed_arrival_fraction"].to_numpy()

    interaction_all = interaction_contrast_test(a_rot, a_pers, b_rot, b_pers)
    paired_a = paired_wilcoxon_summary(a_rot, a_pers)
    paired_b = paired_wilcoxon_summary(b_rot, b_pers)

    # Also test specifically on high-rate confirmatory design
    hi = df[df["rate_label"] == "high"]
    interaction_high = interaction_contrast_test(
        hi[(hi["mechanism"] == "single_cue") & (hi["organization"] == "rotating")]["uninformed_arrival_fraction"].to_numpy(),
        hi[(hi["mechanism"] == "single_cue") & (hi["organization"] == "persistent")]["uninformed_arrival_fraction"].to_numpy(),
        hi[(hi["mechanism"] == "uncertain_evidence") & (hi["organization"] == "rotating")]["uninformed_arrival_fraction"].to_numpy(),
        hi[(hi["mechanism"] == "uncertain_evidence") & (hi["organization"] == "persistent")]["uninformed_arrival_fraction"].to_numpy(),
    )

    # Empirical physical-arrival response curves as a function of realized beacon encounters c = 0..6
    c_vals = list(range(7))
    emp_a: list[float] = []
    emp_b: list[float] = []
    for mech, target_list in (("single_cue", emp_a), ("uncertain_evidence", emp_b)):
        sub_m = df[df["mechanism"] == mech]
        by_c: dict[int, list[int]] = {c: [] for c in c_vals}
        for _, row in sub_m.iterrows():
            cs = json.loads(row["per_robot_c_json"])
            arrs = json.loads(row["per_robot_arrived_json"])
            for c_i, a_i in zip(cs, arrs):
                if c_i in by_c:
                    by_c[c_i].append(int(a_i))
        for c in c_vals:
            target_list.append(float(np.mean(by_c[c])) if by_c[c] else float("nan"))

    psi_a_th = single_hit_response(float(cfg["task_a_single_cue"]["acquisition_prob_p"]), 6)
    psi_b_th = empirical_gaussian_localization_response(
        6,
        sigma=float(cfg["task_b_uncertain_evidence"]["measurement_sigma_m"]),
        radius_tol=float(cfg["arrival_tolerance_m"]),
        min_confidence_obs=int(cfg["task_b_uncertain_evidence"]["min_confidence_obs"]),
    )

    summary = {
        "programme": "robotarium_collective_navigation",
        "execution_mode": "official_robotarium_simulator",
        "hardware_status": "360-trial official simulator factorial complete; standalone physical submission script generated for robotarium.gatech.edu web upload",
        "prediction_lock_verified": ok_lock,
        "prediction_lock_sha256": frozen_env["payload_sha256"],
        "event_schema_audit": stream.audit_failed_attempt_retention(),
        "total_trials": int(len(df)),
        "factorial_summary": factorial_summary,
        "rate_stratified_summary": rate_summary,
        "interaction_all_rates": interaction_all,
        "interaction_high_rate": interaction_high,
        "paired_task_a_rot_minus_pers": paired_a,
        "paired_task_b_rot_minus_pers": paired_b,
        "response_curves": {
            "c_values": c_vals,
            "task_a_theory": [float(x) for x in psi_a_th],
            "task_b_theory": [float(x) for x in psi_b_th],
            "task_a_empirical": emp_a,
            "task_b_empirical": emp_b,
        },
    }

    out_path = args.sim_dir / "robotarium_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote Robotarium summary -> {out_path}")
    print(f"  Task A (single cue): rotating {factorial_summary['single_cue']['rotating']['arrival_fraction_mean']*100:.1f}% vs persistent {factorial_summary['single_cue']['persistent']['arrival_fraction_mean']*100:.1f}% (delta={paired_a['mean_diff']*100:+.1f} pp, p={paired_a['wilcoxon_p']:.2e})")
    print(f"  Task B (uncertain):  rotating {factorial_summary['uncertain_evidence']['rotating']['arrival_fraction_mean']*100:.1f}% vs persistent {factorial_summary['uncertain_evidence']['persistent']['arrival_fraction_mean']*100:.1f}% (delta={paired_b['mean_diff']*100:+.1f} pp, p={paired_b['wilcoxon_p']:.2e})")
    print(f"  2x2 Physical Navigation Interaction = {interaction_all['interaction_a_minus_b']*100:+.1f} pp (z={interaction_all['z_stat']:.2f}, perm_p={interaction_all['perm_p']:.2e})")


if __name__ == "__main__":
    main()
