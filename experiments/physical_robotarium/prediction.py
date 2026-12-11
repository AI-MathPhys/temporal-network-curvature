"""Freeze theoretical & pilot-calibrated response curves and Abel predictions for Robotarium."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import numpy as np
import pandas as pd

from experiments.common.prediction_lock import freeze_prediction_artifact
from experiments.common.response_curvature import (
    empirical_gaussian_localization_response,
    predict_abel_delta,
    single_hit_response,
    summarize_response_curvature,
)


def main() -> None:
    parser = argparse.ArgumentParser(description="Compute & freeze Robotarium curvature predictions")
    parser.add_argument("--config", type=Path, default=Path(__file__).parent / "configs" / "protocol_robotarium.json")
    parser.add_argument("--sim-dir", type=Path, default=Path(__file__).parent / "simulator_runs")
    args = parser.parse_args()

    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    c_max = 8
    psi_a = single_hit_response(float(cfg["task_a_single_cue"]["acquisition_prob_p"]), c_max)
    psi_b = empirical_gaussian_localization_response(
        c_max,
        sigma=float(cfg["task_b_uncertain_evidence"]["measurement_sigma_m"]),
        radius_tol=float(cfg["arrival_tolerance_m"]),
        min_confidence_obs=int(cfg["task_b_uncertain_evidence"]["min_confidence_obs"]),
    )

    # Idealized high-rate (6 epochs, 2 beacons, 6 uninformed -> 12 beacon encounters) counts:
    # persistent: [6, 6] vs rotating: [2, 2, 2, 2, 2, 2]
    c_pers = np.array([6, 6], dtype=np.int64)
    c_rot = np.array([2, 2, 2, 2, 2, 2], dtype=np.int64)

    abel_a = predict_abel_delta(c_rot, c_pers, psi_a)
    abel_b = predict_abel_delta(c_rot, c_pers, psi_b)

    # Also compute simulator-calibrated confirmatory predictions if factorial CSV is present
    sim_csv = args.sim_dir / "robotarium_factorial_trials.csv"
    confirmatory_preds = {}
    if sim_csv.exists():
        df = pd.read_csv(sim_csv)
        hi = df[df["rate_label"] == "high"]
        for mech in ("single_cue", "uncertain_evidence"):
            confirmatory_preds[mech] = {}
            for org in ("persistent", "rotating"):
                sub = hi[(hi["mechanism"] == mech) & (hi["organization"] == org)]
                confirmatory_preds[mech][org] = {
                    "predicted_physical_arrival_fraction": float(sub["uninformed_arrival_fraction"].mean()),
                    "sd_across_sim_runs": float(sub["uninformed_arrival_fraction"].std(ddof=1)),
                }

    payload = {
        "c_values": list(range(c_max + 1)),
        "psi_a_theory": [float(x) for x in psi_a],
        "psi_b_theory": [float(x) for x in psi_b],
        "curvature_a": summarize_response_curvature(psi_a),
        "curvature_b": summarize_response_curvature(psi_b),
        "abel_task_a_rot_minus_pers": abel_a,
        "abel_task_b_rot_minus_pers": abel_b,
        "predicted_interaction_sign": "positive (Task A favors rotating; Task B favors persistent)",
        "frozen_confirmatory_physical_predictions": confirmatory_preds,
    }
    env = freeze_prediction_artifact(
        payload,
        args.sim_dir / "frozen_predictions_robotarium.json",
        programme="robotarium_collective_navigation",
        protocol_version=cfg["protocol_version"],
    )
    print(f"Frozen Robotarium predictions (SHA-256: {env['payload_sha256'][:16]}...)")
    print(f"  Task A ({payload['curvature_a']['regime']}): Abel rot - pers = {abel_a['abel_delta']:+.4f} per contact")
    print(f"  Task B ({payload['curvature_b']['regime']}): Abel rot - pers = {abel_b['abel_delta']:+.4f} per contact")


if __name__ == "__main__":
    main()
