"""Freeze pre-execution schedules and independent-attempt delivery predictions for Experiment B.

Must be executed BEFORE held-out Experiment B trials. Computes schedules for all four
policies (persistent, uniform_random, round_robin, curvature_guided) strictly from the
calibration estimate P_hat_ij, computes independent-attempt predictions
P(delivery to j) = 1 - (1 - P_hat_ij)^{c_ij}, and locks them with SHA-256.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import numpy as np

from experiments.common.prediction_lock import freeze_prediction_artifact
from experiments.common.response_curvature import marginal_delivery_benefit


def build_message_schedule(
    policy: str,
    p_row: np.ndarray,
    attempts_budget: int,
    *,
    rng: np.random.Generator,
    persistent_k: int = 2,
) -> list[int]:
    """Allocate ``attempts_budget`` transmissions across eligible neighbors (p_row > 0)."""
    eligible = [int(j) for j in np.where(p_row > 0.0)[0]]
    if not eligible:
        return []

    schedule: list[int] = []
    counts = {j: 0 for j in eligible}

    if policy == "persistent":
        # Concentrated schedule: repeatedly target the same small subset of recipients
        k = min(persistent_k, len(eligible))
        subset = list(rng.choice(eligible, size=k, replace=False))
        for a in range(attempts_budget):
            j = int(subset[a % k])
            schedule.append(j)
            counts[j] += 1
    elif policy == "uniform_random":
        for _ in range(attempts_budget):
            j = int(rng.choice(eligible))
            schedule.append(j)
            counts[j] += 1
    elif policy == "round_robin":
        order = list(eligible)
        rng.shuffle(order)
        for a in range(attempts_budget):
            j = int(order[a % len(order)])
            schedule.append(j)
            counts[j] += 1
    elif policy == "curvature_guided":
        # Greedy marginal delivery benefit Delta_j(c_ij) = P_ij * (1 - P_ij)^{c_ij}
        for _ in range(attempts_budget):
            best_j = max(
                eligible,
                key=lambda j: (marginal_delivery_benefit(float(p_row[j]), counts[j]), -j),
            )
            schedule.append(best_j)
            counts[best_j] += 1
    else:
        raise ValueError(f"Unknown policy: {policy}")

    return schedule


def independent_attempt_prediction(schedule: list[int], p_row: np.ndarray) -> float:
    """Expected unique recipients reached under independent attempts: sum_j [1 - (1 - P_ij)^c_ij]."""
    counts: dict[int, int] = {}
    for j in schedule:
        counts[j] = counts.get(j, 0) + 1
    return float(sum(1.0 - ((1.0 - float(p_row[j])) ** c) for j, c in counts.items()))


def main() -> None:
    parser = argparse.ArgumentParser(description="Freeze pre-execution Experiment B schedules & predictions")
    parser.add_argument("--config", type=Path, default=Path(__file__).parent / "configs" / "protocol_iotlab.json")
    parser.add_argument("--results-dir", type=Path, default=Path(__file__).parent / "results")
    args = parser.parse_args()

    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    link_data = json.loads((args.results_dir / "link_characterization.json").read_text(encoding="utf-8"))
    exp_b = cfg["experiment_b"]
    policies = exp_b["policies"]
    n_msgs = int(exp_b["messages_per_trial"])
    budget = int(exp_b["attempts_per_message"])

    frozen_topos: list[dict[str, Any]] = []
    policy_pred_totals = {p: [] for p in policies}

    for topo in link_data["topologies"]:
        tid = int(topo["topology_id"])
        P_hat = np.asarray(topo["P_hat"], dtype=np.float64)
        n_nodes = P_hat.shape[0]
        rng_src = np.random.default_rng(int(cfg["seed"]) + 5000 + tid)
        sources = [int(rng_src.integers(0, n_nodes)) for _ in range(n_msgs)]

        topo_entry: dict[str, Any] = {
            "topology_id": tid,
            "sources": sources,
            "policies": {},
        }
        for p_idx, pol in enumerate(policies):
            rng_pol = np.random.default_rng(int(cfg["seed"]) + 9000 + 31 * tid + p_idx)
            msg_schedules = []
            msg_preds = []
            for src in sources:
                sched = build_message_schedule(pol, P_hat[src], budget, rng=rng_pol)
                pred_unique = independent_attempt_prediction(sched, P_hat[src])
                msg_schedules.append(sched)
                msg_preds.append(pred_unique)
            mean_pred = float(np.mean(msg_preds))
            policy_pred_totals[pol].append(mean_pred)
            topo_entry["policies"][pol] = {
                "schedules": msg_schedules,
                "predicted_unique_per_msg": mean_pred,
                "offered_attempts_per_msg": budget,
            }
        frozen_topos.append(topo_entry)

    payload = {
        "mode": link_data["mode"],
        "policies": policies,
        "messages_per_trial": n_msgs,
        "attempts_per_message": budget,
        "mean_predicted_unique_per_msg": {p: float(np.mean(v)) for p, v in policy_pred_totals.items()},
        "topologies": frozen_topos,
    }
    env = freeze_prediction_artifact(
        payload,
        args.results_dir / "frozen_predictions_expB.json",
        programme="fit_iotlab_expB",
        protocol_version=cfg["protocol_version"],
    )
    print(f"Frozen Experiment B predictions (SHA-256: {env['payload_sha256'][:16]}...):")
    for pol, val in payload["mean_predicted_unique_per_msg"].items():
        print(f"  {pol:18s}: predicted {val:.3f} unique deliveries / msg (budget={budget})")


if __name__ == "__main__":
    main()
