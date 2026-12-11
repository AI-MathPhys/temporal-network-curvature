"""Navigation-phase controller with non-overlapping destination slots around x*.

Only a robot's own acquired information is passed to the controller. Unconfident
robots hold near their local staging position rather than guessing blindly.
The true target slots are used exclusively by the evaluation scorer.
"""
from __future__ import annotations

import math
import numpy as np

from .information_response import RobotInfoState


def slot_offsets(n_robots: int, slot_radius_m: float = 0.32) -> np.ndarray:
    """Non-overlapping destination offsets around the target center (prevents physical crowding)."""
    angles = np.linspace(0.0, 2.0 * math.pi, n_robots, endpoint=False)
    offsets = np.zeros((2, n_robots), dtype=np.float64)
    for i, ang in enumerate(angles):
        offsets[0, i] = slot_radius_m * math.cos(ang)
        offsets[1, i] = slot_radius_m * math.sin(ang)
    return offsets


def compute_navigation_goals(
    poses: np.ndarray,
    states: list[RobotInfoState],
    offsets: np.ndarray,
    *,
    arena_bounds: tuple[float, float, float, float] = (-1.42, 1.42, -0.84, 0.84),
) -> np.ndarray:
    """Compute per-robot physical navigation waypoints strictly from each robot's own belief."""
    n = len(states)
    goals = poses[:2, :].copy()
    x_min, x_max, y_min, y_max = arena_bounds
    for i, st in enumerate(states):
        if st.confident and st.estimated_target is not None:
            g = st.estimated_target + offsets[:, i]
            goals[0, i] = float(np.clip(g[0], x_min, x_max))
            goals[1, i] = float(np.clip(g[1], y_min, y_max))
        else:
            # Unconfident robots park safely on the left staging edge out of the navigation corridor
            goals[0, i] = float(np.clip(-1.25 + 0.08 * (i % 3), x_min, x_max))
            goals[1, i] = float(np.clip(-0.72 + 0.24 * i, y_min, y_max))
    return goals


def score_physical_navigation(
    final_poses: np.ndarray,
    states: list[RobotInfoState],
    true_target_center: np.ndarray,
    offsets: np.ndarray,
    *,
    arrival_tolerance_m: float = 0.24,
) -> dict[str, object]:
    """Evaluate physical arrival fraction & navigation error for uninformed robots (and all robots)."""
    true_center = np.asarray(true_target_center, dtype=np.float64)
    uninformed_arrivals = []
    uninformed_errors = []
    all_arrivals = []
    confident_flags = []

    for i, st in enumerate(states):
        true_slot = true_center + offsets[:, i]
        err = float(np.linalg.norm(final_poses[:2, i] - true_slot))
        arrived = bool(st.confident and err <= arrival_tolerance_m)
        all_arrivals.append(arrived)
        if not st.is_beacon:
            uninformed_arrivals.append(arrived)
            uninformed_errors.append(err)
            confident_flags.append(bool(st.confident))

    return {
        "uninformed_arrival_fraction": float(np.mean(uninformed_arrivals)) if uninformed_arrivals else 0.0,
        "uninformed_arrived_count": int(sum(uninformed_arrivals)),
        "uninformed_total": int(len(uninformed_arrivals)),
        "all_arrival_fraction": float(np.mean(all_arrivals)) if all_arrivals else 0.0,
        "uninformed_confident_fraction": float(np.mean(confident_flags)) if confident_flags else 0.0,
        "mean_nav_error_m": float(np.mean(uninformed_errors)) if uninformed_errors else float("nan"),
        "median_nav_error_m": float(np.median(uninformed_errors)) if uninformed_errors else float("nan"),
    }
