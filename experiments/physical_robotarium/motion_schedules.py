"""Matched physical motion schedules for persistent, random, and rotating encounter organizations.

Crucially, robot movement during the encounter phase NEVER depends on whether a robot
has acquired target information, preventing spreading-to-network feedback confounds.
All three conditions share identical arena quadrants, movement periods, initial ring
positions, matched encounter opportunities, and comparable commanded travel distances.
"""
from __future__ import annotations

import math
import numpy as np

# Four well-separated rendezvous quadrants inside the 3.2 m x 2.0 m Robotarium arena
MEETING_STATIONS = np.array([
    [-0.80,  0.44],
    [ 0.12,  0.44],
    [-0.80, -0.44],
    [ 0.12, -0.44],
], dtype=np.float64)

# Matched outward staging offsets within each quadrant (guarantees clean >0.45 m separation
# between epochs; rendezvous half_sep=0.085 places projected xi 0.17 m apart -> robot centers
# settle cleanly at 0.19-0.23 m, strictly inside 0.28 m encounter radius & outside 0.15 m barrier)
STAGING_HALF_SEP_PERSISTENT = 0.42
STAGING_HALF_SEP_ROTATING = 0.28
RENDEZVOUS_HALF_SEP = 0.110


def round_robin_pairings(n_robots: int, n_epochs: int, seed: int) -> list[list[tuple[int, int]]]:
    """Generate 1-factorization round-robin matchings so beacons rotate across all uninformed robots."""
    if n_robots % 2 != 0:
        raise ValueError("n_robots must be even")
    rng = np.random.default_rng(seed)
    uninformed = list(range(2, n_robots))
    rng.shuffle(uninformed)
    epochs: list[list[tuple[int, int]]] = []
    m = len(uninformed)  # 6 for N=8
    for ep in range(n_epochs):
        u0 = uninformed[ep % m]
        u1 = uninformed[(ep + m // 2) % m]
        rem = [u for u in uninformed if u not in (u0, u1)]
        shift = ep % max(1, len(rem) - 1)
        if len(rem) == 4:
            pairs = [
                (0, u0),
                (1, u1),
                (rem[0], rem[1 + (shift % 3)]),
                tuple(x for x in rem if x not in (rem[0], rem[1 + (shift % 3)])),
            ]
        else:
            pairs = [(0, u0), (1, u1)] + [(rem[2 * k], rem[2 * k + 1]) for k in range(len(rem) // 2)]
        epochs.append([(int(a), int(b)) for a, b in pairs])
    return epochs


def persistent_pairings(n_robots: int, n_epochs: int, seed: int) -> list[list[tuple[int, int]]]:
    """Repeatedly pair the same robot subsets across all epochs (high multiplicity concentration)."""
    rng = np.random.default_rng(seed)
    uninformed = list(range(2, n_robots))
    rng.shuffle(uninformed)
    fixed = [(0, uninformed[0]), (1, uninformed[1])]
    rem = uninformed[2:]
    for k in range(0, len(rem), 2):
        fixed.append((rem[k], rem[k + 1]))
    return [list(fixed) for _ in range(n_epochs)]


def random_pairings(n_robots: int, n_epochs: int, seed: int) -> list[list[tuple[int, int]]]:
    """Independent uniform random perfect matchings at each epoch (beacons always paired with uninformed)."""
    rng = np.random.default_rng(seed)
    epochs: list[list[tuple[int, int]]] = []
    for _ in range(n_epochs):
        uninformed = list(rng.permutation(range(2, n_robots)))
        pairs = [
            (0, int(uninformed[0])),
            (1, int(uninformed[1])),
            (int(uninformed[2]), int(uninformed[3])),
            (int(uninformed[4]), int(uninformed[5])),
        ]
        epochs.append(pairs)
    return epochs


def build_epoch_pairings(organization: str, n_robots: int, n_epochs: int, seed: int) -> list[list[tuple[int, int]]]:
    if organization == "persistent":
        return persistent_pairings(n_robots, n_epochs, seed)
    if organization == "random":
        return random_pairings(n_robots, n_epochs, seed)
    if organization == "rotating":
        return round_robin_pairings(n_robots, n_epochs, seed)
    raise ValueError(f"Unknown encounter organization: {organization}")


def initial_ring_poses(n_robots: int, seed: int) -> np.ndarray:
    """Place robots symmetrically on an arena ring, matching initial conditions across treatments."""
    rng = np.random.default_rng(seed)
    poses = np.zeros((3, n_robots), dtype=np.float64)
    angles = np.linspace(0.0, 2.0 * math.pi, n_robots, endpoint=False)
    for i, ang in enumerate(angles):
        poses[0, i] = -0.32 + 0.78 * math.cos(ang) + float(rng.uniform(-0.02, 0.02))
        poses[1, i] = 0.56 * math.sin(ang) + float(rng.uniform(-0.02, 0.02))
        poses[2, i] = ang + math.pi
    return poses


class EncounterMotionScheduler:
    """State-independent waypoints for each epoch (approach -> dwell -> quadrant backoff)."""

    def __init__(
        self,
        organization: str,
        n_robots: int,
        n_epochs: int,
        epoch_duration_s: float,
        seed: int,
    ) -> None:
        self.organization = organization
        self.n_robots = n_robots
        self.n_epochs = n_epochs
        self.epoch_duration_s = float(epoch_duration_s)
        self.pairings = build_epoch_pairings(organization, n_robots, n_epochs, seed)

    def target_waypoints(self, time_s: float) -> np.ndarray:
        """Return 2 x N desired physical positions at time ``time_s`` in the encounter phase.

        Each pair stays assigned to a non-overlapping quadrant station (indices 0..3) so
        persistent pairs do not accidentally collide with non-partners during transit,
        while performing an outbound staging excursion to match travel distance & clear
        the 0.30 m hysteresis separation cleanly between epochs.
        """
        ep = min(self.n_epochs - 1, max(0, int(time_s // self.epoch_duration_s)))
        frac = (time_s - ep * self.epoch_duration_s) / self.epoch_duration_s
        if frac < 0.62:
            half_sep = RENDEZVOUS_HALF_SEP
            y_excursion = 0.0
        else:
            half_sep = STAGING_HALF_SEP_PERSISTENT if self.organization == "persistent" else STAGING_HALF_SEP_ROTATING
            y_excursion = 0.30 * (1 if (ep % 2 == 0) else -1) if self.organization == "persistent" else 0.0

        goals = np.zeros((2, self.n_robots), dtype=np.float64)
        pairs = self.pairings[ep]
        for p_idx, (r_a, r_b) in enumerate(pairs):
            station = MEETING_STATIONS[p_idx]
            y_target = float(np.clip(station[1] + y_excursion, -0.82, 0.82))
            goals[:, r_a] = [float(np.clip(station[0] - half_sep, -1.42, 1.42)), y_target]
            goals[:, r_b] = [float(np.clip(station[0] + half_sep, -1.42, 1.42)), y_target]
        return goals
