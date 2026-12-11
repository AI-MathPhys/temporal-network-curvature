"""Episode-based physical proximity encounter detector with duration & hysteresis thresholds.

Never counts individual control frames as separate encounters: a pair (i, j)
registers exactly ONE encounter episode once d_ij(t) <= encounter_radius for
at least min_duration_s continuously, and cannot start a new episode until the
pair separates beyond separation_radius = encounter_radius + hysteresis.
"""
from __future__ import annotations

from dataclasses import dataclass
import numpy as np


@dataclass(slots=True)
class EncounterEpisode:
    robot_i: int
    robot_j: int
    start_time_s: float
    trigger_time_s: float
    end_time_s: float | None = None
    duration_s: float = 0.0
    min_distance_m: float = 0.0


class ProximityEncounterDetector:
    """Stateful episode-based pairwise proximity tracker over Robotarium poses."""

    def __init__(
        self,
        n_robots: int,
        *,
        encounter_radius_m: float = 0.30,
        min_duration_s: float = 0.30,
        separation_radius_m: float = 0.38,
        time_step_s: float = 0.033,
    ) -> None:
        self.n_robots = n_robots
        self.encounter_radius_m = float(encounter_radius_m)
        self.min_duration_s = float(min_duration_s)
        self.separation_radius_m = float(separation_radius_m)
        self.time_step_s = float(time_step_s)
        self._min_steps = max(1, int(round(self.min_duration_s / self.time_step_s)))

        # Per undirected pair (i < j): state in {"separated", "approaching", "engaged"}
        self._state: dict[tuple[int, int], str] = {}
        self._consec_steps: dict[tuple[int, int], int] = {}
        self._start_t: dict[tuple[int, int], float] = {}
        self._min_d: dict[tuple[int, int], float] = {}
        self._active_ep: dict[tuple[int, int], EncounterEpisode] = {}
        self.completed_episodes: list[EncounterEpisode] = []

        for i in range(n_robots):
            for j in range(i + 1, n_robots):
                self._state[(i, j)] = "separated"
                self._consec_steps[(i, j)] = 0
                self._min_d[(i, j)] = float("inf")

    def update(self, poses: np.ndarray, time_s: float) -> list[EncounterEpisode]:
        """Process one control step of measured poses (3 x N) and return newly triggered episodes."""
        xy = poses[:2, :]
        newly_triggered: list[EncounterEpisode] = []

        for i in range(self.n_robots):
            for j in range(i + 1, self.n_robots):
                dx = float(xy[0, i] - xy[0, j])
                dy = float(xy[1, i] - xy[1, j])
                d = (dx * dx + dy * dy) ** 0.5
                key = (i, j)
                st = self._state[key]

                if st == "separated":
                    if d <= self.encounter_radius_m:
                        self._state[key] = "approaching"
                        self._consec_steps[key] = 1
                        self._start_t[key] = time_s
                        self._min_d[key] = d
                elif st == "approaching":
                    if d <= self.encounter_radius_m:
                        self._consec_steps[key] += 1
                        if d < self._min_d[key]:
                            self._min_d[key] = d
                        if self._consec_steps[key] >= self._min_steps:
                            ep = EncounterEpisode(
                                robot_i=i,
                                robot_j=j,
                                start_time_s=self._start_t[key],
                                trigger_time_s=time_s,
                                duration_s=time_s - self._start_t[key] + self.time_step_s,
                                min_distance_m=self._min_d[key],
                            )
                            self._state[key] = "engaged"
                            self._active_ep[key] = ep
                            self.completed_episodes.append(ep)
                            newly_triggered.append(ep)
                    else:
                        self._state[key] = "separated"
                        self._consec_steps[key] = 0
                        self._min_d[key] = float("inf")
                elif st == "engaged":
                    ep = self._active_ep[key]
                    if d < ep.min_distance_m:
                        ep.min_distance_m = d
                    ep.duration_s = time_s - ep.start_time_s + self.time_step_s
                    if d >= self.separation_radius_m:
                        ep.end_time_s = time_s
                        del self._active_ep[key]
                        self._state[key] = "separated"
                        self._consec_steps[key] = 0
                        self._min_d[key] = float("inf")

        return newly_triggered

    def finalize(self, end_time_s: float) -> list[EncounterEpisode]:
        for key, ep in list(self._active_ep.items()):
            ep.end_time_s = end_time_s
            ep.duration_s = end_time_s - ep.start_time_s
            del self._active_ep[key]
        return self.completed_episodes
