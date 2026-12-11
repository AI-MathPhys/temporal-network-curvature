"""Response mechanisms for Robotarium Task A (single cue) and Task B (uncertain Gaussian evidence)."""
from __future__ import annotations

from dataclasses import dataclass, field
import numpy as np

from .encounter_detector import EncounterEpisode


@dataclass
class RobotInfoState:
    robot_id: int
    is_beacon: bool
    has_cue: bool = False
    observations: list[np.ndarray] = field(default_factory=list)
    beacon_encounters: int = 0
    total_encounters: int = 0
    estimated_target: np.ndarray | None = None
    confident: bool = False


class InformationResponseEngine:
    """Updates robot information states upon newly detected physical proximity episodes."""

    def __init__(
        self,
        n_robots: int,
        mechanism: str,
        target_center: np.ndarray,
        *,
        beacon_ids: tuple[int, ...] = (0, 1),
        single_cue_p: float = 0.80,
        gaussian_sigma_m: float = 0.48,
        min_confidence_obs: int = 3,
        seed: int = 2026,
    ) -> None:
        if mechanism not in ("single_cue", "uncertain_evidence"):
            raise ValueError(f"Unknown response mechanism: {mechanism}")
        self.n_robots = n_robots
        self.mechanism = mechanism
        self.target_center = np.asarray(target_center, dtype=np.float64)
        self.beacon_ids = set(beacon_ids)
        self.single_cue_p = float(single_cue_p)
        self.gaussian_sigma_m = float(gaussian_sigma_m)
        self.min_confidence_obs = int(min_confidence_obs)
        self.rng = np.random.default_rng(seed)

        self.states: list[RobotInfoState] = []
        for i in range(n_robots):
            is_b = i in self.beacon_ids
            st = RobotInfoState(
                robot_id=i,
                is_beacon=is_b,
                has_cue=is_b,
                estimated_target=self.target_center.copy() if is_b else None,
                confident=is_b,
            )
            self.states.append(st)

    def process_episodes(self, episodes: list[EncounterEpisode]) -> list[dict[str, object]]:
        """Apply proximity-gated information exchange; return per-exposure records (including failures)."""
        exchange_logs: list[dict[str, object]] = []
        for ep in episodes:
            i, j = ep.robot_i, ep.robot_j
            self.states[i].total_encounters += 1
            self.states[j].total_encounters += 1

            # Check if one party is an initially informed beacon and the other is uninformed
            for sender, receiver in ((i, j), (j, i)):
                if sender in self.beacon_ids and receiver not in self.beacon_ids:
                    st_r = self.states[receiver]
                    st_r.beacon_encounters += 1
                    if self.mechanism == "single_cue":
                        # Task A: concave single-hit acquisition Psi_1(c) = 1 - (1 - p)^c
                        delivered = bool(self.rng.random() < self.single_cue_p)
                        if delivered:
                            st_r.has_cue = True
                            st_r.confident = True
                            st_r.estimated_target = self.target_center.copy()
                        exchange_logs.append({
                            "sender": sender,
                            "receiver": receiver,
                            "time_s": ep.trigger_time_s,
                            "duration_s": ep.duration_s,
                            "success": delivered,
                            "confident_after": st_r.confident,
                            "beacon_encounters": st_r.beacon_encounters,
                        })
                    else:
                        # Task B: noisy 2D Gaussian measurement z_k = x* + N(0, sigma^2 I)
                        z_k = self.target_center + self.rng.normal(0.0, self.gaussian_sigma_m, size=2)
                        st_r.observations.append(z_k)
                        x_hat = np.mean(st_r.observations, axis=0)
                        st_r.estimated_target = x_hat
                        if len(st_r.observations) >= self.min_confidence_obs:
                            st_r.confident = True
                        err = float(np.linalg.norm(x_hat - self.target_center))
                        exchange_logs.append({
                            "sender": sender,
                            "receiver": receiver,
                            "time_s": ep.trigger_time_s,
                            "duration_s": ep.duration_s,
                            "success": st_r.confident,
                            "confident_after": st_r.confident,
                            "beacon_encounters": st_r.beacon_encounters,
                            "estimate_error_m": err,
                        })
        return exchange_logs
