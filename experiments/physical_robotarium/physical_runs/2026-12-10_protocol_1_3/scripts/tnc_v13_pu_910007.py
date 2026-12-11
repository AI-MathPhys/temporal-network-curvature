"""Standalone Robotarium pilot: validate locally before portal submission.

Eight robots, six feedback-paced cue tours within 300 seconds, then 60 seconds of navigation.
Only robots 0 and 1 supply cues; this is not onboard wireless communication.
Uses official Robotarium 2.1.0, NumPy, and Python standard library.
Full initialization, unicycle/boundary barriers, and final diagnostics stay on.

Protocol 1.3-pilot uses identical physical tours in both organizations, with
scheduled proximity-gated virtual cues: 12 total, concentrated or distributed.
This tests the allocation of virtual information, not spontaneous radio contacts.
Older frozen results do not apply to this version.
Writes JSON summary and compressed NumPy trace; also prints the summary.
The portal documents returned files and stdout logs; JSON/NPZ transfer still needs
an authorized physical pilot. Local validation does not authorize submission.
"""
from __future__ import annotations
import json
import math
import random
from pathlib import Path
import numpy as np
import rps.robotarium as robotarium
from rps.utilities.barrier_certificates import create_uni_barrier_certificate_with_boundary
from rps.utilities.controllers import create_si_position_controller
from rps.utilities.transformations import create_si_to_uni_dynamics_with_backwards_motion

# Edit these three settings for another arm/replicate.
CONDITION_ORGANIZATION = "persistent"  # persistent | rotating
CONDITION_MECHANISM = "uncertain_evidence"   # single_cue | uncertain_evidence
TRIAL_SEED = 910007
PROTOCOL_VERSION = "1.3-pilot"
N_ROBOTS = 8
BEACON_IDS = {0, 1}
DT = 0.033
INFO_STEPS = int(math.ceil(300.0 / DT))
NAV_STEPS = int(round(60.0 / DT))
N_EPOCHS = 6
ENC_RADIUS = 0.46
ENC_SEP_RADIUS = 0.54
ENC_MIN_DURATION_S = 0.30
TARGET_CENTER = np.array([0.95, 0.0])
SLOT_RADIUS = 0.34
ARRIVAL_TOL = 0.28
SINGLE_CUE_P = 0.80
GAUSS_SIGMA = 0.32
MIN_CONF_OBS = 3
SAFETY_RADIUS = 0.20
COMMAND_SPEED = 0.16
WHEEL_RIM_SPEED_LIMIT = 0.19
GOAL_MIN = np.array([-1.42, -0.84])
GOAL_MAX = np.array([1.42, 0.84])


def validate_settings():
    if CONDITION_ORGANIZATION not in ("persistent", "rotating"):
        raise ValueError("Unknown encounter organization")
    if CONDITION_MECHANISM not in ("single_cue", "uncertain_evidence"):
        raise ValueError("Unknown information mechanism")
    if N_ROBOTS != 8 or BEACON_IDS != {0, 1}:
        raise ValueError("This design requires eight robots and beacons 0,1")
    if not isinstance(TRIAL_SEED, int) or not 0 <= TRIAL_SEED < 2**32:
        raise ValueError("TRIAL_SEED must be an integer in [0, 2**32)")
    if INFO_STEPS <= 0 or NAV_STEPS <= 0 or (INFO_STEPS + NAV_STEPS) * DT >= 600:
        raise ValueError("Invalid phase duration")
    if not 0 < SAFETY_RADIUS < ENC_RADIUS < ENC_SEP_RADIUS:
        raise ValueError("Invalid encounter/safety radii")


def build_pairings(seed, organization):
    if organization not in ("persistent", "rotating"):
        raise ValueError("Unknown encounter organization")
    uninformed = list(range(2, N_ROBOTS))
    np.random.default_rng(seed).shuffle(uninformed)
    return [[(b, uninformed[3 * b + (ep % 3 if organization == 'rotating' else 0)])
             for b in range(2)] for ep in range(N_EPOCHS)]


def initial_layout(seed):
    """Spaced side columns; no central ring to obstruct initialization routes."""
    recipients = np.arange(2, 8)
    np.random.default_rng(seed).shuffle(recipients)
    poses = np.zeros((3, 8))
    for b, sign in enumerate((-1, 1)):
        poses[:, b] = [sign * .7, -.6, np.pi / 2]
        for k, receiver in enumerate(recipients[3*b:3*b+3]):
            poses[:, receiver] = [sign * 1.1, -.6 + .6*k, np.pi/2]
    return poses


class CueTour:
    """Advance on measured geometry, independent of cue selection or response.

    Both beacons visit every recipient in each tour. All visits require a real
    dwell, including those carrying no cue. Thus organization cannot alter motion.
    The caller selects the 12 transmitting visits only after geometry validation.
    """
    def __init__(self, home_xy):
        self.home_xy = home_xy.copy()
        self.groups = []
        for sign in (-1, 1):
            ids = [i for i in range(2, 8) if np.sign(home_xy[0, i]) == sign]
            self.groups.append(sorted(ids, key=lambda i: home_xy[1, i]))
        self.stage = 0
        self.ready_since = None
        self.transitions = []
        self.contacts = []
        self.completion_s = None

    def goals(self):
        goals = self.home_xy.copy()
        slot = self.stage % 6
        for b, sign in enumerate((-1, 1)):
            if self.stage >= N_EPOCHS * 6:
                goals[:, b] = [sign * .4, -.6]
            elif slot < 3:
                goals[:, b] = [sign * .7, -.6 + .6 * slot]
            elif slot == 3:
                goals[:, b] = [sign * .4, .6]
            elif slot == 4:
                goals[:, b] = [sign * .4, -.6]
            else:
                goals[:, b] = [sign * .7, -.6]
        return goals

    def update(self, xy, time_s):
        if self.stage >= N_EPOCHS * 6:
            return []
        slot, epoch = self.stage % 6, self.stage // 6
        reached = bool(np.all(np.linalg.norm(xy[:, :2] - self.goals()[:, :2], axis=0) <= .025))
        events = []
        if slot < 3:
            recipients = [self.groups[b][slot] for b in (0, 1)]
            distances = [float(np.linalg.norm(xy[:, b] - xy[:, recipients[b]])) for b in (0, 1)]
            reached = reached and max(distances) <= ENC_RADIUS
            if reached:
                if self.ready_since is None:
                    self.ready_since = time_s
                reached = time_s - self.ready_since + 1e-12 >= ENC_MIN_DURATION_S
                if reached:
                    events = [{'i': b, 'j': recipients[b], 'epoch': epoch, 'stage': self.stage,
                               'start_s': self.ready_since, 'time_s': time_s, 'distance_m': distances[b]}
                              for b in (0, 1)]
                    self.contacts.extend(events)
            else:
                self.ready_since = None
        if reached:
            self.transitions.append({'stage': self.stage, 'time_s': time_s})
            self.stage += 1
            self.ready_since = None
            if self.stage == N_EPOCHS * 6:
                self.completion_s = time_s
        return events


class EncounterDetector:
    """One event after 0.30 s continuously close; re-arm after separation."""
    def __init__(self):
        self.started = {}
        self.engaged = set()

    def update(self, xy, time_s):
        events = []
        for i in range(N_ROBOTS):
            for j in range(i + 1, N_ROBOTS):
                pair = (i, j)
                distance = float(np.linalg.norm(xy[:, i] - xy[:, j]))
                if pair in self.engaged:
                    if distance >= ENC_SEP_RADIUS:
                        self.engaged.remove(pair)
                        self.started.pop(pair, None)
                elif distance <= ENC_RADIUS:
                    start = self.started.setdefault(pair, time_s)
                    if time_s - start + 1e-12 >= ENC_MIN_DURATION_S:
                        self.engaged.add(pair)
                        events.append({"i": i, "j": j, "start_s": start,
                                       "time_s": time_s, "distance_m": distance})
                else:
                    self.started.pop(pair, None)
        return events


def navigation_goals(confident, estimates, offsets):
    goals = np.zeros((2, N_ROBOTS))
    for i in range(N_ROBOTS):
        goals[:, i] = (estimates[i] + offsets[:, i] if confident[i]
                       else [-1.25 + 0.08 * (i % 3), -0.72 + 0.24 * i])
    return np.clip(goals, GOAL_MIN[:, None], GOAL_MAX[:, None])


def limit_wheel_speeds(dxu, base_length):
    """Uniform scaling toward zero preserves barrier feasibility in the safe set.

    Keep all robots' relative velocities; do not clip individual wheels.
    The limit includes a margin below the official 0.20 m/s wheel rim limit.
    """
    rim = np.vstack((dxu[0] - 0.5 * base_length * dxu[1],
                     dxu[0] + 0.5 * base_length * dxu[1]))
    scale = max(1.0, float(np.max(np.abs(rim))) / WHEEL_RIM_SPEED_LIMIT)
    return dxu / scale


def motion_commands(desired, poses, converter):
    """Hold at waypoints; align heading before translating into narrow lanes."""
    commands = converter(desired, poses)
    active = np.linalg.norm(desired, axis=0) > 1e-12
    angle = np.arctan2(desired[1], desired[0]) - poses[2]
    error = .5 * np.arctan2(np.sin(2 * angle), np.cos(2 * angle))
    commands[0, np.abs(error) > .25] = 0.0
    commands[:, ~active] = 0.0
    return commands


def main():
    validate_settings()
    # The official initializer uses Python random and NumPy's legacy RNG.
    random.seed(TRIAL_SEED)
    np.random.seed(TRIAL_SEED)
    response_rng = [np.random.default_rng(np.random.SeedSequence([TRIAL_SEED, 777, i]))
                    for i in range(N_ROBOTS)]
    angles = np.linspace(0.0, 2.0 * math.pi, N_ROBOTS, endpoint=False)
    init_poses = initial_layout(TRIAL_SEED)
    offsets = np.vstack([SLOT_RADIUS * np.cos(angles), SLOT_RADIUS * np.sin(angles)])
    pairings = build_pairings(TRIAL_SEED, CONDITION_ORGANIZATION)
    tour = CueTour(init_poses[:2])
    pos_ctrl = create_si_position_controller(x_velocity_gain=2.5, y_velocity_gain=2.5,
                                             velocity_magnitude_limit=COMMAND_SPEED)
    barrier = create_uni_barrier_certificate_with_boundary(
        barrier_gain=150.0, safety_radius=SAFETY_RADIUS, projection_distance=0.03,
        velocity_magnitude_limit=COMMAND_SPEED,
        boundary_points=np.array([-1.52, 1.52, -0.92, 0.92]))
    si_to_uni = create_si_to_uni_dynamics_with_backwards_motion(
        linear_velocity_gain=1.0, angular_velocity_limit=np.pi)
    detector = EncounterDetector()
    confident = np.array([i in BEACON_IDS for i in range(N_ROBOTS)])
    estimates = [TARGET_CENTER.copy() if i in BEACON_IDS else None for i in range(N_ROBOTS)]
    observations = [[] for _ in range(N_ROBOTS)]
    encounter_counts = np.zeros(N_ROBOTS, dtype=int)
    arrival_times = [None] * N_ROBOTS
    travel = np.zeros((2, N_ROBOTS))
    encounters, exchanges = [], []
    total_steps = INFO_STEPS + NAV_STEPS
    trace_poses = np.empty((total_steps + 1, 3, N_ROBOTS))
    trace_controls = np.empty((total_steps, 2, N_ROBOTS))
    trace_goals = np.empty_like(trace_controls)
    trace_confidence = np.empty((total_steps + 1, N_ROBOTS), dtype=bool)
    phase_start = INFO_STEPS * DT
    prefix = f"robotarium_{CONDITION_ORGANIZATION}_{CONDITION_MECHANISM}_{TRIAL_SEED}"

    r = robotarium.Robotarium(number_of_robots=N_ROBOTS, show_figure=False,
                              initial_conditions=init_poses, sim_in_real_time=False,
                              skip_initialization=False)
    pose_read = False
    last_xy = None
    try:
        if not math.isclose(r.TIME_STEP, DT):
            raise RuntimeError("Simulator/control time step does not match protocol")
        for step in range(total_steps):
            time_s = step * DT
            poses = r.get_poses()
            pose_read = True
            xy = poses[:2]
            if last_xy is not None:
                travel[int(step - 1 >= INFO_STEPS)] += np.linalg.norm(xy - last_xy, axis=0)
            last_xy = xy.copy()
            trace_poses[step] = poses
            if step < INFO_STEPS:
                encounters.extend(detector.update(xy, time_s))
                for episode in tour.update(xy, time_s):
                    if (episode['i'], episode['j']) not in pairings[episode['epoch']]:
                        continue
                    for sender, receiver in ((episode['i'], episode['j']), (episode['j'], episode['i'])):
                        if sender not in BEACON_IDS or receiver in BEACON_IDS:
                            continue
                        encounter_counts[receiver] += 1
                        rng = response_rng[receiver]
                        success = True
                        if CONDITION_MECHANISM == "single_cue":
                            success = bool(rng.random() < SINGLE_CUE_P)
                            if success:
                                confident[receiver] = True
                                estimates[receiver] = TARGET_CENTER.copy()
                        else:
                            observations[receiver].append(TARGET_CENTER + rng.normal(0, GAUSS_SIGMA, size=2))
                            estimates[receiver] = np.mean(observations[receiver], axis=0)
                            confident[receiver] = len(observations[receiver]) >= MIN_CONF_OBS
                        exchanges.append({"time_s": time_s, "sender": sender, "receiver": receiver,
                                          "epoch": episode['epoch'], "start_s": episode['start_s'],
                                          "distance_m": episode['distance_m'],
                                          "success": success, "confident": bool(confident[receiver]),
                                          "observation_count": len(observations[receiver]),
                                          "estimate": estimates[receiver].tolist() if estimates[receiver] is not None else None})
                goals = tour.goals()
            else:
                goals = navigation_goals(confident, estimates, offsets)
                for i in range(2, N_ROBOTS):
                    if confident[i] and arrival_times[i] is None and np.linalg.norm(xy[:, i] - TARGET_CENTER - offsets[:, i]) <= ARRIVAL_TOL:
                        arrival_times[i] = time_s - phase_start
            desired = pos_ctrl(xy, goals)
            desired[:, np.linalg.norm(goals - xy, axis=0) < 0.01] = 0.0
            # Safety filter AFTER conversion to the commands robots actually execute.
            dxu = limit_wheel_speeds(barrier(motion_commands(desired, poses, si_to_uni), poses), r.BASE_LENGTH)
            if not np.isfinite(dxu).all():
                raise RuntimeError("Non-finite motion command")
            trace_controls[step], trace_goals[step] = dxu, goals
            trace_confidence[step] = confident
            r.set_velocities(np.arange(N_ROBOTS), dxu)
            r.step()
            pose_read = False

        final_poses = r.get_poses()
        pose_read = True
        trace_poses[-1], trace_confidence[-1] = final_poses, confident
        travel[1] += np.linalg.norm(final_poses[:2] - last_xy, axis=0)
        errors = np.linalg.norm(final_poses[:2] - TARGET_CENTER[:, None] - offsets, axis=0)
        arrived = confident & (errors <= ARRIVAL_TOL)
        for i in range(2, N_ROBOTS):
            if arrived[i] and arrival_times[i] is None:
                arrival_times[i] = NAV_STEPS * DT
        summary = {
            "protocol_version": PROTOCOL_VERSION, "run_id": prefix, "seed": TRIAL_SEED,
            "organization": CONDITION_ORGANIZATION, "mechanism": CONDITION_MECHANISM,
            "n_robots": N_ROBOTS, "information_duration_s": phase_start,
            "navigation_duration_s": NAV_STEPS * DT,
            "parameters": {"dt_s": DT, "safety_radius_m": SAFETY_RADIUS,
                           "command_speed_m_s": COMMAND_SPEED, "wheel_rim_limit_m_s": WHEEL_RIM_SPEED_LIMIT,
                           "encounter_radius_m": ENC_RADIUS, "separation_radius_m": ENC_SEP_RADIUS,
                           "encounter_min_duration_s": ENC_MIN_DURATION_S, "single_cue_p": SINGLE_CUE_P,
                           "gaussian_sigma_m": GAUSS_SIGMA, "minimum_observations": MIN_CONF_OBS,
                           "arrival_tolerance_m": ARRIVAL_TOL, "slot_radius_m": SLOT_RADIUS,
                           "n_epochs": N_EPOCHS, "tour_waypoint_acceptance_m": .025,
                           "waypoint_tolerance_m": .01, "heading_alignment_threshold_rad": .25,
                           "target_center_m": TARGET_CENTER.tolist()},
            "uninformed_arrival_fraction": float(np.mean(arrived[2:])),
            "uninformed_confident_fraction": float(np.mean(confident[2:])),
            "n_beacon_encounters": len(exchanges), "n_proximity_episodes": len(encounters),
            "schedule_complete": len(exchanges) == 2 * N_EPOCHS and tour.completion_s is not None,
            "tour_completion_s": tour.completion_s, "tour_waypoint_completions": tour.transitions,
            "tour_contacts": tour.contacts,
            "cue_policy": "one scheduled proximity-gated virtual cue per beacon per epoch; identical motion across organizations",
            "per_robot_encounters": encounter_counts.tolist(),
            "per_robot_arrived": arrived.tolist(), "per_robot_error_m": errors.tolist(),
            "first_arrival_times_s": arrival_times, "travel_information_m": travel[0].tolist(),
            "travel_navigation_m": travel[1].tolist(), "final_poses": final_poses.tolist(),
            "pairings": pairings, "encounters": encounters, "exchanges": exchanges,
            "trajectory_file": prefix + "_trace.npz",
            "interpretation": "Controlled virtual cue allocation with identical information-phase motion; version-specific simulator predictions only."
        }
        Path(prefix + "_summary.json").write_text(json.dumps(summary, indent=2, allow_nan=False), encoding="utf-8")
        np.savez_compressed(prefix + "_trace.npz", time_s=np.arange(total_steps + 1) * DT,
                            poses=trace_poses, controls=trace_controls, goals=trace_goals,
                            confident=trace_confidence)
        print(json.dumps(summary, allow_nan=False))
        return summary
    finally:
        # Explicit stop, including on a measurement/export exception.
        if not pose_read:
            r.get_poses()
        r.set_velocities(np.arange(N_ROBOTS), np.zeros((2, N_ROBOTS)))
        r.step()
        r.debug()


if __name__ == "__main__":
    main()
