"""TNC Experiment B. Standalone Robotarium script, one frozen condition.
Offers are software events gated by physical visits. Only measured out-and-back
motion earns a completed task. All positions in metres and times in nominal ticks.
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

SCHEDULE = "A"
CAPACITY = 1
SEED = 930001
VERSION = "TNC-B1"
N_ROBOTS = 8
N_EPOCHS = 6
DT = 0.033
INFO_STEPS = math.ceil(240 / DT)
TASK_STEPS = math.ceil(60 / DT)
SAFETY_RADIUS = .20
COMMAND_SPEED = .16
WHEEL_RIM_SPEED_LIMIT = .19
ENC_RADIUS = .46
ENC_MIN_DURATION_S = .30
TASK_RADIUS = .05
HOLD_TICKS = 10  # 11 consecutive measurements spanning 0.330 seconds
LEG_M = .45


def offers(seed, schedule):
    """Rows within each beacon's column. One offer per beacon per tour."""
    if schedule not in ("A", "B"):
        raise ValueError("Unknown schedule")
    rng = np.random.default_rng([seed, 204])
    columns = []
    for b in range(2):
        heavy = (seed + b) % 3
        if schedule == "A":
            slots = [heavy]*4 + [(heavy+1)%3, (heavy+2)%3]
        elif b == seed % 2:
            omitted = (seed // 2) % 3
            slots = [(omitted+1)%3, (omitted+2)%3]*3
        else:
            slots = [0, 1, 2]*2
        columns.append(rng.permutation(slots).tolist())
    return columns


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


class OfferTour:
    """Advance on measured geometry, independent of offer selection or response.

    Both beacons visit every recipient in each tour. All visits require a real
    dwell, including those carrying no offer. Thus organization cannot alter motion.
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
                goals[:, b] = [sign * .28, -.3]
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


class Shuttles:
    """Home, checkpoint, home. Repeat checkpoint/home only for a second job."""
    def __init__(self, home, accepted):
        self.home = home.copy()
        self.away = home.copy()
        self.away[0, 2:] -= np.sign(home[0, 2:]) * LEG_M
        self.accepted = accepted.copy()
        self.phase = [0]*8
        self.since = [None]*8
        self.peak = [0.0]*8
        self.events = []
        self.done = [0]*8

    def update(self, step, xy):
        goals = self.home.copy()
        for j in range(2, 8):
            if self.done[j] == self.accepted[j]:
                continue
            dest = self.away if self.phase[j] % 2 else self.home
            error = float(np.linalg.norm(xy[:, j] - dest[:, j]))
            if error > TASK_RADIUS:
                self.since[j] = None
            else:
                if self.since[j] is None:
                    self.since[j], self.peak[j] = step, 0.0
                self.peak[j] = max(self.peak[j], error)
                if step - self.since[j] >= HOLD_TICKS:
                    phase = self.phase[j]
                    self.events.append([j, phase, self.since[j], step,
                                        self.peak[j], *xy[:, j].tolist()])
                    if phase > 0 and phase % 2 == 0:
                        self.done[j] += 1
                    self.phase[j] += 1
                    self.since[j] = None
            if self.phase[j] % 2 and self.done[j] < self.accepted[j]:
                goals[:, j] = self.away[:, j]
        return goals


def main():
    if CAPACITY not in (1, 2) or not 0 <= SEED < 2**32:
        raise ValueError("Invalid condition")
    random.seed(SEED)
    np.random.seed(SEED)
    slots = offers(SEED, SCHEDULE)
    init = initial_layout(SEED)
    tour = OfferTour(init[:2])
    home = init[:2].copy()
    home[:, :2] = [[-.28, .28], [-.30, -.30]]
    offered, accepted, events = [0]*8, [0]*8, []
    task = None
    name = f"tncb_{SCHEDULE}_k{CAPACITY}_{SEED}"
    total = INFO_STEPS + TASK_STEPS
    path = np.empty((total+1, 3, 8))
    controls = np.empty((total, 2, 8))
    goals_trace = np.empty_like(controls)
    indices = np.arange(8)
    pos_ctrl = create_si_position_controller(x_velocity_gain=2.5, y_velocity_gain=2.5,
                                             velocity_magnitude_limit=COMMAND_SPEED)
    barrier = create_uni_barrier_certificate_with_boundary(
        barrier_gain=150.0, safety_radius=SAFETY_RADIUS, projection_distance=0.03,
        velocity_magnitude_limit=COMMAND_SPEED,
        boundary_points=np.array([-1.52, 1.52, -0.92, 0.92]))
    si_to_uni = create_si_to_uni_dynamics_with_backwards_motion(
        linear_velocity_gain=1.0, angular_velocity_limit=np.pi)
    r = robotarium.Robotarium(number_of_robots=8, show_figure=False,
                              initial_conditions=init, sim_in_real_time=False,
                              skip_initialization=False)
    have_pose = False
    try:
        if not math.isclose(r.TIME_STEP, DT):
            raise RuntimeError("Unexpected control interval")
        for step in range(total+1):
            pose = r.get_poses()
            have_pose = True
            if not np.isfinite(pose).all():
                raise RuntimeError("Invalid pose")
            path[step] = pose
            xy = pose[:2]
            if step < INFO_STEPS:
                for visit in tour.update(xy, step*DT):
                    b, j, epoch = visit["i"], visit["j"], visit["epoch"]
                    if visit["stage"] % 6 == slots[b][epoch]:
                        offered[j] += 1
                        take = accepted[j] < CAPACITY
                        accepted[j] += int(take)
                        events.append([epoch, b, j, step, take])
                goals = tour.goals()
            else:
                if task is None:
                    complete = tour.completion_s is not None and len(events) == 12
                    # Incomplete offerings are logged as a protocol failure, never imputed.
                    task = Shuttles(home, accepted if complete else [0]*8)
                goals = task.update(step, xy)
            if step == total:
                break
            desired = pos_ctrl(xy, goals)
            desired[:, np.linalg.norm(goals-xy, axis=0) < .01] = 0
            dxu = limit_wheel_speeds(barrier(motion_commands(desired, pose, si_to_uni), pose), r.BASE_LENGTH)
            if not np.isfinite(dxu).all():
                raise RuntimeError("Invalid command")
            controls[step], goals_trace[step] = dxu, goals
            r.set_velocities(indices, dxu)
            r.step()
            have_pose = False
    finally:
        if not have_pose:
            r.get_poses()
        r.set_velocities(indices, np.zeros((2, 8)))
        r.step()

    # The portal has returned stdout without NPZ. Preserve auditable evidence there.
    xy = path[:, :2]
    centers = xy + .025*np.stack((np.cos(path[:, 2]), np.sin(path[:, 2])), axis=1)
    pairs = np.triu_indices(8, 1)
    def minimum(points):
        return float(np.linalg.norm(points[:, :, pairs[0]]-points[:, :, pairs[1]], axis=1).min())
    visits = []
    for v in tour.contacts:
        b, j = v["i"], v["j"]
        k, end = round(v["start_s"]/DT), round(v["time_s"]/DT)
        d = np.linalg.norm(xy[k:end+1, :, b]-xy[k:end+1, :, j], axis=1)
        visits.append([v["stage"], b, j, k, end, float(d.max())])
    summary = dict(protocol=VERSION, name=name, seed=SEED, schedule=SCHEDULE, capacity=CAPACITY,
                   dt=DT, info_steps=INFO_STEPS, task_steps=TASK_STEPS, slots=slots,
                   home=home.tolist(), checkpoint=task.away.tolist(), task_radius=TASK_RADIUS,
                   hold_ticks=HOLD_TICKS, schedule_complete=complete, tour_s=tour.completion_s,
                   stages=[round(e["time_s"]/DT) for e in tour.transitions],
                   visits=visits, offers=events, offered=offered, accepted=accepted,
                   milestones=task.events, completed=task.done, score=sum(task.done),
                   initial=path[0].tolist(), task_start=path[INFO_STEPS].tolist(),
                   final=path[-1].tolist(), stopped=True, min_center_m=minimum(centers),
                   min_pose_m=minimum(xy), xy_max=np.abs(xy).max(axis=(0, 2)).tolist(),
                   peak_rim=float((abs(controls[:, 0]) + r.BASE_LENGTH*.5*abs(controls[:, 1])).max()),
                   travel_m=np.linalg.norm(np.diff(xy[INFO_STEPS:], axis=0), axis=1).sum(axis=0).tolist())
    line = json.dumps(summary, separators=(",", ":"), allow_nan=False)
    print("TNCB_RESULT " + line, flush=True)
    r.debug()
    try:
        Path(name+".json").write_text(line, encoding="utf8")
        np.savez_compressed(name+".npz", poses=path, controls=controls, goals=goals_trace)
    except OSError as exc:
        print("Optional local files unavailable:", type(exc).__name__)
    return summary


if __name__ == "__main__":
    main()
