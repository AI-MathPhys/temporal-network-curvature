"""Standalone Georgia Tech Robotarium hardware submission script.

Self-contained single-file script using ONLY permitted Robotarium dependencies
(``numpy``, ``rps``) for direct upload to https://www.robotarium.gatech.edu.
Configure ``CONDITION_ORGANIZATION`` (``"persistent"`` or ``"rotating"``) and
``CONDITION_MECHANISM`` (``"single_cue"`` or ``"uncertain_evidence"``) for each
confirmatory hardware run (4 conditions x 10 reps = 40 physical trials).
"""
from __future__ import annotations

import json
import math
import numpy as np
import rps.robotarium as robotarium
from rps.utilities.barrier_certificates import create_si_barrier_certificate_with_boundary
from rps.utilities.controllers import create_si_position_controller
from rps.utilities.transformations import create_si_to_uni_dynamics_with_backwards_motion

# --- Confirmatory physical run settings (edit per submitted job) ---
CONDITION_ORGANIZATION = "rotating"        # "persistent" | "rotating"
CONDITION_MECHANISM = "single_cue"         # "single_cue" | "uncertain_evidence"
TRIAL_SEED = 20261211

N_ROBOTS = 8
BEACON_IDS = {0, 1}
DT = 0.033
INFO_STEPS = int(round(72.0 / DT))
NAV_STEPS = int(round(36.0 / DT))
N_EPOCHS = 6
EPOCH_DUR_S = 12.0
ENC_RADIUS = 0.28
ENC_SEP_RADIUS = 0.34
ENC_MIN_STEPS = 10
TARGET_CENTER = np.array([0.95, 0.0])
SLOT_RADIUS = 0.34
ARRIVAL_TOL = 0.28
SINGLE_CUE_P = 0.80
GAUSS_SIGMA = 0.32
MIN_CONF_OBS = 3

STATIONS = np.array([[-0.80, 0.44], [0.12, 0.44], [-0.80, -0.44], [0.12, -0.44]])


def main() -> None:
    rng = np.random.default_rng(TRIAL_SEED)
    angles = np.linspace(0.0, 2.0 * math.pi, N_ROBOTS, endpoint=False)
    init_poses = np.vstack([
        -0.35 + 0.72 * np.cos(angles),
        0.52 * np.sin(angles),
        angles + math.pi,
    ])
    offsets = np.vstack([SLOT_RADIUS * np.cos(angles), SLOT_RADIUS * np.sin(angles)])

    uninf = list(range(2, N_ROBOTS))
    rng.shuffle(uninf)
    pairings = []
    for ep in range(N_EPOCHS):
        if CONDITION_ORGANIZATION == "persistent":
            pairs = [(0, uninf[0]), (1, uninf[1]), (uninf[2], uninf[3]), (uninf[4], uninf[5])]
        else:
            u0, u1 = uninf[ep % 6], uninf[(ep + 3) % 6]
            rem = [u for u in uninf if u not in (u0, u1)]
            sh = ep % 3
            pairs = [(0, u0), (1, u1), (rem[0], rem[1 + sh]),
                     tuple(x for x in rem if x not in (rem[0], rem[1 + sh]))]
        pairings.append(pairs)

    r = robotarium.Robotarium(number_of_robots=N_ROBOTS, show_figure=False, initial_conditions=init_poses, sim_in_real_time=False)
    pos_ctrl = create_si_position_controller(x_velocity_gain=2.5, y_velocity_gain=2.5, velocity_magnitude_limit=0.18)
    barrier = create_si_barrier_certificate_with_boundary(
        barrier_gain=150.0, safety_radius=0.15, magnitude_limit=0.18,
        boundary_points=np.array([-1.52, 1.52, -0.92, 0.92]),
    )
    si_to_uni = create_si_to_uni_dynamics_with_backwards_motion(linear_velocity_gain=1.0, angular_velocity_limit=np.pi)

    pair_state = {(i, j): "sep" for i in range(N_ROBOTS) for j in range(i + 1, N_ROBOTS)}
    pair_cnt = {k: 0 for k in pair_state}
    confident = [i in BEACON_IDS for i in range(N_ROBOTS)]
    est = [TARGET_CENTER.copy() if i in BEACON_IDS else None for i in range(N_ROBOTS)]
    obs = [[] for _ in range(N_ROBOTS)]
    enc_log = []

    for step in range(INFO_STEPS + NAV_STEPS):
        t_s = step * DT
        poses = r.get_poses()
        xi = poses[:2, :]

        if step < INFO_STEPS:
            for i in range(N_ROBOTS):
                for j in range(i + 1, N_ROBOTS):
                    d = float(np.linalg.norm(poses[:2, i] - poses[:2, j]))
                    k = (i, j)
                    if pair_state[k] == "sep" and d <= ENC_RADIUS:
                        pair_state[k], pair_cnt[k] = "app", 1
                    elif pair_state[k] == "app":
                        if d <= ENC_RADIUS:
                            pair_cnt[k] += 1
                            if pair_cnt[k] >= ENC_MIN_STEPS:
                                pair_state[k] = "eng"
                                for snd, rcv in ((i, j), (j, i)):
                                    if snd in BEACON_IDS and rcv not in BEACON_IDS:
                                        if CONDITION_MECHANISM == "single_cue":
                                            if rng.random() < SINGLE_CUE_P:
                                                confident[rcv] = True
                                                est[rcv] = TARGET_CENTER.copy()
                                        else:
                                            obs[rcv].append(TARGET_CENTER + rng.normal(0.0, GAUSS_SIGMA, size=2))
                                            est[rcv] = np.mean(obs[rcv], axis=0)
                                            if len(obs[rcv]) >= MIN_CONF_OBS:
                                                confident[rcv] = True
                                        enc_log.append({"t": round(t_s, 3), "snd": snd, "rcv": rcv, "conf": confident[rcv]})
                        else:
                            pair_state[k], pair_cnt[k] = "sep", 0
                    elif pair_state[k] == "eng" and d >= ENC_SEP_RADIUS:
                        pair_state[k], pair_cnt[k] = "sep", 0

            ep = min(N_EPOCHS - 1, int(t_s // EPOCH_DUR_S))
            frac = (t_s - ep * EPOCH_DUR_S) / EPOCH_DUR_S
            half_sep = 0.110 if frac < 0.62 else (0.42 if CONDITION_ORGANIZATION == "persistent" else 0.28)
            y_exc = (0.30 * (1 if ep % 2 == 0 else -1)) if (frac >= 0.62 and CONDITION_ORGANIZATION == "persistent") else 0.0
            x_goal = np.zeros((2, N_ROBOTS))
            for pidx, (ra, rb) in enumerate(pairings[ep]):
                st = STATIONS[pidx]
                yt = float(np.clip(st[1] + y_exc, -0.82, 0.82))
                x_goal[:, ra] = [float(np.clip(st[0] - half_sep, -1.42, 1.42)), yt]
                x_goal[:, rb] = [float(np.clip(st[0] + half_sep, -1.42, 1.42)), yt]
        else:
            x_goal = poses[:2, :].copy()
            for i in range(N_ROBOTS):
                if confident[i] and est[i] is not None:
                    g = est[i] + offsets[:, i]
                    x_goal[:, i] = [np.clip(g[0], -1.42, 1.42), np.clip(g[1], -0.84, 0.84)]
                else:
                    x_goal[:, i] = [-1.25 + 0.08 * (i % 3), -0.72 + 0.24 * i]

        dxi = pos_ctrl(xi, x_goal)
        for j in range(N_ROBOTS):
            if float(np.linalg.norm(x_goal[:, j] - xi[:, j])) < 0.03:
                dxi[:, j] = 0.0
        r.set_velocities(np.arange(N_ROBOTS), si_to_uni(barrier(dxi, xi), poses))
        r.step()

    final_poses = r.get_poses()
    arrived = [
        bool(confident[i] and float(np.linalg.norm(final_poses[:2, i] - (TARGET_CENTER + offsets[:, i]))) <= ARRIVAL_TOL)
        for i in range(2, N_ROBOTS)
    ]
    print(json.dumps({
        "organization": CONDITION_ORGANIZATION,
        "mechanism": CONDITION_MECHANISM,
        "uninformed_arrival_fraction": float(np.mean(arrived)),
        "n_beacon_encounters": len(enc_log),
    }))


if __name__ == "__main__":
    main()
