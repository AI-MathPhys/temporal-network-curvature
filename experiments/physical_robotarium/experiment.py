"""Run official Georgia Tech Robotarium simulator trials for response-dependent collective navigation.

Uses the official ``rps.robotarium.Robotarium`` (v2.1.0), ``create_si_position_controller``,
``create_si_to_uni_mapping``, and ``create_uni_barrier_certificate`` (CVXOPT QP safety barrier).
Never bypasses official Robotarium collision-avoidance or boundary safety constraints.
"""
from __future__ import annotations

import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import argparse
import csv
import json
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any

import numpy as np
import rps.robotarium as robotarium
from rps.utilities.barrier_certificates import create_si_barrier_certificate_with_boundary
from rps.utilities.controllers import create_si_position_controller
from rps.utilities.transformations import create_si_to_uni_dynamics_with_backwards_motion

from experiments.common.event_schema import EventRecord, save_event_stream
from experiments.common.rank_spectrum import summarize_exposure_concentration
from .encounter_detector import ProximityEncounterDetector
from .information_response import InformationResponseEngine
from .motion_schedules import EncounterMotionScheduler, initial_ring_poses
from .navigation_controller import compute_navigation_goals, score_physical_navigation, slot_offsets


def run_single_robotarium_trial(params: dict[str, Any]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Execute one full 2-phase physical simulation trial inside official ``rps.robotarium``."""
    organization = str(params["organization"])
    mechanism = str(params["mechanism"])
    rate_label = str(params["rate_label"])
    rep_idx = int(params["rep_idx"])
    seed = int(params["seed"])
    cfg = params["cfg"]
    record_events = bool(params.get("record_events", False))

    n_robots = int(cfg["swarm_size"])
    dt = float(cfg["time_step_s"])
    info_s = float(cfg["information_phase_s"])
    nav_s = float(cfg["navigation_phase_s"])
    rate_cfg = cfg["factorial_design"]["encounter_rates"][rate_label]
    n_epochs = int(rate_cfg["n_epochs"])
    epoch_dur_s = float(rate_cfg["epoch_duration_s"])

    info_steps = int(round(info_s / dt))
    nav_steps = int(round(nav_s / dt))
    total_steps = info_steps + nav_steps

    # Shared initial positions across treatments for the same (rate, rep_idx)
    init_poses = initial_ring_poses(n_robots, seed=int(cfg["seed"]) + 1000 * rep_idx + (0 if rate_label == "low" else 500))

    r = robotarium.Robotarium(
        number_of_robots=n_robots,
        show_figure=False,
        initial_conditions=init_poses,
        sim_in_real_time=False,
        skip_initialization=bool(params.get("skip_initialization", True)),
    )

    position_ctrl = create_si_position_controller(
        x_velocity_gain=2.5,
        y_velocity_gain=2.5,
        velocity_magnitude_limit=0.18,
    )
    si_barrier = create_si_barrier_certificate_with_boundary(
        barrier_gain=150.0,
        safety_radius=float(cfg["safety_radius_m"]),
        magnitude_limit=0.18,
        boundary_points=np.array([-1.52, 1.52, -0.92, 0.92]),
    )
    si_to_uni_dyn = create_si_to_uni_dynamics_with_backwards_motion(
        linear_velocity_gain=1.0,
        angular_velocity_limit=np.pi,
    )

    detector = ProximityEncounterDetector(
        n_robots=n_robots,
        encounter_radius_m=float(cfg["encounter_radius_m"]),
        min_duration_s=float(cfg["encounter_min_duration_s"]),
        separation_radius_m=float(cfg["encounter_separation_m"]),
        time_step_s=dt,
    )
    scheduler = EncounterMotionScheduler(
        organization=organization,
        n_robots=n_robots,
        n_epochs=n_epochs,
        epoch_duration_s=epoch_dur_s,
        seed=seed,
    )
    target_center = np.asarray(cfg["target_center_m"], dtype=np.float64)
    offsets = slot_offsets(n_robots, slot_radius_m=float(cfg["target_slot_radius_m"]))
    response_engine = InformationResponseEngine(
        n_robots=n_robots,
        mechanism=mechanism,
        target_center=target_center,
        beacon_ids=tuple(range(int(cfg["initial_informed_robots"]))),
        single_cue_p=float(cfg["task_a_single_cue"]["acquisition_prob_p"]),
        gaussian_sigma_m=float(cfg["task_b_uncertain_evidence"]["measurement_sigma_m"]),
        min_confidence_obs=int(cfg["task_b_uncertain_evidence"]["min_confidence_obs"]),
        seed=seed + 777,
    )

    prev_xy = init_poses[:2, :].copy()
    travel_info_m = np.zeros(n_robots, dtype=np.float64)
    travel_nav_m = np.zeros(n_robots, dtype=np.float64)
    barrier_correction_sum = 0.0
    barrier_active_steps = 0
    arrival_times_s = np.full(n_robots, np.nan, dtype=np.float64)
    tol_m = float(cfg["arrival_tolerance_m"])

    event_dicts: list[dict[str, Any]] = []
    run_id = f"rob_{mechanism}_{organization}_{rate_label}_r{rep_idx:02d}"

    for step in range(total_steps):
        t_s = step * dt
        poses = r.get_poses()
        xy = poses[:2, :]
        step_dist = np.linalg.norm(xy - prev_xy, axis=0)
        if step < info_steps:
            travel_info_m += step_dist
        else:
            travel_nav_m += step_dist
        prev_xy = xy.copy()

        xi = poses[:2, :]

        if step < info_steps:
            new_eps = detector.update(poses, t_s)
            if new_eps:
                exchanges = response_engine.process_episodes(new_eps)
                if record_events:
                    for ex in exchanges:
                        event_dicts.append(EventRecord(
                            experiment_id="robotarium_sim",
                            run_id=run_id,
                            condition=f"{mechanism}__{organization}__{rate_label}",
                            timestamp=float(ex["time_s"]),
                            sender_id=f"robot-{int(ex['sender'])}",
                            receiver_id=f"robot-{int(ex['receiver'])}",
                            event_type="encounter",
                            message_id=mechanism,
                            success=bool(ex["success"]),
                            resource_cost=float(travel_info_m[int(ex["receiver"])]),
                            metadata={"duration_s": float(ex["duration_s"]), "beacon_encounters": int(ex["beacon_encounters"])},
                        ).to_dict())
            x_goal = scheduler.target_waypoints(t_s)
        else:
            if step == info_steps:
                detector.finalize(t_s)
            x_goal = compute_navigation_goals(poses, response_engine.states, offsets)
            # Track first physical arrival time for confident uninformed robots
            for i in range(int(cfg["initial_informed_robots"]), n_robots):
                if np.isnan(arrival_times_s[i]) and response_engine.states[i].confident:
                    true_slot = target_center + offsets[:, i]
                    if float(np.linalg.norm(xy[:, i] - true_slot)) <= tol_m:
                        arrival_times_s[i] = t_s - info_s

        dxi_des = position_ctrl(xi, x_goal)
        for j in range(n_robots):
            if float(np.linalg.norm(x_goal[:, j] - xi[:, j])) < 0.03:
                dxi_des[:, j] = 0.0

        dxi_safe = si_barrier(dxi_des, xi)
        corr_norm = float(np.linalg.norm(dxi_safe - dxi_des))
        barrier_correction_sum += corr_norm
        if corr_norm > 1e-3:
            barrier_active_steps += 1

        dxu_safe = si_to_uni_dyn(dxi_safe, poses)
        r.set_velocities(np.arange(n_robots), dxu_safe)
        r.step()

    final_poses = r.get_poses()
    nav_score = score_physical_navigation(
        final_poses,
        response_engine.states,
        target_center,
        offsets,
        arrival_tolerance_m=tol_m,
    )

    # Realized beacon->uninformed encounter multiplicity counts across uninformed robots
    uninformed_counts = np.array(
        [st.beacon_encounters for st in response_engine.states if not st.is_beacon],
        dtype=np.int64,
    )
    conc = summarize_exposure_concentration(uninformed_counts, m_max=8)

    # Per-robot acquisition outcome vs beacon encounter count (for empirical response curve Psi(c))
    per_robot_c = [int(st.beacon_encounters) for st in response_engine.states if not st.is_beacon]
    per_robot_arrived = []
    for st in response_engine.states:
        if not st.is_beacon:
            true_slot = target_center + offsets[:, st.robot_id]
            err = float(np.linalg.norm(final_poses[:2, st.robot_id] - true_slot))
            per_robot_arrived.append(int(st.confident and err <= tol_m))

    valid_arr_t = arrival_times_s[~np.isnan(arrival_times_s)]
    summary = {
        "execution_mode": "official_robotarium_simulator",
        "run_id": run_id,
        "mechanism": mechanism,
        "organization": organization,
        "rate_label": rate_label,
        "rep_idx": rep_idx,
        "seed": seed,
        "n_episodes_total": len(detector.completed_episodes),
        "beacon_encounters_total": int(uninformed_counts.sum()),
        "beacon_distinct_recipients": int(np.sum(uninformed_counts > 0)),
        "encounter_L1": float(conc["L1"]),
        "encounter_L2": float(conc["L2"]),
        "encounter_mean_c": float(conc["mean_multiplicity"]),
        "encounter_max_c": int(conc["max_multiplicity"]),
        "uninformed_confident_fraction": float(nav_score["uninformed_confident_fraction"]),
        "uninformed_arrival_fraction": float(nav_score["uninformed_arrival_fraction"]),
        "all_arrival_fraction": float(nav_score["all_arrival_fraction"]),
        "mean_nav_error_m": float(nav_score["mean_nav_error_m"]),
        "median_nav_error_m": float(nav_score["median_nav_error_m"]),
        "mean_arrival_time_s": float(valid_arr_t.mean()) if valid_arr_t.size else float("nan"),
        "mean_travel_info_m": float(travel_info_m.mean()),
        "mean_travel_nav_m": float(travel_nav_m.mean()),
        "barrier_correction_mean": float(barrier_correction_sum / total_steps),
        "barrier_active_fraction": float(barrier_active_steps / total_steps),
        "per_robot_c_json": json.dumps(per_robot_c),
        "per_robot_arrived_json": json.dumps(per_robot_arrived),
    }
    return summary, event_dicts


def main() -> None:
    parser = argparse.ArgumentParser(description="Run official Robotarium 360-trial factorial simulation")
    parser.add_argument("--config", type=Path, default=Path(__file__).parent / "configs" / "protocol_robotarium.json")
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).parent / "simulator_runs")
    parser.add_argument("--reps", type=int, default=None, help="Override repetition count (default 30 -> 360 trials)")
    parser.add_argument("--workers", type=int, default=10)
    args = parser.parse_args()

    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    fact = cfg["factorial_design"]
    reps = int(args.reps) if args.reps is not None else int(fact["repetitions"])
    args.output_dir.mkdir(parents=True, exist_ok=True)

    jobs: list[dict[str, Any]] = []
    seed_base = int(cfg["seed"])
    idx = 0
    for mech in fact["response_mechanisms"]:
        for org in fact["encounter_organizations"]:
            for rate_label in fact["encounter_rates"].keys():
                for rep in range(reps):
                    jobs.append({
                        "organization": org,
                        "mechanism": mech,
                        "rate_label": rate_label,
                        "rep_idx": rep,
                        "seed": seed_base + 20_000 + idx,
                        "cfg": cfg,
                        "record_events": (rep == 0),
                    })
                    idx += 1

    print(f"Launching {len(jobs)} official Robotarium simulator trials across {args.workers} workers...")
    rows: list[dict[str, Any]] = []
    sample_events: list[EventRecord] = []

    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(run_single_robotarium_trial, job) for job in jobs]
        done = 0
        for fut in as_completed(futs):
            summary, ev_dicts = fut.result()
            rows.append(summary)
            for d in ev_dicts:
                sample_events.append(EventRecord.from_dict(d))
            done += 1
            if done % 60 == 0 or done == len(jobs):
                print(f"  Completed {done}/{len(jobs)} official Robotarium trials")

    rows.sort(key=lambda x: (x["mechanism"], x["organization"], x["rate_label"], x["rep_idx"]))
    out_csv = args.output_dir / "robotarium_factorial_trials.csv"
    with out_csv.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)

    save_event_stream(sample_events, args.output_dir / "sample_events.jsonl")
    print(f"Saved {len(rows)} trials -> {out_csv} and {len(sample_events)} sample events")


if __name__ == "__main__":
    main()
