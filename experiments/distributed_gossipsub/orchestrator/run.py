"""Staged runner for unmodified go-libp2p GossipSub v1.1 (F0 -> F1 calibration -> freeze -> F1/F2/F3 holdouts)."""
from __future__ import annotations

import argparse
import csv
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any


def run_go_trial(
    bin_path: Path,
    *,
    stage: str,
    n_nodes: int,
    n_pub: int,
    d_mesh: int,
    schedule: str,
    val_cap: int,
    cfg: dict[str, Any],
    seed: int,
    phases_json: Path | None = None,
    events_out: Path | None = None,
    include_calib_delays: bool = False,
) -> dict[str, Any]:
    wan = cfg["wan_architecture"]
    cmd = [
        str(bin_path),
        "-stage", stage,
        "-nodes", str(n_nodes),
        "-publishers", str(n_pub),
        "-dmesh", str(d_mesh),
        "-schedule", schedule,
        "-valcap", str(val_cap),
        "-valwin-ms", str(cfg["validator_window_ms"]),
        "-period-ms", str(cfg["publisher_period_ms"]),
        "-wan-delay-ms", str(wan["inter_site_delay_ms"]),
        "-wan-jitter-ms", str(wan["inter_site_jitter_ms"]),
        "-deadline-ms", str(wan["deadline_ms"]),
        "-payload-bytes", str(cfg["payload_bytes"]),
        "-warmup-sec", str(cfg["warmup_seconds"]),
        "-duration-sec", str(cfg["measurement_seconds"]),
        "-drain-sec", str(cfg["drain_seconds"]),
        "-seed", str(seed),
    ]
    if phases_json is not None and schedule == "curvature_guided":
        cmd += ["-phases-json", str(phases_json)]
    if events_out is not None:
        cmd += ["-events-out", str(events_out)]
    if include_calib_delays:
        cmd += ["-include-calib-delays"]

    res = subprocess.run(cmd, capture_output=True, text=True, check=True)
    return json.loads(res.stdout)


def run_batch(jobs: list[dict[str, Any]], bin_path: Path, cfg: dict[str, Any], workers: int) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {
            ex.submit(run_go_trial, bin_path, cfg=cfg, **job): job
            for job in jobs
        }
        done = 0
        for fut in as_completed(futs):
            row = fut.result()
            results.append(row)
            done += 1
            if done % 15 == 0 or done == len(jobs):
                print(f"    completed {done}/{len(jobs)} go-libp2p trials", flush=True)
    results.sort(key=lambda r: (r["stage"], r["n_nodes"], r["val_cap"], r["schedule"], r["seed"]))
    return results


def main() -> None:
    parser = argparse.ArgumentParser(description="Execute staged go-libp2p GossipSub WAN benchmark")
    parser.add_argument("--config", type=Path, default=Path(__file__).parent.parent / "configs" / "protocol_fabric.json")
    parser.add_argument("--results-dir", type=Path, default=Path(__file__).parent.parent / "results")
    parser.add_argument("--workers", type=int, default=4, help="Concurrent go-libp2p processes (keep modest for accurate timers)")
    args = parser.parse_args()

    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    peer_dir = Path(__file__).parent.parent / "peer"
    bin_path = peer_dir / "gossipsub_peer"
    if not bin_path.exists():
        subprocess.run(["go", "build", "-o", str(bin_path), "."], cwd=str(peer_dir), check=True)

    args.results_dir.mkdir(parents=True, exist_ok=True)
    seed_base = int(cfg["seed"])

    # --- Stage F0: 16 peers uncapped validation ---
    f0 = cfg["stages"]["F0_validation"]
    print("[Stage F0] 16-peer WAN deployment & telemetry validation...")
    f0_jobs = [
        {
            "stage": "F0",
            "n_nodes": f0["peers"],
            "n_pub": f0["n_publishers"],
            "d_mesh": f0["mesh_degree"],
            "schedule": "regular",
            "val_cap": 0,
            "seed": seed_base + rep,
        }
        for rep in range(f0["reps"])
    ]
    f0_res = run_batch(f0_jobs, bin_path, cfg, workers=min(args.workers, 3))
    (args.results_dir / "stage_F0_validation.json").write_text(json.dumps(f0_res, indent=2) + "\n", encoding="utf-8")

    # --- Stage F1 Calibration (32 peers, K in {0, 2, 8}, baseline 4 schedules, 3 reps) ---
    f1 = cfg["stages"]["F1_calibration_and_sweep"]
    print("[Stage F1-Calib] 32-peer calibration runs (K in {0, 2, 8}, 4 baseline schedules)...")
    calib_jobs = []
    idx = 0
    for cap in f1["calibration_capacities"]:
        for sched in ("bursty", "regular", "synchronized", "staggered"):
            for rep in range(3):
                calib_jobs.append({
                    "stage": "F1_calib",
                    "n_nodes": f1["peers"],
                    "n_pub": f1["n_publishers"],
                    "d_mesh": f1["mesh_degree"],
                    "schedule": sched,
                    "val_cap": cap,
                    "seed": seed_base + 1000 + idx,
                    "include_calib_delays": (cap == 0),
                })
                idx += 1
    calib_res = run_batch(calib_jobs, bin_path, cfg, workers=args.workers)
    (args.results_dir / "calibration_runs_F1.json").write_text(json.dumps(calib_res, indent=2) + "\n", encoding="utf-8")

    # --- Freeze curvature-guided phase vector phi* & out-of-sample predictions BEFORE held-out runs ---
    print("[Freeze] Optimizing curvature-guided phases phi* and locking out-of-sample predictions (SHA-256)...")
    subprocess.run(
        [sys.executable, "-m", "experiments.distributed_gossipsub.predict", "--config", str(args.config), "--results-dir", str(args.results_dir)],
        check=True,
    )
    phases_json = args.results_dir / "curvature_guided_phases.json"

    # --- Held-out Confirmation Runs: F1 (32p all K & all 5 schedules), F2 (64p), F3 (128p) ---
    holdout_jobs = []
    h_idx = 0

    # F1 held-out (fresh seeds, all 5 capacities, all 5 schedules including curvature_guided)
    for cap in f1["all_capacities"]:
        for sched in f1["schedules"]:
            for rep in range(f1["reps"]):
                ev_out = (args.results_dir / f"sample_events_F1_{sched}.jsonl") if (cap == 2 and rep == 0) else None
                holdout_jobs.append({
                    "stage": "F1_holdout",
                    "n_nodes": f1["peers"],
                    "n_pub": f1["n_publishers"],
                    "d_mesh": f1["mesh_degree"],
                    "schedule": sched,
                    "val_cap": cap,
                    "seed": seed_base + 10_000 + h_idx,
                    "phases_json": phases_json,
                    "events_out": ev_out,
                })
                h_idx += 1

    # F2 scale transfer (64 peers, unseen network size)
    f2 = cfg["stages"]["F2_scale_transfer"]
    for cap in f2["capacities"]:
        for sched in f2["schedules"]:
            for rep in range(f2["reps"]):
                holdout_jobs.append({
                    "stage": "F2_64p",
                    "n_nodes": f2["peers"],
                    "n_pub": f2["n_publishers"],
                    "d_mesh": f2["mesh_degree"],
                    "schedule": sched,
                    "val_cap": cap,
                    "seed": seed_base + 20_000 + h_idx,
                    "phases_json": phases_json,
                })
                h_idx += 1

    # F3 large held-out (128 peers, unseen mesh degree D=6)
    f3 = cfg["stages"]["F3_large_holdout"]
    for cap in f3["capacities"]:
        for sched in f3["schedules"]:
            for rep in range(f3["reps"]):
                holdout_jobs.append({
                    "stage": "F3_128p",
                    "n_nodes": f3["peers"],
                    "n_pub": f3["n_publishers"],
                    "d_mesh": f3["mesh_degree"],
                    "schedule": sched,
                    "val_cap": cap,
                    "seed": seed_base + 30_000 + h_idx,
                    "phases_json": phases_json,
                })
                h_idx += 1

    print(f"[Held-Out Stages F1/F2/F3] Running {len(holdout_jobs)} unmodified go-libp2p GossipSub v1.1 trials...")
    # Run 32p at workers=args.workers, and >=64p at <=2 concurrent processes to prevent host CPU contention
    small_jobs = [j for j in holdout_jobs if j["n_nodes"] <= 32]
    large_jobs = [j for j in holdout_jobs if j["n_nodes"] > 32]
    res_small = run_batch(small_jobs, bin_path, cfg, workers=args.workers)
    print(f"[Stages F2/F3 >=64-peer] Running {len(large_jobs)} 64/128-peer WAN trials (workers=2)...")
    res_large = run_batch(large_jobs, bin_path, cfg, workers=min(args.workers, 2))
    all_holdout = res_small + res_large

    # Save full JSON and flat CSV
    (args.results_dir / "holdout_runs_all.json").write_text(json.dumps(all_holdout, indent=2) + "\n", encoding="utf-8")
    csv_cols = [
        "execution_mode", "stage", "n_nodes", "n_publishers", "d_mesh", "schedule",
        "val_cap", "val_window_ms", "period_ms", "inter_site_delay_ms", "deadline_ms",
        "seed", "published_msgs", "offered_validations", "accepted_validations",
        "rejected_validations", "unique_deliveries", "observed_admit_rate", "reject_rate",
        "clipping_theory_admit_1_minus_Lrecv", "clipping_abs_err", "total_delivery_success",
        "frac_reached_deadline", "mean_reach_per_msg", "median_latency_ms", "p95_latency_ms",
        "useful_deliveries_per_kb", "per_publisher_iet_cv",
    ]
    out_csv = args.results_dir / "gossipsub_holdout_trials.csv"
    with out_csv.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=csv_cols, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(all_holdout)

    print(f"Saved {len(all_holdout)} held-out GossipSub v1.1 runs -> {out_csv}")


if __name__ == "__main__":
    main()
