#!/usr/bin/env python3
"""Experiment 9 (Figure 5): Heterogeneous Receiver Capacities K_i & Adaptive Control on Unmodified go-libp2p GossipSub v1.1.

Compiles and runs real encrypted TCP+Noise+Yamux go-libp2p GossipSub v1.1 hosts inside
isolated Linux network namespaces (`unshare -rn`) with `tc netem` latency/jitter across:
  Part 9A — Heterogeneous Receiver Capacities G = sum_{i,w} min(c_{i,w}, K_i) & Unseen Latency Distributions:
    Evaluates homogeneous_K2, bimodal_K1_K4, and skewed_K1_K2_K8 receiver profiles under
    three kernel-enforced `tc netem` delay distributions (none, normal 12+/-4 ms, heavy-tailed
    pareto 18+/-8 ms), verifying exact admission identity Observed = 1 - sum (c_{i,w} - K_i)_+ / sum c_{i,w}
    to machine precision and comparing static uniform staggering vs. curvature-guided scheduling.
  Part 9B — Dynamic 3-Phase Regime Shifts & Adaptive Control Benchmark:
    Tests 4 controllers across live 3-phase regime shifts (Phase 1: nominal; Phase 2: receiver
    congestion K_i -> 1 + asymmetric publisher load/delay shift; Phase 3: inverted congestion
    and load shift):
      1. static_uniform_stagger
      2. static_latency_aware (optimal in Phase 1, becomes suboptimal after regime shifts!)
      3. adaptive_rate_control (AIMD rate throttling — cuts rejections by sacrificing throughput!)
      4. curvature_adaptive_phase (online curvature-guided phase re-optimization preserving FULL
         message volume, automatically detecting regime shifts and switching phases!)

Outputs
-------
  data/fig45_exp9_hetero_gossipsub.csv
  data/fig45_exp9_hetero_gossipsub.json
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import subprocess
import time as pytime
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd

from temporal_curvature.paths import get_paths

_P = get_paths()
DATA_DIR = _P.data_dir
REPO_ROOT = _P.repo_root


def compile_hetero_binary(work_dir: Path) -> Path:
    go_dir = REPO_ROOT / "experiments" / "prospective_wild" / "libp2p_gossipsub"
    work_dir.mkdir(parents=True, exist_ok=True)
    bin_path = work_dir / "hetero_adaptive_bench_bin"
    subprocess.run(
        ["go", "build", "-o", str(bin_path), "./cmd/hetero_adaptive_bench"],
        cwd=str(go_dir),
        check=True,
    )
    return bin_path


def run_one_job(job: dict[str, Any]) -> dict[str, Any]:
    bin_path = job["bin_path"]
    sum_path = Path(job["sum_path"])
    netem = job["netem"]

    args_str = (
        f"{bin_path} "
        f"-n={job['n_nodes']} "
        f"-n-pub={job['n_pub']} "
        f"-d-mesh={job['d_mesh']} "
        f"-controller={job['controller']} "
        f"-scenario={job['scenario']} "
        f"-cap-profile={job['cap_profile']} "
        f"-val-win-ms={job['val_win_ms']} "
        f"-period-ms={job['period_ms']} "
        f"-phase-dur-sec={job['phase_dur_sec']} "
        f"-deadline-ms={job['deadline_ms']} "
        f"-warmup-ms={job['warmup_ms']} "
        f"-seed={job['seed']} "
        f"-out-summary={sum_path}"
    )

    if netem == "none":
        net_setup = "ip link set lo up && "
    elif netem == "normal_12_4":
        net_setup = "ip link set lo up && tc qdisc add dev lo root netem delay 12ms 4ms distribution normal && "
    elif netem == "pareto_18_8":
        net_setup = "ip link set lo up && tc qdisc add dev lo root netem delay 18ms 8ms distribution pareto && "
    else:
        net_setup = "ip link set lo up && "

    cmd = ["unshare", "-rn", "bash", "-c", net_setup + args_str]
    subprocess.run(cmd, capture_output=True, text=True, check=True)
    data = json.loads(sum_path.read_text(encoding="utf-8"))
    sum_path.unlink(missing_ok=True)
    data["suite"] = job["suite"]
    data["netem"] = netem
    data["rep"] = job["rep"]
    return data


def main() -> None:
    parser = argparse.ArgumentParser(description="Exp 9: Heterogeneous receiver capacities & adaptive control on go-libp2p GossipSub v1.1.")
    parser.add_argument("--workers", type=int, default=6)
    parser.add_argument("--reps", type=int, default=3)
    args = parser.parse_args()

    t0 = pytime.perf_counter()
    work_dir = Path(os.environ.get("TNC_WORK_DIR", str(_P.work_dir))) / "exp9_gossipsub"
    bin_path = compile_hetero_binary(work_dir)
    print(f"[Exp9] Compiled unmodified go-libp2p hetero_adaptive_bench at {bin_path}", flush=True)

    jobs: list[dict[str, Any]] = []
    jid = 0

    # Part 9A: Heterogeneous capacities x unseen tc netem latency distributions
    for cap_prof in ["homogeneous_K2", "bimodal_K1_K4", "skewed_K1_K2_K8"]:
        for netem in ["none", "normal_12_4", "pareto_18_8"]:
            for ctrl in ["static_uniform_stagger", "curvature_adaptive_phase"]:
                for rep in range(max(2, args.reps - 1)):
                    jid += 1
                    jobs.append({
                        "suite": "part9a_hetero_latency",
                        "bin_path": str(bin_path),
                        "sum_path": str(work_dir / f"run_{jid:03d}.json"),
                        "n_nodes": 28,
                        "n_pub": 8,
                        "d_mesh": 4,
                        "controller": ctrl,
                        "scenario": "hetero_static",
                        "cap_profile": cap_prof,
                        "val_win_ms": 50,
                        "period_ms": 400.0,
                        "phase_dur_sec": 4.0,
                        "deadline_ms": 60.0 if netem == "none" else 140.0,
                        "warmup_ms": 1200 if netem == "none" else 1800,
                        "netem": netem,
                        "rep": rep,
                        "seed": 2026900 + jid,
                    })

    # Part 9B: Dynamic 3-phase regime shifts comparing ALL 4 controllers (both localhost & tc netem normal!)
    for netem in ["none", "normal_12_4"]:
        for ctrl in ["static_uniform_stagger", "static_latency_aware", "adaptive_rate_control", "curvature_adaptive_phase"]:
            for rep in range(args.reps):
                jid += 1
                jobs.append({
                    "suite": "part9b_regime_shift",
                    "bin_path": str(bin_path),
                    "sum_path": str(work_dir / f"run_{jid:03d}.json"),
                    "n_nodes": 28,
                    "n_pub": 8,
                    "d_mesh": 4,
                    "controller": ctrl,
                    "scenario": "regime_shift_3phase",
                    "cap_profile": "bimodal_K1_K4",
                    "val_win_ms": 50,
                    "period_ms": 400.0,
                    "phase_dur_sec": 4.0,
                    "deadline_ms": 60.0 if netem == "none" else 140.0,
                    "warmup_ms": 1200 if netem == "none" else 1800,
                    "netem": netem,
                    "rep": rep,
                    "seed": 2026950 + jid,
                })

    print(f"[Exp9] Executing {len(jobs)} live go-libp2p GossipSub v1.1 runs in isolated Linux network namespaces...", flush=True)
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        for res in ex.map(run_one_job, jobs):
            results.append(res)

    # Flatten per-phase records to CSV
    flat_rows = []
    for r in results:
        for pm in r["phases"]:
            flat_rows.append({
                "suite": r["suite"],
                "netem": r["netem"],
                "cap_profile": r["cap_profile"],
                "controller": r["controller"],
                "rep": r["rep"],
                "phase_idx": pm["phase_idx"],
                "phase_name": pm["phase_name"],
                "published_msgs": pm["published_msgs"],
                "offered_val": pm["offered_validations"],
                "accepted_val": pm["accepted_validations"],
                "rejected_val": pm["rejected_validations"],
                "observed_admit": pm["observed_admit_rate"],
                "reject_rate": pm["reject_rate"],
                "hetero_theory_admit": pm["hetero_theory_admit"],
                "hetero_abs_err": pm["hetero_admit_abs_err"],
                "throughput_deliv_per_s": pm["accepted_deliveries_per_sec"],
                "median_latency_ms": pm["median_latency_ms"],
                "p95_latency_ms": pm["p95_latency_ms"],
                "frac_reached_deadline": pm["frac_reached_deadline"],
                "effective_rate_mult": pm["effective_rate_multiplier"],
                "adaptive_switches": pm["adaptive_phase_switches"],
            })
    df = pd.DataFrame(flat_rows)
    df.to_csv(DATA_DIR / "fig45_exp9_hetero_gossipsub.csv", index=False)

    # Aggregate summaries
    p9a = df[df["suite"] == "part9a_hetero_latency"]
    p9a_sum = {}
    for (cp, ne, ctrl), g in p9a.groupby(["cap_profile", "netem", "controller"]):
        p9a_sum.setdefault(f"{cp}__{ne}", {})[str(ctrl)] = {
            "n_runs": int(len(g)),
            "mean_reject_rate": float(g["reject_rate"].mean()),
            "mean_admit_rate": float(g["observed_admit"].mean()),
            "mean_theory_admit": float(g["hetero_theory_admit"].mean()),
            "max_hetero_identity_err": float(g["hetero_abs_err"].max()),
            "mean_throughput": float(g["throughput_deliv_per_s"].mean()),
            "mean_p95_latency_ms": float(g["p95_latency_ms"].mean()),
        }

    p9b = df[df["suite"] == "part9b_regime_shift"]
    p9b_sum = {}
    for (ne, ctrl), g in p9b.groupby(["netem", "controller"]):
        by_ph = {}
        for ph_idx, gp in g.groupby("phase_idx"):
            by_ph[f"phase{int(ph_idx)}"] = {
                "reject_rate": float(gp["reject_rate"].mean()),
                "admit_rate": float(gp["observed_admit"].mean()),
                "throughput_deliv_per_s": float(gp["throughput_deliv_per_s"].mean()),
                "published_msgs": float(gp["published_msgs"].mean()),
                "effective_rate_mult": float(gp["effective_rate_mult"].mean()),
                "median_latency_ms": float(gp["median_latency_ms"].mean()),
                "p95_latency_ms": float(gp["p95_latency_ms"].mean()),
                "frac_reached_deadline": float(gp["frac_reached_deadline"].mean()),
                "switches": float(gp["adaptive_switches"].mean()),
            }
        p9b_sum.setdefault(str(ne), {})[str(ctrl)] = {
            "overall_reject_rate": float(g["reject_rate"].mean()),
            "overall_throughput": float(g["throughput_deliv_per_s"].mean()),
            "overall_published_per_phase": float(g["published_msgs"].mean()),
            "overall_p95_latency_ms": float(g["p95_latency_ms"].mean()),
            "overall_deadline_hit": float(g["frac_reached_deadline"].mean()),
            "max_hetero_identity_err": float(g["hetero_abs_err"].max()),
            "by_phase": by_ph,
        }

    summary = {
        "n_live_gossipsub_runs": int(len(results)),
        "elapsed_s": float(pytime.perf_counter() - t0),
        "max_hetero_capacity_identity_abs_err": float(df["hetero_abs_err"].max()),
        "part9a_heterogeneous_capacities_and_unseen_latencies": p9a_sum,
        "part9b_dynamic_3phase_regime_shifts": p9b_sum,
    }
    with open(DATA_DIR / "fig45_exp9_hetero_gossipsub.json", "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    print(f"\n=== EXP 9: HETEROGENEOUS CAPACITIES & ADAPTIVE GOSSIPSUB ({len(results)} live runs, {summary['elapsed_s']:.1f}s) ===")
    print(f"Exact heterogeneous capacity identity max |obs - G_theory|: {summary['max_hetero_capacity_identity_abs_err']:.2e}")
    print("\n--- Part 9B: Dynamic 3-Phase Regime Shifts (Bimodal K_i in {1, 4} + Load/Congestion Shifts) ---")
    for ne, ctrls in p9b_sum.items():
        print(f"  [netem={ne}]")
        for ctrl in ["static_uniform_stagger", "static_latency_aware", "adaptive_rate_control", "curvature_adaptive_phase"]:
            c = ctrls[ctrl]
            p1, p2, p3 = c["by_phase"]["phase1"], c["by_phase"]["phase2"], c["by_phase"]["phase3"]
            print(f"    {ctrl:25s}: Rej P1={100*p1['reject_rate']:.1f}% P2={100*p2['reject_rate']:.1f}% P3={100*p3['reject_rate']:.1f}% (All={100*c['overall_reject_rate']:.1f}%) | "
                  f"Thru={c['overall_throughput']:.0f} del/s | Pub={c['overall_published_per_phase']:.0f}/ph | P95={c['overall_p95_latency_ms']:.1f}ms | sw={p2['switches']+p3['switches']:.1f}")


if __name__ == "__main__":
    main()
