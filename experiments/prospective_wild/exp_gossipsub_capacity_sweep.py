#!/usr/bin/env python3
"""Experiment 3: Distributed GossipSub v1.1 Capacity Sweep, Phase Control & Network Emulation.

Upgrades the unmodified go-libp2p GossipSub v1.1 harness (cmd/capacity_bench) to run inside
isolated Linux network namespaces (`unshare -rn`) with optional kernel-level `tc netem`
latency and jitter across:
  - Network sizes N in {32, 64, 128}
  - Receiver validator capacities K in {1, 2, 4, 8, unlimited (0)} per 50 ms window
  - Five volume- and publisher-matched traffic schedules:
      * bursty       : rate-locked Weibull(kappa=0.45) bursts across 8 publishers
      * poisson      : independent Poisson per publisher (matched aggregate rate)
      * regular      : globally paced curvature-optimal schedule
      * synchronized : 8 strictly periodic publishers (CV=0) firing in phase
      * staggered    : 8 strictly periodic publishers (CV=0) with staggered phases
        (synchronized vs staggered have IDENTICAL per-publisher clocks & volumes!)
  - Localhost namespace suite + `tc netem` delayed/jittered suite (15 ms +/- 5 ms, D in {4, 6})

Strictly separates:
  - Stage A: exact verification of hard-window admission rate against 1 - L_recv(K)
  - Stage B: genuinely independent frozen prediction on UNSEEN capacities (K in {1, 4, inf}),
             UNSEEN network sizes (N in {64, 128}), and UNSEEN delayed/jittered networks,
             benchmarked against engineering baselines (rate-only, Poisson/queueing tail,
             and per-publisher clock-CV predictors) across all 5 downstream outcomes.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import subprocess
import sys
import time as pytime
from pathlib import Path

import numpy as np
import pandas as pd
from scipy import stats

from temporal_curvature.paths import get_paths


def compile_binary(repo_root: Path) -> Path:
    go_dir = repo_root / "experiments" / "prospective_wild" / "libp2p_gossipsub"
    out_dir = repo_root / "output"
    out_dir.mkdir(parents=True, exist_ok=True)
    bin_path = out_dir / "capacity_bench_bin"
    subprocess.run(
        ["go", "build", "-o", str(bin_path), "./cmd/capacity_bench"],
        cwd=str(go_dir),
        check=True,
    )
    return bin_path


def poisson_rank_tail(k: int, lam: float) -> float:
    """Exact rank-tail L_Poi(K; lam) = E[(Poi(lam) - K)_+] / lam for queueing/Poisson baseline."""
    if k <= 0 or lam <= 0.0:
        return 0.0
    # Compute exact tail up to c_max = max(k + 50, int(lam + 12*sqrt(lam) + 30))
    c_max = max(k + 50, int(lam + 12.0 * math.sqrt(max(lam, 1.0)) + 30))
    pmf = math.exp(-lam)
    exc = 0.0
    for c in range(1, c_max + 1):
        pmf *= lam / c
        if c > k:
            exc += (c - k) * pmf
    return exc / lam


def rate_only_reject(k: int, lam: float) -> float:
    """Deterministic fluid rate-only baseline: max(0, 1 - K / lam)."""
    if k <= 0 or lam <= 0.0:
        return 0.0
    return max(0.0, 1.0 - float(k) / lam)


def run_one_job(job: dict) -> dict:
    bin_path = job["bin_path"]
    sum_path = Path(job["sum_path"])
    delay_ms = job["delay_ms"]
    jitter_ms = job["jitter_ms"]
    warmup_ms = (3000 if delay_ms > 0 else 2400) if job["n_nodes"] >= 128 else (1800 if job["n_nodes"] >= 64 else 1400)
    drain_ms = 700 if delay_ms > 0 else 350

    args_str = (
        f"{bin_path} "
        f"-n={job['n_nodes']} "
        f"-n-pub={job['n_pub']} "
        f"-d-mesh={job['d_mesh']} "
        f"-schedule={job['schedule']} "
        f"-val-cap={job['val_cap']} "
        f"-val-win-ms={job['val_win_ms']} "
        f"-mean-ms={job['mean_ms']} "
        f"-kappa={job['kappa']} "
        f"-payload-bytes={job['payload_bytes']} "
        f"-deadline-ms={job['deadline_ms']} "
        f"-duration={job['duration_sec']} "
        f"-warmup-ms={warmup_ms} "
        f"-drain-ms={drain_ms} "
        f"-seed={job['seed']} "
        f"-out-summary={sum_path}"
    )

    if delay_ms > 0:
        net_setup = (
            f"ip link set lo up && "
            f"tc qdisc add dev lo root netem delay {delay_ms}ms {jitter_ms}ms distribution normal && "
        )
    else:
        net_setup = "ip link set lo up && "

    cmd = ["unshare", "-rn", "bash", "-c", net_setup + args_str]
    subprocess.run(cmd, capture_output=True, text=True, check=True)
    data = json.loads(sum_path.read_text())
    sum_path.unlink(missing_ok=True)

    # Flatten L_pub / L_recv spectra for K in {1, 2, 4, 8} and add baseline predictions
    k = int(job["val_cap"])
    lam_nom = float(job["val_win_ms"]) / float(job["mean_ms"])  # nominal 2.0 msgs / 50 ms window
    l_pub = data.pop("L_pub_1_to_16")
    l_recv = data.pop("L_recv_1_to_16")
    data["suite"] = job["suite"]
    data["rep"] = job["rep"]
    data["netem_delay_ms"] = delay_ms
    data["netem_jitter_ms"] = jitter_ms
    data["L_pub_at_K"] = 0.0 if k == 0 else float(l_pub[k - 1])
    data["L_recv_at_K"] = 0.0 if k == 0 else float(l_recv[k - 1])
    for kk in (1, 2, 4, 8):
        data[f"L_pub_K{kk}"] = float(l_pub[kk - 1])
        data[f"L_recv_K{kk}"] = float(l_recv[kk - 1])
    data["baseline_rate_only_rej"] = rate_only_reject(k, lam_nom)
    data["baseline_poisson_queue_rej"] = poisson_rank_tail(k, lam_nom)
    return data


def eval_pred_metrics(y_true: np.ndarray, y_pred: np.ndarray) -> dict[str, float]:
    mask = np.isfinite(y_true) & np.isfinite(y_pred)
    yt, yp = y_true[mask], y_pred[mask]
    n = len(yt)
    if n < 3:
        return {"n": n, "pearson_r": np.nan, "spearman_rho": np.nan, "mae": np.nan, "rmse": np.nan, "cal_slope": np.nan, "cal_intercept": np.nan}
    r = float(stats.pearsonr(yt, yp)[0]) if np.std(yt) > 1e-12 and np.std(yp) > 1e-12 else np.nan
    rho = float(stats.spearmanr(yt, yp)[0]) if np.std(yt) > 1e-12 and np.std(yp) > 1e-12 else np.nan
    mae = float(np.mean(np.abs(yt - yp)))
    rmse = float(np.sqrt(np.mean((yt - yp) ** 2)))
    if np.std(yp) > 1e-12:
        sl, ic = np.polyfit(yp, yt, 1)
    else:
        sl, ic = np.nan, float(np.mean(yt))
    return {
        "n": int(n),
        "pearson_r": r,
        "spearman_rho": rho,
        "mae": mae,
        "rmse": rmse,
        "cal_slope": float(sl),
        "cal_intercept": float(ic),
    }


def pairwise_sign_accuracy(df_cond: pd.DataFrame, target_col: str, pred_col: str, higher_is_better: bool = False) -> tuple[float, int]:
    """Fraction of matched-(suite, n_nodes, d_mesh, val_cap) schedule pairs whose intervention direction matches."""
    hits = 0
    total = 0
    for _, grp in df_cond.groupby(["suite", "n_nodes", "d_mesh", "val_cap"]):
        rows = grp.reset_index(drop=True)
        for i in range(len(rows)):
            for j in range(i + 1, len(rows)):
                dt = float(rows.loc[i, target_col] - rows.loc[j, target_col])
                dp = float(rows.loc[i, pred_col] - rows.loc[j, pred_col])
                if abs(dt) < 0.015:
                    continue
                if higher_is_better:
                    # predictor is rejection-risk L_pub -> lower L_pub predicts higher target
                    ok = (dt > 0 and dp < 0) or (dt < 0 and dp > 0)
                else:
                    ok = (dt > 0 and dp > 0) or (dt < 0 and dp < 0)
                if abs(dp) < 1e-6:
                    # Tie in predictor counts as 0.5 (random guess, e.g. rate-only baseline!)
                    hits += 0.5
                elif ok:
                    hits += 1.0
                total += 1
    return (hits / total if total > 0 else np.nan), total


def run_stage_b_analysis(df: pd.DataFrame) -> tuple[pd.DataFrame, pd.DataFrame]:
    """Fit frozen predictive models ONLY on calibration runs (localhost, n=32, K in {2, 8}),
    then evaluate zero-shot on unseen K, unseen N, and unseen netem delayed networks!
    """
    # Condition-level means (each condition = mean of independent runs)
    cond = (
        df.groupby(["suite", "n_nodes", "d_mesh", "netem_delay_ms", "schedule", "val_cap"], as_index=False)
        .agg(
            n_runs=("rep", "count"),
            published_msgs=("published_msgs", "mean"),
            offered_validations=("offered_validations", "mean"),
            observed_admit_rate=("observed_admit_rate", "mean"),
            stage_a_theory_admit=("stage_a_theory_admit_from_L_recv", "mean"),
            stage_a_max_err=("stage_a_admit_abs_err", "max"),
            reject_rate=("reject_rate", "mean"),
            reject_rate_sd=("reject_rate", "std"),
            L_pub_at_K=("L_pub_at_K", "mean"),
            L_recv_at_K=("L_recv_at_K", "mean"),
            baseline_rate_only_rej=("baseline_rate_only_rej", "mean"),
            baseline_poisson_queue_rej=("baseline_poisson_queue_rej", "mean"),
            per_publisher_iet_cv=("per_publisher_iet_cv", "mean"),
            total_delivery_success=("total_delivery_success", "mean"),
            total_delivery_success_sd=("total_delivery_success", "std"),
            frac_reached_deadline=("frac_reached_deadline", "mean"),
            frac_reached_deadline_sd=("frac_reached_deadline", "std"),
            median_latency_ms=("median_latency_ms", "mean"),
            p95_latency_ms=("p95_latency_ms", "mean"),
            useful_deliveries_per_kb=("useful_deliveries_per_kb", "mean"),
            dup_overhead_ratio=("dup_overhead_ratio", "mean"),
        )
    )

    # Calibration set: STRICTLY localhost, n=32, D=4, K in {2, 8}
    cal = cond[
        (cond["suite"] == "localhost_primary")
        & (cond["n_nodes"] == 32)
        & (cond["d_mesh"] == 4)
        & (cond["val_cap"].isin([2, 8]))
    ].copy()

    # Evaluation cohorts (strictly held-out!)
    cohorts = {
        "unseen_capacities_n32": cond[
            (cond["suite"] == "localhost_primary")
            & (cond["n_nodes"] == 32)
            & (cond["d_mesh"] == 4)
            & (cond["val_cap"].isin([1, 4, 0]))
        ],
        "unseen_scale_n64_n128": cond[
            (cond["suite"].isin(["localhost_primary", "localhost_bridge_n64"]))
            & (cond["n_nodes"].isin([64, 128]))
        ],
        "unseen_netem_delayed": cond[cond["suite"] == "netem_delayed"],
        "all_heldout_combined": cond[
            ~(
                (cond["suite"] == "localhost_primary")
                & (cond["n_nodes"] == 32)
                & (cond["d_mesh"] == 4)
                & (cond["val_cap"].isin([2, 8]))
            )
        ],
    }

    # Fit frozen calibration linear maps y ~ a + b * feature on calibration set ONLY
    outcomes = [
        ("reject_rate", False),
        ("total_delivery_success", True),
        ("frac_reached_deadline", True),
        ("median_latency_ms", False),
        ("p95_latency_ms", False),
        ("useful_deliveries_per_kb", True),
    ]
    predictors = [
        ("curvature_L_pub_zero_param", "L_pub_at_K", True),
        ("curvature_L_pub_frozen_cal", "L_pub_at_K", False),
        ("baseline_rate_only", "baseline_rate_only_rej", False),
        ("baseline_poisson_queue", "baseline_poisson_queue_rej", False),
        ("baseline_per_pub_clock_cv", "per_publisher_iet_cv", False),
    ]

    bench_rows = []
    for out_col, higher_better in outcomes:
        for pred_name, feat_col, is_zero_param in predictors:
            if is_zero_param and out_col not in ("reject_rate", "total_delivery_success", "frac_reached_deadline"):
                continue
            # Fit on calibration set
            if is_zero_param:
                if out_col == "reject_rate":
                    fn = lambda x: x
                else:
                    fn = lambda x: 1.0 - x
            else:
                x_cal = cal[feat_col].to_numpy(dtype=np.float64)
                y_cal = cal[out_col].to_numpy(dtype=np.float64)
                if pred_name == "baseline_per_pub_clock_cv":
                    # Include capacity K as second feature so clock-CV baseline can respond to K
                    inv_k_cal = np.where(cal["val_cap"].to_numpy() > 0, 1.0 / np.maximum(cal["val_cap"].to_numpy(), 1), 0.0)
                    X_c = np.column_stack([np.ones(len(x_cal)), x_cal, inv_k_cal])
                    beta_c = np.linalg.lstsq(X_c, y_cal, rcond=None)[0]
                    fn = None
                else:
                    if np.std(x_cal) > 1e-12:
                        b_sl, a_ic = np.polyfit(x_cal, y_cal, 1)
                    else:
                        b_sl, a_ic = 0.0, float(np.mean(y_cal))
                    fn = lambda x, a=a_ic, b=b_sl: a + b * x

            for coh_name, coh_df in cohorts.items():
                if len(coh_df) < 3:
                    continue
                yt = coh_df[out_col].to_numpy(dtype=np.float64)
                if pred_name == "baseline_per_pub_clock_cv":
                    inv_k_te = np.where(coh_df["val_cap"].to_numpy() > 0, 1.0 / np.maximum(coh_df["val_cap"].to_numpy(), 1), 0.0)
                    X_te = np.column_stack([np.ones(len(coh_df)), coh_df[feat_col].to_numpy(dtype=np.float64), inv_k_te])
                    yp = X_te @ beta_c
                else:
                    yp = fn(coh_df[feat_col].to_numpy(dtype=np.float64))

                if out_col in ("reject_rate", "total_delivery_success", "frac_reached_deadline"):
                    yp = np.clip(yp, 0.0, 1.0)
                m = eval_pred_metrics(yt, yp)
                # Pairwise intervention sign accuracy across matched schedules at fixed (suite, N, D, K)
                tmp = coh_df.copy()
                tmp["_pred_raw"] = yp
                # Since yp is already mapped to the scale/sign of out_col, higher_is_better=False compares sign(dt) == sign(dp)
                s_acc, n_pairs = pairwise_sign_accuracy(tmp, out_col, "_pred_raw", higher_is_better=False)
                bench_rows.append(
                    {
                        "cohort": coh_name,
                        "outcome": out_col,
                        "predictor": pred_name,
                        **m,
                        "pairwise_sign_acc": s_acc,
                        "n_schedule_pairs": n_pairs,
                    }
                )

    return cond, pd.DataFrame(bench_rows)


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment 3: Distributed GossipSub v1.1 Capacity Sweep")
    parser.add_argument("--pilot", action="store_true", help="Run fast pilot across all regimes")
    parser.add_argument("--reps-primary", type=int, default=10, help="Independent reps for primary factorial")
    parser.add_argument("--reps-netem", type=int, default=5, help="Independent reps for tc netem delayed suite")
    parser.add_argument("--duration", type=float, default=6.0, help="Measurement duration per run (sec)")
    parser.add_argument("--workers-small", type=int, default=12, help="Concurrency for n=32/64 runs")
    parser.add_argument("--workers-large", type=int, default=6, help="Concurrency for n=128 runs")
    args = parser.parse_args()

    t0 = pytime.time()
    paths = get_paths()
    bin_path = compile_binary(paths.repo_root)
    scratch = paths.work_dir / "gossipsub_capacity_tmp"
    scratch.mkdir(parents=True, exist_ok=True)

    caps = [1, 2, 4, 8, 0]
    scheds_all = ["bursty", "poisson", "regular", "synchronized", "staggered"]
    scheds_4 = ["bursty", "regular", "synchronized", "staggered"]

    reps_prim = 2 if args.pilot else args.reps_primary
    reps_bridge = 2 if args.pilot else 5
    reps_netem = 2 if args.pilot else args.reps_netem
    dur = 4.0 if args.pilot else args.duration

    jobs_small = []
    jobs_large = []
    jid = 0

    def add_job(suite, n_nodes, d_mesh, schedule, val_cap, rep, delay_ms, jitter_ms, deadline_ms):
        nonlocal jid
        jid += 1
        # Topology & publish seed matched across schedules & capacities for each (suite, n_nodes, d_mesh, rep)!
        seed = 20261213 + 10000 * rep + 100 * n_nodes + 10 * d_mesh + (500 if delay_ms > 0 else 0)
        job = {
            "job_id": jid,
            "suite": suite,
            "bin_path": str(bin_path),
            "sum_path": str(scratch / f"run_{jid}.json"),
            "n_nodes": n_nodes,
            "n_pub": 8,
            "d_mesh": d_mesh,
            "schedule": schedule,
            "val_cap": val_cap,
            "val_win_ms": 50,
            "mean_ms": 25.0,
            "kappa": 0.45,
            "payload_bytes": 256,
            "deadline_ms": deadline_ms,
            "duration_sec": dur,
            "delay_ms": delay_ms,
            "jitter_ms": jitter_ms,
            "rep": rep,
            "seed": seed,
        }
        if n_nodes >= 64:
            jobs_large.append(job)
        else:
            jobs_small.append(job)

    # 1. Primary factorial: N in {32, 128} x K in {1, 2, 4, 8, 0} x {bursty, regular, synchronized, staggered} x 10 reps (400 runs)
    #    PLUS poisson at N=32 (50 runs) & N=64 scaling bridge (all 5 schedules x 5 capacities x 5 reps = 125 runs)
    for n_nodes in (32, 128):
        sc_list = scheds_all if n_nodes == 32 else scheds_4
        for sc in sc_list:
            for k in caps:
                for rep in range(reps_prim):
                    add_job("localhost_primary", n_nodes, 4, sc, k, rep, 0, 0, 20.0)

    for sc in scheds_all:
        for k in caps:
            for rep in range(reps_bridge):
                add_job("localhost_bridge_n64", 64, 4, sc, k, rep, 0, 0, 20.0)

    # 2. Network-emulated delayed/jittered suite (Linux netns + tc netem 15ms +/- 5ms, deadline=150ms)
    #    Covers N=32 (D=4 and D=6 mesh degrees), N=64 (D=4), and N=128 (D=4)
    for n_nodes, d_list in [(32, [4, 6]), (64, [4]), (128, [4])]:
        sc_list = scheds_all if n_nodes == 32 else ["bursty", "synchronized", "staggered", "regular"]
        for d_mesh in d_list:
            for sc in sc_list:
                for k in caps:
                    for rep in range(reps_netem):
                        add_job("netem_delayed", n_nodes, d_mesh, sc, k, rep, 15, 5, 150.0)

    total_jobs = len(jobs_small) + len(jobs_large)
    print(
        f"[Exp 3] Mode={'PILOT' if args.pilot else 'FULL'} | total_runs={total_jobs} "
        f"(small_n32_64={len(jobs_small)} @ {args.workers_small}w, large_n128={len(jobs_large)} @ {args.workers_large}w)",
        flush=True,
    )

    rows = []
    done = 0

    def _run_batch(batch, n_workers, label):
        nonlocal done
        with concurrent.futures.ThreadPoolExecutor(max_workers=n_workers) as ex:
            futs = [ex.submit(run_one_job, j) for j in batch]
            for fut in concurrent.futures.as_completed(futs):
                rows.append(fut.result())
                done += 1
                if done % 25 == 0 or done == total_jobs:
                    print(f"[Exp 3] [{label}] Completed {done}/{total_jobs} runs ({pytime.time() - t0:.1f}s)", flush=True)

    _run_batch(jobs_small, args.workers_small, "N=32/64")
    _run_batch(jobs_large, args.workers_large, "N=128")

    df = pd.DataFrame(rows).sort_values(["suite", "n_nodes", "d_mesh", "schedule", "val_cap", "rep"]).reset_index(drop=True)
    cond, bench = run_stage_b_analysis(df)

    suffix = "_pilot" if args.pilot else ""
    df.to_csv(paths.data_dir / f"exp3_gossipsub_capacity_runs{suffix}.csv", index=False)
    cond.to_csv(paths.data_dir / f"exp3_gossipsub_capacity_summary{suffix}.csv", index=False)
    bench.to_csv(paths.data_dir / f"exp3_gossipsub_stage_b_benchmarks{suffix}.csv", index=False)

    manifest = {
        "mode": "pilot" if args.pilot else "full",
        "elapsed_sec": round(pytime.time() - t0, 2),
        "total_runs": int(len(df)),
        "total_wire_rpcs": int(df["wire_rpc_events"].sum()),
        "total_offered_validations": int(df["offered_validations"].sum()),
        "stage_a_max_abs_err": float(df["stage_a_admit_abs_err"].max()),
        "stage_a_mean_abs_err": float(df["stage_a_admit_abs_err"].mean()),
        "sync_vs_staggered_pub_cv": {
            "synchronized_mean_cv": float(df[df["schedule"] == "synchronized"]["per_publisher_iet_cv"].mean()),
            "staggered_mean_cv": float(df[df["schedule"] == "staggered"]["per_publisher_iet_cv"].mean()),
        },
        "suites_counts": df.groupby(["suite", "n_nodes", "d_mesh"]).size().to_dict(),
    }
    # Convert tuple keys in suites_counts to strings for JSON
    manifest["suites_counts"] = {f"{k[0]}_n{k[1]}_D{k[2]}": int(v) for k, v in manifest["suites_counts"].items()}
    (paths.data_dir / f"exp3_gossipsub_manifest{suffix}.json").write_text(json.dumps(manifest, indent=2))

    print("\n================ EXP 3: STAGE A EXACT ADMISSION CHECK ================")
    print(f"Total runs: {len(df)} | Total offered validations: {df['offered_validations'].sum():,} | Max |admit - (1 - L_recv(K))| = {df['stage_a_admit_abs_err'].max():.2e}")
    print("\n================ EXP 3: SYNC vs STAGGERED (localhost, N=32 & N=128) ================")
    ss = cond[(cond["suite"] == "localhost_primary") & (cond["schedule"].isin(["synchronized", "staggered"]))]
    print(
        ss[
            [
                "n_nodes",
                "schedule",
                "val_cap",
                "per_publisher_iet_cv",
                "L_pub_at_K",
                "reject_rate",
                "total_delivery_success",
                "frac_reached_deadline",
                "median_latency_ms",
                "p95_latency_ms",
                "useful_deliveries_per_kb",
            ]
        ].to_string(index=False)
    )
    print("\n================ EXP 3: STAGE B HELD-OUT BENCHMARKS (reject_rate & delivery_success) ================")
    sub_b = bench[bench["outcome"].isin(["reject_rate", "total_delivery_success", "frac_reached_deadline"])]
    print(
        sub_b[
            ["cohort", "outcome", "predictor", "n", "pearson_r", "spearman_rho", "mae", "cal_slope", "pairwise_sign_acc"]
        ].to_string(index=False)
    )


if __name__ == "__main__":
    main()
