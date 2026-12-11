"""Analyze distributed go-libp2p GossipSub v1.1 staged calibration->holdout results."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd

from experiments.common.event_schema import EventStream, load_event_stream
from experiments.common.prediction_lock import verify_prediction_artifact
from experiments.common.statistics import calibration_diagnostics, paired_wilcoxon_summary


def mean_ci(vals: np.ndarray) -> tuple[float, float]:
    a = np.asarray(vals, dtype=np.float64)
    a = a[~np.isnan(a)]
    if a.size == 0:
        return 0.0, 0.0
    m = float(a.mean())
    se = float(a.std(ddof=1) / np.sqrt(a.size)) if a.size > 1 else 0.0
    return m, 1.96 * se


def main() -> None:
    parser = argparse.ArgumentParser(description="Analyze distributed go-libp2p GossipSub WAN benchmark")
    parser.add_argument("--results-dir", type=Path, default=Path(__file__).parent / "results")
    args = parser.parse_args()

    ok_lock, frozen_env = verify_prediction_artifact(args.results_dir / "frozen_predictions_fabric.json")
    if not ok_lock:
        raise RuntimeError("Frozen prediction SHA-256 verification failed!")
    frozen = frozen_env["payload"]
    pred_table = frozen["frozen_admit_predictions_by_schedule_K"]
    poisson_table = frozen["poisson_rate_only_baseline_by_K"]

    df = pd.read_csv(args.results_dir / "gossipsub_holdout_trials.csv")

    # Audit unified EventRecord retention (accepted admissions + rejected validations)
    combined_stream = EventStream()
    for p in sorted(args.results_dir.glob("sample_events_F1_*.jsonl")):
        combined_stream.extend(load_event_stream(p).records)

    # 1. Out-of-sample cell-level calibration (frozen prediction from F1-calib -> held-out F1, F2 64p, F3 128p)
    cell_df = (
        df[df["val_cap"] > 0]
        .groupby(["stage", "n_nodes", "val_cap", "schedule"], as_index=False)
        .agg({
            "observed_admit_rate": "mean",
            "reject_rate": "mean",
            "clipping_theory_admit_1_minus_Lrecv": "mean",
            "clipping_abs_err": "mean",
            "frac_reached_deadline": "mean",
            "total_delivery_success": "mean",
            "median_latency_ms": "mean",
            "p95_latency_ms": "mean",
            "useful_deliveries_per_kb": "mean",
        })
    )

    holdout_points = []
    poisson_preds = []
    for _, row in cell_df.iterrows():
        s = str(row["schedule"])
        k = str(int(row["val_cap"]))
        pred_val = float(pred_table[s][k])
        holdout_points.append({
            "stage": str(row["stage"]),
            "n_nodes": int(row["n_nodes"]),
            "val_cap": int(row["val_cap"]),
            "schedule": s,
            "predicted_admit": pred_val,
            "observed_admit": float(row["observed_admit_rate"]),
            "clipping_exact": float(row["clipping_theory_admit_1_minus_Lrecv"]),
            "deadline_reach": float(row["frac_reached_deadline"]),
            "useful_per_kb": float(row["useful_deliveries_per_kb"]),
        })
        poisson_preds.append(float(poisson_table[k]))

    pred_arr = np.array([pt["predicted_admit"] for pt in holdout_points])
    obs_arr = np.array([pt["observed_admit"] for pt in holdout_points])
    cal_all = calibration_diagnostics(pred_arr, obs_arr)
    cal_poisson = calibration_diagnostics(np.array(poisson_preds), obs_arr)

    # Strictly unseen subset: unseen capacities (K=1, 4) OR unseen network sizes (64, 128)
    unseen_pts = [pt for pt in holdout_points if (pt["n_nodes"] > 32 or pt["val_cap"] in (1, 4))]
    cal_unseen = calibration_diagnostics(
        [pt["predicted_admit"] for pt in unseen_pts],
        [pt["observed_admit"] for pt in unseen_pts],
    )

    # 2. Fixed-budget control comparison at capacity-constrained regime K = 2 across all scales (32, 64, 128)
    df_k2 = df[df["val_cap"] == 2].copy()
    control_k2: dict[str, Any] = {}
    for sched, g in df_k2.groupby("schedule"):
        mr, cir = mean_ci(g["frac_reached_deadline"].to_numpy())
        ma, cia = mean_ci(g["observed_admit_rate"].to_numpy())
        ml, cil = mean_ci(g["p95_latency_ms"].to_numpy())
        mk, cik = mean_ci(g["useful_deliveries_per_kb"].to_numpy())
        control_k2[str(sched)] = {
            "n_runs": int(len(g)),
            "deadline_reach_mean": mr,
            "deadline_reach_ci_half": cir,
            "admit_rate_mean": ma,
            "admit_rate_ci_half": cia,
            "reject_rate_mean": float(g["reject_rate"].mean()),
            "p95_latency_ms_mean": ml,
            "p95_latency_ms_ci_half": cil,
            "useful_deliveries_per_kb_mean": mk,
            "useful_deliveries_per_kb_ci_half": cik,
            "total_delivery_success_mean": float(g["total_delivery_success"].mean()),
        }

    # Paired comparisons across (stage, val_cap in {1, 2, 4}, rep_idx) matching curvature_guided vs baselines
    df_cap = df[df["val_cap"].isin([1, 2, 4])].copy()
    df_cap["rep_rank"] = df_cap.groupby(["stage", "val_cap", "schedule"]).cumcount()
    piv_reach = df_cap.pivot_table(index=["stage", "val_cap", "rep_rank"], columns="schedule", values="frac_reached_deadline").dropna()
    piv_admit = df_cap.pivot_table(index=["stage", "val_cap", "rep_rank"], columns="schedule", values="observed_admit_rate").dropna()
    piv_kb = df_cap.pivot_table(index=["stage", "val_cap", "rep_rank"], columns="schedule", values="useful_deliveries_per_kb").dropna()

    contrasts = {}
    for base in ("bursty", "synchronized", "regular", "staggered"):
        if base in piv_reach.columns and "curvature_guided" in piv_reach.columns:
            contrasts[f"curvature_vs_{base}_reach"] = paired_wilcoxon_summary(
                piv_reach["curvature_guided"].to_numpy(), piv_reach[base].to_numpy()
            )
            contrasts[f"curvature_vs_{base}_admit"] = paired_wilcoxon_summary(
                piv_admit["curvature_guided"].to_numpy(), piv_admit[base].to_numpy()
            )
            contrasts[f"curvature_vs_{base}_useful_kb"] = paired_wilcoxon_summary(
                piv_kb["curvature_guided"].to_numpy(), piv_kb[base].to_numpy()
            )

    # Stage breakdown (32p vs 64p vs 128p at K=2)
    stage_k2: dict[str, Any] = {}
    for st, gs in df_k2.groupby("stage"):
        stage_k2[str(st)] = {}
        for sched, gsc in gs.groupby("schedule"):
            stage_k2[str(st)][str(sched)] = {
                "n_nodes": int(gsc["n_nodes"].iloc[0]),
                "d_mesh": int(gsc["d_mesh"].iloc[0]),
                "admit_rate_mean": float(gsc["observed_admit_rate"].mean()),
                "deadline_reach_mean": float(gsc["frac_reached_deadline"].mean()),
                "p95_latency_ms_mean": float(gsc["p95_latency_ms"].mean()),
                "useful_deliveries_per_kb_mean": float(gsc["useful_deliveries_per_kb"].mean()),
            }

    summary = {
        "programme": "fabric_distributed_gossipsub",
        "execution_mode": "local_wan_emulated_go_libp2p",
        "hardware_status": "Unmodified go-libp2p GossipSub v1.1 (v0.41.1/v0.13.1) executed across 2-site TCP WAN delay bridges (16-128 peers); FABlib L2STS multi-site VM orchestrator ready pending FABRIC project credentials",
        "prediction_lock_verified": ok_lock,
        "prediction_lock_sha256": frozen_env["payload_sha256"],
        "event_schema_audit": combined_stream.audit_failed_attempt_retention(),
        "total_holdout_runs": int(len(df)),
        "exact_clipping_identity_max_err": float(df["clipping_abs_err"].max()),
        "exact_clipping_identity_mean_err": float(df["clipping_abs_err"].mean()),
        "calibrated_wan_delays_ms": {
            "intra_site": frozen["calibrated_intra_site_delay_ms"],
            "cross_site": frozen["calibrated_cross_site_delay_ms"],
        },
        "holdout_calibration": cal_all,
        "strictly_unseen_calibration": cal_unseen,
        "poisson_rate_only_calibration": cal_poisson,
        "holdout_prediction_points": holdout_points,
        "control_comparison_k2": control_k2,
        "stage_breakdown_k2": stage_k2,
        "paired_contrasts_capped_K124": contrasts,
    }

    out_path = args.results_dir / "gossipsub_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote distributed GossipSub analysis summary -> {out_path}")
    print(f"  Exact clipping identity max|obs - (1-L_recv)| = {summary['exact_clipping_identity_max_err']:.2e}")
    print(f"  Held-out generalization (all {cal_all['n']} cells): r={cal_all['r']:.3f}, MAE={cal_all['mae']*100:.2f} pp, slope={cal_all['slope']:.3f}, sign_acc={cal_all['sign_accuracy']*100:.1f}%")
    print(f"  Strictly unseen (K in {{1,4}} or N in {{64,128}}, {cal_unseen['n']} cells): r={cal_unseen['r']:.3f}, MAE={cal_unseen['mae']*100:.2f} pp, sign_acc={cal_unseen['sign_accuracy']*100:.1f}%")
    print(f"  Poisson rate-only baseline: MAE={cal_poisson['mae']*100:.2f} pp")
    for s in ("bursty", "synchronized", "regular", "staggered", "curvature_guided"):
        info = control_k2[s]
        print(f"  K=2 {s:17s}: admit={info['admit_rate_mean']*100:5.1f}%, reach={info['deadline_reach_mean']*100:5.1f}%, p95={info['p95_latency_ms_mean']:5.1f} ms, deliv/KB={info['useful_deliveries_per_kb_mean']:.3f}")


if __name__ == "__main__":
    main()
