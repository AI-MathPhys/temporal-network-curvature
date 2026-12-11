"""Calibration analysis, curvature-guided phase optimization, and frozen out-of-sample predictions.

Implements Sections 3.6, 3.7, and 3.9:
1. Reads independent calibration runs (Stage F1, 32 peers, calibration capacities K in {0, 2, 8})
   to extract measured intra-site and cross-site propagation delays tau_{p->s} and baseline
   offered-arrival window spectra L_recv(K).
2. Optimizes publisher phases phi* in [0, T)^P minimizing predicted receiver-window overflow:
       L(phi) = sum_{s, w} (c_{s, w}(phi) - K_target)_+
   while preserving every publisher's exact message count and nominal period T.
3. Freezes both phi* and out-of-sample admission predictions for unseen capacities (K=1, 4)
   and unseen network scales (N=64, 128) with a SHA-256 integrity digest before held-out runs.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np

from experiments.common.prediction_lock import freeze_prediction_artifact
from experiments.common.rank_spectrum import rank_tail_spectrum


def simulate_receiver_window_counts_for_phases(
    phases_ms: np.ndarray,
    pub_sites: np.ndarray,
    intra_delay_ms: float,
    cross_delay_ms: float,
    *,
    period_ms: float = 160.0,
    window_ms: float = 50.0,
    n_periods: int = 30,
    jitter_sd_ms: float = 3.5,
    seed: int = 2026,
) -> np.ndarray:
    """Predict pooled receiver-window offered arrival counts across both sites for phase vector phi."""
    rng = np.random.default_rng(seed)
    n_pub = len(phases_ms)
    # Discretize arrival times across n_periods at Site 0 and Site 1 receivers
    total_ms = n_periods * period_ms + 2.0 * window_ms
    n_wins = int(math.ceil(total_ms / window_ms)) + 2
    counts_all: list[int] = []

    for rcv_site in (0, 1):
        win_cnt = np.zeros(n_wins, dtype=np.int64)
        for p in range(n_pub):
            base_delay = intra_delay_ms if int(pub_sites[p]) == rcv_site else cross_delay_ms
            # Each publisher emits at k * period_ms + phi_p
            ts = phases_ms[p] + np.arange(n_periods, dtype=np.float64) * period_ms + base_delay
            if jitter_sd_ms > 0:
                ts = ts + rng.normal(0.0, jitter_sd_ms, size=n_periods)
            ws = np.floor(np.maximum(ts, 0.0) / window_ms).astype(np.int64)
            ws = ws[ws < n_wins]
            np.add.at(win_cnt, ws, 1)
        # Drop first & last boundary periods
        lo_w = int(math.ceil(period_ms / window_ms))
        hi_w = int(math.floor((n_periods - 1) * period_ms / window_ms))
        pos = win_cnt[lo_w:hi_w]
        counts_all.extend(int(c) for c in pos if c > 0)

    return np.asarray(counts_all, dtype=np.int64)


def overflow_loss(counts: np.ndarray, k_cap: int) -> float:
    """Total excess arrivals sum_{v,w} (c_{v,w} - K)_+ normalized per offered arrival."""
    if counts.size == 0:
        return 0.0
    excess = np.maximum(counts - k_cap, 0)
    return float(excess.sum() / counts.sum())


def optimize_curvature_phases(
    n_pub: int,
    intra_delay_ms: float,
    cross_delay_ms: float,
    *,
    period_ms: float = 160.0,
    window_ms: float = 50.0,
    k_target: int = 2,
    seed: int = 2026,
) -> dict[str, Any]:
    """Minimize receiver overflow L(phi) = sum_{v,w} (c_{v,w}(phi) - K)_+ via coordinate search.

    Explicitly compensates for asymmetric inter-site WAN propagation delay so arrivals
    at BOTH Site 0 and Site 1 receivers are spread evenly across 50 ms validation windows,
    unlike naive uniform source staggering (phi_p = p*T/P) which ignores cross-site delay.
    """
    pub_sites = np.array([p % 2 for p in range(n_pub)], dtype=np.int64)
    # Baseline: naive uniform source staggering
    phi_stag = np.array([(p / n_pub) * period_ms for p in range(n_pub)], dtype=np.float64)
    loss_stag = overflow_loss(
        simulate_receiver_window_counts_for_phases(
            phi_stag, pub_sites, intra_delay_ms, cross_delay_ms,
            period_ms=period_ms, window_ms=window_ms, n_periods=40, jitter_sd_ms=3.0, seed=seed,
        ),
        k_target,
    )

    # Analytical delay-compensated initialization: shift Site-1 publishers by half-slot minus
    # cross-site delay differential so arrivals interleave cleanly at both sites, then refine!
    delta_delay = cross_delay_ms - intra_delay_ms
    site0_pubs = [p for p in range(n_pub) if pub_sites[p] == 0]
    site1_pubs = [p for p in range(n_pub) if pub_sites[p] == 1]

    best_phi = phi_stag.copy()
    best_loss = loss_stag

    # Multi-start over candidate inter-site phase offsets + discrete coordinate descent
    n_grid = 32
    grid_vals = np.linspace(0.0, period_ms, n_grid, endpoint=False)

    for offset_idx, offset_ms in enumerate(np.linspace(0.0, period_ms / max(1, len(site0_pubs)), 12, endpoint=False)):
        phi = np.zeros(n_pub, dtype=np.float64)
        for idx, p in enumerate(site0_pubs):
            phi[p] = (idx / max(1, len(site0_pubs))) * period_ms
        for idx, p in enumerate(site1_pubs):
            phi[p] = ((idx / max(1, len(site1_pubs))) * period_ms + offset_ms - 0.5 * delta_delay) % period_ms

        cur_loss = overflow_loss(
            simulate_receiver_window_counts_for_phases(
                phi, pub_sites, intra_delay_ms, cross_delay_ms,
                period_ms=period_ms, window_ms=window_ms, n_periods=35, jitter_sd_ms=3.0, seed=seed + offset_idx,
            ),
            k_target,
        )
        if cur_loss < best_loss:
            best_loss = cur_loss
            best_phi = phi.copy()

    # Coordinate refinement over all publishers to minimize joint overflow across K=1 and K=2
    for sweep in range(3):
        improved = False
        for p in range(n_pub):
            orig = best_phi[p]
            for cand in grid_vals:
                best_phi[p] = cand
                c_pred = simulate_receiver_window_counts_for_phases(
                    best_phi, pub_sites, intra_delay_ms, cross_delay_ms,
                    period_ms=period_ms, window_ms=window_ms, n_periods=35, jitter_sd_ms=3.0, seed=seed + 100 + sweep,
                )
                # Primary objective L(phi; K=2) with small tie-breaker on K=1 to maximize window flatness
                score = overflow_loss(c_pred, k_target) + 0.15 * overflow_loss(c_pred, 1)
                c_orig_pred = simulate_receiver_window_counts_for_phases(
                    np.where(np.arange(n_pub) == p, orig, best_phi),
                    pub_sites, intra_delay_ms, cross_delay_ms,
                    period_ms=period_ms, window_ms=window_ms, n_periods=35, jitter_sd_ms=3.0, seed=seed + 100 + sweep,
                )
                orig_score = overflow_loss(c_orig_pred, k_target) + 0.15 * overflow_loss(c_orig_pred, 1)
                if score + 1e-6 < orig_score:
                    orig = cand
                    improved = True
            best_phi[p] = orig
        if not improved:
            break

    final_counts = simulate_receiver_window_counts_for_phases(
        best_phi, pub_sites, intra_delay_ms, cross_delay_ms,
        period_ms=period_ms, window_ms=window_ms, n_periods=60, jitter_sd_ms=3.0, seed=seed + 999,
    )
    final_loss = overflow_loss(final_counts, k_target)
    return {
        "phases_ms": [float(x) for x in best_phi],
        "predicted_overflow_staggered_k2": float(loss_stag),
        "predicted_overflow_curvature_guided_k2": float(final_loss),
        "predicted_L_recv_curvature_guided": [float(x) for x in rank_tail_spectrum(final_counts, m_max=10)],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Fit calibration kernel, optimize curvature phases, and freeze predictions")
    parser.add_argument("--config", type=Path, default=Path(__file__).parent / "configs" / "protocol_fabric.json")
    parser.add_argument("--results-dir", type=Path, default=Path(__file__).parent / "results")
    args = parser.parse_args()

    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    calib_path = args.results_dir / "calibration_runs_F1.json"
    calib_runs = json.loads(calib_path.read_text(encoding="utf-8"))

    # 1. Estimate empirical intra-site & cross-site propagation delays from uncapped calibration runs
    uncapped = [r for r in calib_runs if int(r["val_cap"]) == 0]
    intra_ms = float(np.mean([r["site_delay_summary_ms"]["intra_site_mean_ms"] for r in uncapped]))
    cross_ms = float(np.mean([r["site_delay_summary_ms"]["cross_site_mean_ms"] for r in uncapped]))

    # 2. Extract baseline calibration receiver rank-tail spectra L_recv(K) from uncapped calibration runs per schedule
    calib_L_recv_by_sched: dict[str, np.ndarray] = {}
    for sched in ("bursty", "regular", "synchronized", "staggered"):
        sub = [r for r in uncapped if r["schedule"] == sched]
        if sub:
            calib_L_recv_by_sched[sched] = np.mean([np.asarray(r["L_recv_1_to_16"], dtype=np.float64) for r in sub], axis=0)

    # 3. Optimize curvature-guided publisher phases phi* using calibrated WAN delays
    n_pub = int(cfg["stages"]["F1_calibration_and_sweep"]["n_publishers"])
    opt = optimize_curvature_phases(
        n_pub=n_pub,
        intra_delay_ms=intra_ms,
        cross_delay_ms=cross_ms,
        period_ms=float(cfg["publisher_period_ms"]),
        window_ms=float(cfg["validator_window_ms"]),
        k_target=2,
        seed=int(cfg["seed"]),
    )

    # Save phase vector JSON consumed directly by peer/gossipsub_peer -phases-json
    phases_path = args.results_dir / "curvature_guided_phases.json"
    phases_path.write_text(json.dumps({"phases_ms": opt["phases_ms"]}, indent=2) + "\n", encoding="utf-8")

    # 4. Freeze out-of-sample admission predictions for EVERY (schedule, K) across unseen K & scales N=64, 128
    # Note: receiver arrival count per 50ms window depends on total offered publication rate (n_publishers / period_ms)
    # which is held constant across N=32, 64, 128 -> zero-shot transfer of 1 - L_recv_calib(K)!
    frozen_admit_preds: dict[str, dict[str, float]] = {}
    for sched, L_arr in calib_L_recv_by_sched.items():
        frozen_admit_preds[sched] = {"0": 1.0}
        for k in (1, 2, 4, 8):
            frozen_admit_preds[sched][str(k)] = float(np.clip(1.0 - L_arr[k - 1], 0.0, 1.0))

    L_cg = np.asarray(opt["predicted_L_recv_curvature_guided"], dtype=np.float64)
    frozen_admit_preds["curvature_guided"] = {"0": 1.0}
    for k in (1, 2, 4, 8):
        frozen_admit_preds["curvature_guided"][str(k)] = float(np.clip(1.0 - L_cg[k - 1], 0.0, 1.0))

    # Also compute conventional Poisson M/D/1 / rate-only baseline predictions (same mean load lambda_w across all schedules!)
    # Mean offered messages per 50 ms window = (n_publishers / (period_ms/1000)) * (window_ms/1000)
    lam_w = (n_pub / (float(cfg["publisher_period_ms"]) / 1000.0)) * (float(cfg["validator_window_ms"]) / 1000.0)
    poisson_preds: dict[str, float] = {"0": 1.0}
    # For Poisson(lam_w), E[min(C, K)] / E[C]
    c_grid = np.arange(0, 60)
    pmf = np.exp(-lam_w) * (lam_w ** c_grid) / np.array([math.factorial(int(c)) for c in c_grid], dtype=np.float64)
    for k in (1, 2, 4, 8):
        poisson_preds[str(k)] = float(np.sum(np.minimum(c_grid, k) * pmf) / max(lam_w, 1e-9))

    payload = {
        "calibrated_intra_site_delay_ms": intra_ms,
        "calibrated_cross_site_delay_ms": cross_ms,
        "mean_window_arrival_load_lambda": lam_w,
        "curvature_guided_phases_ms": opt["phases_ms"],
        "predicted_overflow_staggered_k2": opt["predicted_overflow_staggered_k2"],
        "predicted_overflow_curvature_guided_k2": opt["predicted_overflow_curvature_guided_k2"],
        "frozen_admit_predictions_by_schedule_K": frozen_admit_preds,
        "poisson_rate_only_baseline_by_K": poisson_preds,
    }
    env = freeze_prediction_artifact(
        payload,
        args.results_dir / "frozen_predictions_fabric.json",
        programme="fabric_distributed_gossipsub",
        protocol_version=cfg["protocol_version"],
    )
    print(f"Frozen FABRIC GossipSub predictions (SHA-256: {env['payload_sha256'][:16]}...)")
    print(f"  Calibrated WAN delays: intra-site={intra_ms:.2f} ms, cross-site={cross_ms:.2f} ms")
    print(f"  K=2 frozen admit preds: " + ", ".join(f"{s}={frozen_admit_preds[s]['2']*100:.1f}%" for s in frozen_admit_preds))
    print(f"  Poisson rate-only baseline at K=2: {poisson_preds['2']*100:.1f}% (blind to schedule)")


if __name__ == "__main__":
    main()
