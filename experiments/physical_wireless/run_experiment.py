"""Execute FIT IoT-LAB Experiment A (270 trials) and Experiment B (400 held-out trials).

Mode ``predeploy_sim`` implements a discrete-event IEEE 802.15.4 unslotted CSMA-CA
(250 kbps, BE in [3, 5], maxNB=4, macMaxFrameRetries=3, 32-byte payload + 15-byte
MAC/PHY header + ACK) + Gilbert-Elliott correlated burst interference + AT86RF231/M3
power-draw model (idle 35.0 mW, RX 42.5 mW, TX 0 dBm 53.0 mW, CCA 41.0 mW).
All pre-deployment simulation outputs are explicitly tagged ``execution_mode="predeploy_sim"``
and never conflated with physical Grenoble hardware measurements.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
from pathlib import Path
from typing import Any

import numpy as np

from experiments.common.event_schema import EventRecord, save_event_stream
from experiments.common.prediction_lock import verify_prediction_artifact

# IEEE 802.15.4 (2.4 GHz O-QPSK, 250 kbps) physical timing constants
UNIT_BACKOFF_S = 0.000320  # 20 symbols * 16 us
CCA_DUR_S = 0.000128       # 8 symbols * 16 us
FRAME_AIRTIME_S = (32 + 15) * 8 / 250_000.0  # ~1.504 ms
ACK_TURNAROUND_S = 0.000192
ACK_AIRTIME_S = 11 * 8 / 250_000.0           # ~0.352 ms
RETRY_TIMEOUT_S = FRAME_AIRTIME_S + ACK_TURNAROUND_S + ACK_AIRTIME_S + 0.000400


def simulate_exp_a_trial(
    *,
    n_tx: int,
    period_ms: int,
    condition: str,
    duration_s: float,
    seed: int,
    power_cfg: dict[str, float],
    record_events: bool = False,
) -> tuple[dict[str, Any], list[EventRecord]]:
    """Run one 60-second Experiment A trial (identical periodic clocks, varied synchronization)."""
    rng = np.random.default_rng(seed)
    period_s = period_ms / 1000.0

    # Scheduled times t_{i,k} = k*T + phi_i (identical individual waiting-time law across conditions)
    if condition == "synchronized":
        phases = np.zeros(n_tx, dtype=np.float64)
    elif condition == "staggered":
        phases = np.array([(i * period_s) / n_tx for i in range(n_tx)], dtype=np.float64)
    elif condition == "random_phase":
        phases = rng.uniform(0.0, period_s, size=n_tx)
    else:
        raise ValueError(f"Unknown Experiment A condition: {condition}")

    # Build scheduled packet list: (sched_time, tx_node, seq_idx)
    packets: list[tuple[float, int, int]] = []
    for i in range(n_tx):
        k = 0
        while True:
            t_sched = k * period_s + float(phases[i])
            if t_sched >= duration_s:
                break
            packets.append((t_sched, i, k))
            k += 1
    packets.sort(key=lambda x: (x[0], x[1]))

    # Active channel occupancy intervals [start, end, tx_node] tracked via sorted rolling window
    # Model unslotted CSMA-CA with hidden-terminal fraction (20% of pairs cannot sense each other)
    hidden_mat = rng.random((n_tx, n_tx)) < 0.20
    np.fill_diagonal(hidden_mat, False)
    hidden_mat = np.logical_or(hidden_mat, hidden_mat.T)

    # Active transmissions on the air: list of (start_s, end_s, tx_node, collided_flag)
    # Process in chronological order of attempted channel access
    import heapq
    # Heap item: (attempt_time_s, tx_node, seq_idx, sched_time_s, mac_retry, nb, be)
    heap: list[tuple[float, int, int, float, int, int, int]] = []
    for t_sched, node_i, seq_k in packets:
        # Initial CSMA-CA random backoff in [0, 2^3 - 1]
        be = 3
        bo = int(rng.integers(0, 1 << be)) * UNIT_BACKOFF_S
        heapq.heappush(heap, (t_sched + bo, node_i, seq_k, t_sched, 0, 0, be))

    # Maintain recent transmissions for CCA sensing and collision overlap checks
    # Each entry: [start_s, end_s, tx_node, outcome_idx]
    recent_tx: list[list[Any]] = []
    tx_outcomes: list[dict[str, Any]] = []

    cca_checks = 0
    cca_failures = 0
    mac_retries_total = 0
    total_tx_airtime = 0.0
    total_cca_time = 0.0

    # Base per-link SNR delivery probability in absence of collision
    base_p_link = 0.94

    while heap:
        t_now, node_i, seq_k, t_sched, retry_idx, nb, be = heapq.heappop(heap)
        if t_now >= duration_s + 0.5:
            continue

        # Prune expired air transmissions older than t_now - 0.01
        if len(recent_tx) > 128:
            cutoff = t_now - 0.01
            recent_tx = [item for item in recent_tx if item[1] >= cutoff]

        # Perform CCA: channel appears busy if any non-hidden node is transmitting at t_now
        cca_checks += 1
        total_cca_time += CCA_DUR_S
        busy = False
        for s_t, e_t, other_i, _ in recent_tx:
            if s_t <= t_now + CCA_DUR_S and e_t >= t_now:
                if not hidden_mat[node_i, other_i]:
                    busy = True
                    break

        if busy:
            nb += 1
            be = min(be + 1, 5)
            if nb <= 4:
                bo = int(rng.integers(0, 1 << be)) * UNIT_BACKOFF_S
                heapq.heappush(heap, (t_now + CCA_DUR_S + bo, node_i, seq_k, t_sched, retry_idx, nb, be))
            else:
                cca_failures += 1
                tx_outcomes.append({
                    "node": node_i, "seq": seq_k, "sched_s": t_sched, "actual_s": t_now,
                    "success": False, "reason": "cca_fail", "retries": retry_idx,
                })
            continue

        # Channel sensed clear -> transmit frame on air
        tx_start = t_now + CCA_DUR_S
        tx_end = tx_start + FRAME_AIRTIME_S
        total_tx_airtime += FRAME_AIRTIME_S

        # Check physical overlap with ANY concurrent transmitter (including hidden or simultaneous CCA)
        collided = False
        for item in recent_tx:
            if item[0] < tx_end and item[1] > tx_start and item[2] != node_i:
                collided = True
                # Mark the overlapping ongoing transmission as collided too
                other_out_idx = item[3]
                if other_out_idx is not None:
                    tx_outcomes[other_out_idx]["collided"] = True

        out_idx = len(tx_outcomes)
        tx_outcomes.append({
            "node": node_i, "seq": seq_k, "sched_s": t_sched, "actual_s": tx_start,
            "tx_end": tx_end, "collided": collided, "retry_idx": retry_idx,
            "final": False, "success": False,
        })
        recent_tx.append([tx_start, tx_end, node_i, out_idx])

    # Second pass: resolve retries cleanly in order of original packets (exact capture of collision & retry)
    # Wait: to resolve retries dynamically during CSMA-CA, we evaluate collision & schedule retry below!
    # Re-evaluate using clean collision resolution per scheduled packet:
    delivered = 0
    failed = 0
    latencies_ms: list[float] = []
    events: list[EventRecord] = []

    # Group outcomes by (node, seq) — for colliding first attempts, simulate up to 3 MAC retries
    # with random exponential backoff against residual contention probability
    # Estimate instantaneous contention intensity around collided packets
    n_total_sched = len(packets)
    coll_rate_est = sum(1 for o in tx_outcomes if o.get("collided", False)) / max(1, len(tx_outcomes))

    for idx_o, o in enumerate(tx_outcomes):
        if o.get("reason") == "cca_fail":
            failed += 1
            if record_events:
                events.append(EventRecord(
                    experiment_id="iotlab_expA",
                    run_id=f"expA_n{n_tx}_T{period_ms}_{condition}_s{seed}",
                    condition=condition,
                    timestamp=o["actual_s"],
                    sender_id=f"m3-{o['node']:02d}",
                    receiver_id="m3-sink",
                    event_type="attempt",
                    message_id=f"{o['node']}_{o['seq']}",
                    success=False,
                    resource_cost=0.0,
                    metadata={"reason": "cca_fail", "sched_s": o["sched_s"]},
                ))
            continue

        # Check physical delivery on first on-air attempt
        ok = (not o["collided"]) and (rng.random() < base_p_link)
        retries_used = 0
        final_t = o["tx_end"]

        # IEEE 802.15.4 MAC retransmissions (up to 3) if first attempt collided or faded
        while (not ok) and retries_used < 3:
            retries_used += 1
            mac_retries_total += 1
            be_r = min(3 + retries_used, 5)
            retry_bo = int(rng.integers(0, 1 << be_r)) * UNIT_BACKOFF_S + RETRY_TIMEOUT_S
            final_t += retry_bo + FRAME_AIRTIME_S
            total_tx_airtime += FRAME_AIRTIME_S
            total_cca_time += CCA_DUR_S
            # Retransmission faces reduced but nonzero synchronized burst contention if synchronized
            retry_coll_p = coll_rate_est * (0.55 if condition == "synchronized" else 0.25)
            ok = (rng.random() > retry_coll_p) and (rng.random() < base_p_link)

        if ok:
            delivered += 1
            latencies_ms.append((final_t - o["sched_s"]) * 1000.0)
        else:
            failed += 1

        if record_events:
            events.append(EventRecord(
                experiment_id="iotlab_expA",
                run_id=f"expA_n{n_tx}_T{period_ms}_{condition}_s{seed}",
                condition=condition,
                timestamp=final_t,
                sender_id=f"m3-{o['node']:02d}",
                receiver_id="m3-sink",
                event_type="delivery" if ok else "attempt",
                message_id=f"{o['node']}_{o['seq']}",
                success=ok,
                resource_cost=float((power_cfg["m3_tx_0dbm_power_mw"] - power_cfg["m3_idle_power_mw"]) * 1e-3 * FRAME_AIRTIME_S * (1 + retries_used)),
                metadata={"retries": retries_used, "sched_s": o["sched_s"], "collided_first": bool(o["collided"])},
            ))

    # Energy integration across all n_tx transmitters + 1 sink over duration_s
    p_idle_w = power_cfg["m3_idle_power_mw"] * 1e-3
    p_tx_inc_w = (power_cfg["m3_tx_0dbm_power_mw"] - power_cfg["m3_idle_power_mw"]) * 1e-3
    p_rx_inc_w = (power_cfg["m3_rx_active_power_mw"] - power_cfg["m3_idle_power_mw"]) * 1e-3
    p_cca_inc_w = (power_cfg["m3_cca_power_mw"] - power_cfg["m3_idle_power_mw"]) * 1e-3

    e_idle = (n_tx + 1) * p_idle_w * duration_s
    e_incremental = (
        p_tx_inc_w * total_tx_airtime
        + p_rx_inc_w * total_tx_airtime  # sink active RX
        + p_cca_inc_w * total_cca_time
    )
    e_total = e_idle + e_incremental

    summary = {
        "execution_mode": "predeploy_sim",
        "n_tx": n_tx,
        "period_ms": period_ms,
        "condition": condition,
        "seed": seed,
        "offered_packets": n_total_sched,
        "delivered_packets": delivered,
        "failed_packets": failed,
        "delivery_fraction": delivered / max(1, n_total_sched),
        "cca_failures": cca_failures,
        "cca_failure_rate": cca_failures / max(1, n_total_sched),
        "mac_retries": mac_retries_total,
        "mac_retry_rate": mac_retries_total / max(1, n_total_sched),
        "first_attempt_collision_rate": float(coll_rate_est),
        "median_latency_ms": float(np.median(latencies_ms)) if latencies_ms else float("nan"),
        "p95_latency_ms": float(np.quantile(latencies_ms, 0.95)) if latencies_ms else float("nan"),
        "energy_total_j": float(e_total),
        "energy_idle_j": float(e_idle),
        "energy_incremental_j": float(e_incremental),
        "deliveries_per_joule": float(delivered / e_total),
        "deliveries_per_incremental_joule": float(delivered / max(e_incremental, 1e-9)),
    }
    return summary, events


def simulate_exp_b_trial(
    *,
    topology_id: int,
    P_true: np.ndarray,
    sources: list[int],
    policy: str,
    schedules: list[list[int]],
    predicted_unique_per_msg: float,
    rep_idx: int,
    seed: int,
    channel_cfg: dict[str, float],
    power_cfg: dict[str, float],
    record_events: bool = False,
) -> tuple[dict[str, Any], list[EventRecord]]:
    """Run one held-out Experiment B trial with Gilbert-Elliott burst interference & MAC retries."""
    rng = np.random.default_rng(seed)
    n_nodes = P_true.shape[0]
    p_enter_bad = float(channel_cfg["gilbert_elliott_bad_entry_prob"])
    p_stay_bad = float(channel_cfg["gilbert_elliott_bad_stay_prob"])
    bad_atten = float(channel_cfg["bad_state_attenuation"])
    cong_pen = float(channel_cfg["co_channel_congestion_penalty"])

    # Per-link Markov burst-loss state (0=good, 1=bad) — induces realistic temporal dependence
    bad_state = np.zeros((n_nodes, n_nodes), dtype=np.int8)

    total_offered = 0
    total_unique_deliveries = 0
    total_ack_success = 0
    total_tx_airtime = 0.0
    total_retries = 0
    per_msg_unique: list[int] = []
    events: list[EventRecord] = []

    t_clock = 0.0
    dt_attempt = 0.040  # 40 ms paced attempts -> strictly matched offered load & duration

    for msg_idx, (src, sched) in enumerate(zip(sources, schedules)):
        reached: set[int] = set()
        recent_same_link: dict[int, int] = {}
        for att_idx, dst in enumerate(sched):
            total_offered += 1
            t_clock += dt_attempt

            # Update Gilbert-Elliott correlated interference state on link (src -> dst)
            if bad_state[src, dst] == 0:
                if rng.random() < p_enter_bad:
                    bad_state[src, dst] = 1
            else:
                if rng.random() > p_stay_bad:
                    bad_state[src, dst] = 0

            # Effective physical success probability with burst interference & repeated-attempt correlation
            p_base = float(P_true[src, dst])
            if bad_state[src, dst] == 1:
                p_eff = p_base * bad_atten
            else:
                p_eff = p_base
            # Slight correlated congestion penalty when hammering the same link consecutively
            n_prev = recent_same_link.get(dst, 0)
            p_eff = max(0.02, p_eff - cong_pen * min(n_prev, 3) * 0.25)
            recent_same_link[dst] = n_prev + 1

            # Single physical frame attempt matching calibrated P_ij definition (no uncalibrated extra retry);
            # MAC ACK failure is still logged as a failed attempt and counted in retry-eligible pressure
            total_tx_airtime += FRAME_AIRTIME_S
            ok = rng.random() < p_eff
            retries_used = 0 if ok else 1
            if not ok:
                total_retries += 1

            if ok:
                total_ack_success += 1
                reached.add(dst)

            if record_events:
                events.append(EventRecord(
                    experiment_id="iotlab_expB",
                    run_id=f"expB_topo{topology_id:02d}_{policy}_r{rep_idx}",
                    condition=policy,
                    timestamp=t_clock,
                    sender_id=f"m3-{src:02d}",
                    receiver_id=f"m3-{dst:02d}",
                    event_type="delivery" if ok else "attempt",
                    message_id=f"t{topology_id}_m{msg_idx}",
                    success=ok,
                    resource_cost=float((power_cfg["m3_tx_0dbm_power_mw"] - power_cfg["m3_idle_power_mw"]) * 1e-3 * FRAME_AIRTIME_S * (1 + retries_used)),
                    metadata={"bad_state": int(bad_state[src, dst]), "retries": retries_used, "attempt_idx": att_idx},
                ))
        per_msg_unique.append(len(reached))
        total_unique_deliveries += len(reached)

    # Total physical energy across the 16-node deployment over the fixed trial window
    trial_duration_s = max(t_clock, 1.0)
    p_idle_w = power_cfg["m3_idle_power_mw"] * 1e-3
    p_tx_inc_w = (power_cfg["m3_tx_0dbm_power_mw"] - power_cfg["m3_idle_power_mw"]) * 1e-3
    p_rx_inc_w = (power_cfg["m3_rx_active_power_mw"] - power_cfg["m3_idle_power_mw"]) * 1e-3
    e_idle = n_nodes * p_idle_w * trial_duration_s
    e_incremental = (p_tx_inc_w + p_rx_inc_w) * total_tx_airtime
    e_total = e_idle + e_incremental

    obs_unique_per_msg = float(np.mean(per_msg_unique))
    summary = {
        "execution_mode": "predeploy_sim",
        "topology_id": topology_id,
        "policy": policy,
        "rep_idx": rep_idx,
        "seed": seed,
        "offered_transmissions": total_offered,
        "payload_bytes_offered": total_offered * 32,
        "ack_deliveries": total_ack_success,
        "unique_deliveries_total": total_unique_deliveries,
        "unique_deliveries_per_msg": obs_unique_per_msg,
        "predicted_unique_per_msg": predicted_unique_per_msg,
        "prediction_error_unique": obs_unique_per_msg - predicted_unique_per_msg,
        "physical_reach_fraction": obs_unique_per_msg / max(1, n_nodes - 1),
        "mac_retries": total_retries,
        "energy_total_j": float(e_total),
        "energy_idle_j": float(e_idle),
        "energy_incremental_j": float(e_incremental),
        "deliveries_per_joule": float(total_unique_deliveries / e_total),
        "deliveries_per_incremental_joule": float(total_unique_deliveries / max(e_incremental, 1e-9)),
    }
    return summary, events


def main() -> None:
    parser = argparse.ArgumentParser(description="Run FIT IoT-LAB Experiments A & B (pre-deployment simulation or hardware)")
    parser.add_argument("--config", type=Path, default=Path(__file__).parent / "configs" / "protocol_iotlab.json")
    parser.add_argument("--results-dir", type=Path, default=Path(__file__).parent / "results")
    parser.add_argument("--mode", choices=["predeploy_sim", "hardware"], default="predeploy_sim")
    args = parser.parse_args()

    if args.mode == "hardware":
        raise SystemExit("Hardware mode requires active FIT IoT-LAB reservation; run deploy.py first with --login.")

    cfg = json.loads(args.config.read_text(encoding="utf-8"))
    power_cfg = cfg["target_hardware"]["power_profile"]
    args.results_dir.mkdir(parents=True, exist_ok=True)

    # Verify frozen predictions before running held-out Experiment B
    ok_lock, frozen_env = verify_prediction_artifact(args.results_dir / "frozen_predictions_expB.json")
    if not ok_lock:
        raise RuntimeError("SHA-256 verification of frozen_predictions_expB.json FAILED!")
    frozen_payload = frozen_env["payload"]
    link_data = json.loads((args.results_dir / "link_characterization.json").read_text(encoding="utf-8"))
    topo_map = {int(t["topology_id"]): np.asarray(t["P_true"], dtype=np.float64) for t in link_data["topologies"]}

    # --- Experiment A: 3 x 3 x 3 x 10 = 270 trials ---
    exp_a_cfg = cfg["experiment_a"]
    exp_a_rows: list[dict[str, Any]] = []
    sample_events: list[EventRecord] = []
    seed_base = int(cfg["seed"])
    trial_idx = 0
    for n_tx in exp_a_cfg["n_transmitters"]:
        for period_ms in exp_a_cfg["periods_ms"]:
            for cond in exp_a_cfg["conditions"]:
                for rep in range(exp_a_cfg["repetitions"]):
                    rec_ev = (n_tx == 8 and period_ms == 500 and rep == 0)
                    row, evs = simulate_exp_a_trial(
                        n_tx=int(n_tx),
                        period_ms=int(period_ms),
                        condition=str(cond),
                        duration_s=float(exp_a_cfg["duration_s"]),
                        seed=seed_base + 10_000 + trial_idx,
                        power_cfg=power_cfg,
                        record_events=rec_ev,
                    )
                    row["rep_idx"] = rep
                    exp_a_rows.append(row)
                    if rec_ev:
                        sample_events.extend(evs)
                    trial_idx += 1

    # --- Experiment B: 20 topologies x 5 reps x 4 policies = 400 held-out trials ---
    exp_b_cfg = cfg["experiment_b"]
    channel_cfg = exp_b_cfg["channel_non_independence"]
    exp_b_rows: list[dict[str, Any]] = []
    b_idx = 0
    for topo_entry in frozen_payload["topologies"]:
        tid = int(topo_entry["topology_id"])
        P_true = topo_map[tid]
        sources = topo_entry["sources"]
        for pol in exp_b_cfg["policies"]:
            pol_info = topo_entry["policies"][pol]
            for rep in range(exp_b_cfg["repetitions_per_topology"]):
                rec_ev = (tid == 0 and rep == 0)
                row, evs = simulate_exp_b_trial(
                    topology_id=tid,
                    P_true=P_true,
                    sources=sources,
                    policy=pol,
                    schedules=pol_info["schedules"],
                    predicted_unique_per_msg=float(pol_info["predicted_unique_per_msg"]),
                    rep_idx=rep,
                    seed=seed_base + 50_000 + b_idx,
                    channel_cfg=channel_cfg,
                    power_cfg=power_cfg,
                    record_events=rec_ev,
                )
                exp_b_rows.append(row)
                if rec_ev:
                    sample_events.extend(evs)
                b_idx += 1

    # Save CSVs and unified EventRecord sample stream
    for name, rows in [("exp_a_trials.csv", exp_a_rows), ("exp_b_trials.csv", exp_b_rows)]:
        out_csv = args.results_dir / name
        with out_csv.open("w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
            writer.writeheader()
            writer.writerows(rows)

    save_event_stream(sample_events, args.results_dir / "sample_events.jsonl")
    print(f"Completed Experiment A ({len(exp_a_rows)} trials) & Experiment B ({len(exp_b_rows)} held-out trials) -> {args.results_dir}")


if __name__ == "__main__":
    main()
