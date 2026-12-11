"""Live FIT IoT-LAB Grenoble M3 follow-up hardware runner:

1. ``expB2`` (Follow-Up 1): Physical transitional-link & co-channel burst-interference regime
   (16 protocol M3 boards + 4 co-channel burst-traffic M3 boards with CSMA-CA enabled,
   channel 26, PAN 0xCAFE). Directly tests pure nonlinear marginal curvature
   ``curvature_guided`` against calibrated ``strength_round_robin`` (and uncalibrated
   baselines) plus real physical burst-channel departure from independent attempts.

2. ``expB3`` (Follow-Up 2): Live physical 2-hop multi-hop forwarding across ~30 m Grenoble
   corridors (16 M3 boards per corridor, hardware ``relaymode`` forwarding). Tests exact
   two-hop curvature-guided bridge allocation (``curvature_2hop``) against myopic 1-hop
   curvature (``curvature_1hop``), ``round_robin``, ``uniform_random``, and ``persistent``,
   with SHA-256 frozen analytical 2-hop reach predictions and real OML hardware energy.
"""
from __future__ import annotations

import argparse
import csv
import json
import random
import subprocess
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

import numpy as np

from run_live_iotlab_hardware import (
    SerialSession,
    build_exp_b_schedule,
    canonical_sha256,
    configure_and_verify_radios,
    get_free_grenoble_m3,
    integrate_deployment_energy,
    parse_tagged_lines,
    submit_specific_nodes,
    wait_for_oml_flush,
)


# =============================================================================
# FOLLOW-UP 1 (Exp B2): Transitional links & real physical co-channel burst interference
# =============================================================================
def select_b2_wings(free: list[dict[str, Any]], n_topos: int = 3, n_reserve: int = 22) -> list[list[dict[str, Any]]]:
    """Select ``n_topos`` disjoint ~20 m corridor wings with 22 M3 boards (16 proto + 4 bg + 2 spare)."""
    wing_specs = [
        (0.0, 5.0, 0.0, 20.5),
        (0.0, 5.0, 21.0, 41.5),
        (0.0, 5.0, 42.0, 62.5),
        (24.0, 28.0, 20.0, 41.0),
        (24.0, 28.0, 41.5, 62.5),
    ]
    topos: list[list[dict[str, Any]]] = []
    used: set[int] = set()
    for y_lo, y_hi, x_lo, x_hi in wing_specs:
        if len(topos) >= n_topos:
            break
        cand = [
            n for n in free
            if n["nid"] not in used and y_lo <= n["y"] <= y_hi and x_lo <= n["x"] <= x_hi
        ]
        cand.sort(key=lambda d: (d["x"], d["z"], d["y"]))
        if len(cand) >= n_reserve:
            idxs = np.linspace(0, len(cand) - 1, n_reserve, dtype=int)
            chosen = [cand[i] for i in idxs]
            for c in chosen:
                used.add(c["nid"])
            topos.append(chosen)
    if len(topos) < n_topos:
        raise RuntimeError(f"Only found {len(topos)} disjoint B2 wings with >= {n_reserve} free nodes")
    return topos


def predicted_policy_advantage_over_srr(P_hat: np.ndarray, budget: int) -> tuple[float, float, int]:
    """Pre-calibration diagnostic: expected (curv - strength_rr) advantage across nodes."""
    diffs = []
    n_inter = 0
    for s in range(P_hat.shape[0]):
        row = P_hat[s]
        elig = [j for j in range(len(row)) if j != s and row[j] > 0.02]
        n_inter += sum(1 for j in elig if 0.12 <= row[j] <= 0.80)
        if len(elig) < 4:
            continue
        rng_tmp = np.random.default_rng(1)
        sc_c = build_exp_b_schedule("curvature_guided", row, budget, rng_tmp)
        sc_s = build_exp_b_schedule("strength_round_robin", row, budget, rng_tmp)
        def eval_sc(sc: list[int]) -> float:
            cm: dict[int, int] = defaultdict(int)
            for d in sc:
                cm[d] += 1
            return sum(1.0 - ((1.0 - float(row[d])) ** c) for d, c in cm.items())
        diffs.append(eval_sc(sc_c) - eval_sc(sc_s))
    return (float(np.mean(diffs)) if diffs else 0.0), float(np.mean(P_hat[P_hat > 0.02])) if np.any(P_hat > 0.02) else 0.0, n_inter


def run_live_exp_b2_topology(
    topo_idx: int,
    reserved_nodes: list[dict[str, Any]],
    out_dir: Path,
    *,
    channel: int = 26,
    n_blocks: int = 8,
    n_msgs: int = 20,
    budget: int = 12,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    res_ids = [n["nid"] for n in reserved_nodes]
    exp_id = submit_specific_nodes(f"curvature_live_expB2_t{topo_idx}", 22, res_ids)

    trials_rows: list[dict[str, Any]] = []
    attempt_rows: list[dict[str, Any]] = []
    idle_window = (0.0, 0.0)
    proto_nodes: list[dict[str, Any]] = []
    bg_nodes: list[dict[str, Any]] = []
    chosen_preset: dict[str, Any] = {}
    P_hat = np.zeros((16, 16), dtype=np.float64)
    lock_sha256 = ""
    frozen_preds_by_pol: dict[str, float] = {}

    try:
        sess = SerialSession(exp_id)
        time.sleep(3.5)

        pairs0 = [(n["name"], idx + 1) for idx, n in enumerate(reserved_nodes)]
        confirmed = configure_and_verify_radios(sess, pairs0, channel, -9, 0)
        healthy = [n for n in reserved_nodes if n["name"] in confirmed]
        print(f"  [Exp B2 Topo {topo_idx}] Verified responsive M3 boards: {len(healthy)}/{len(reserved_nodes)}", flush=True)
        if len(healthy) < 20:
            raise RuntimeError(f"Only {len(healthy)} healthy boards (need 20: 16 proto + 4 bg)")

        # Pick 4 evenly spaced interior nodes as physical co-channel burst interferers, 16 as protocol nodes
        bg_indices = {3, 8, 12, 16}
        bg_nodes = [healthy[i] for i in sorted(bg_indices)]
        proto_nodes = [healthy[i] for i in range(len(healthy)) if i not in bg_indices][:16]
        n_nodes = len(proto_nodes)
        proto_names = [n["name"] for n in proto_nodes]
        bg_names = [n["name"] for n in bg_nodes]
        name_to_idx = {nm: idx for idx, nm in enumerate(proto_names)}
        proto_pairs = [(nm, idx + 1) for idx, nm in enumerate(proto_names)]
        bg_pairs = [(nm, 51 + idx) for idx, nm in enumerate(bg_names)]

        # 1. Pre-calibration physical channel-regime selection (strictly BEFORE independent calibration!)
        # Tests real CSMA-CA physical co-channel burst traffic (bg TX 0/+3 dBm vs proto TX -17..-9 dBm)
        presets = [
            {"name": "low_tx_mod_burst",  "proto_dbm": -12, "bg_dbm": 3, "blen": 4, "intra_ms": 2, "inter_ms": 14},
            {"name": "low_tx_heavy_burst","proto_dbm": -12, "bg_dbm": 3, "blen": 5, "intra_ms": 1, "inter_ms": 9},
            {"name": "med_tx_heavy_burst","proto_dbm": -9,  "bg_dbm": 3, "blen": 5, "intra_ms": 1, "inter_ms": 8},
            {"name": "vlow_tx_mod_burst", "proto_dbm": -17, "bg_dbm": 3, "blen": 4, "intra_ms": 2, "inter_ms": 12},
        ]
        best_score = -1e9
        chosen_preset = presets[0]
        for pre in presets:
            for nm in bg_names:
                sess.send(nm, "bgstop", pause_s=0.015)
            time.sleep(0.15)
            configure_and_verify_radios(sess, proto_pairs, channel, pre["proto_dbm"], 0)
            configure_and_verify_radios(sess, bg_pairs, channel, pre["bg_dbm"], 0)
            for nm in bg_names:
                sess.send(nm, f"bgstart {pre['blen']} {pre['intra_ms']} {pre['inter_ms']}", pause_s=0.02)
            time.sleep(0.25)

            sess.clear_buffer()
            sample_senders = [0, 5, 10, 15]
            for s_idx in sample_senders:
                sess.send(proto_names[s_idx], "probe 910 25 16", pause_s=0.01)
                time.sleep(0.48)
            time.sleep(0.30)

            rx_rows = parse_tagged_lines(sess.snapshot_lines(), "RX")
            pair_cnt: dict[tuple[int, int], int] = defaultdict(int)
            for _, rnm, flds in rx_rows:
                if len(flds) >= 6 and int(flds[0]) == 910 and rnm in name_to_idx:
                    pair_cnt[(int(flds[3]) - 1, name_to_idx[rnm])] += 1
            probs = [pair_cnt[(s, r)] / 25.0 for s in sample_senders for r in range(n_nodes) if r != s]
            n_elig = sum(1 for p in probs if p > 0.02)
            n_inter = sum(1 for p in probs if 0.12 <= p <= 0.78)
            n_weak = sum(1 for p in probs if 0.03 <= p <= 0.22)
            n_sat = sum(1 for p in probs if p > 0.92)
            mean_p = float(np.mean(probs))
            # Prefer abundant transitional links [0.12, 0.78] + eligible neighbors with low saturation
            score = 3.2 * n_inter + 1.0 * n_weak + 0.6 * n_elig - 1.2 * n_sat - 12.0 * abs(mean_p - 0.40)
            print(
                f"  [Exp B2 Topo {topo_idx}] Preset {pre['name']:18s}: "
                f"mean_P={mean_p:.3f}, elig={n_elig}/60, inter[0.12,0.78]={n_inter}, weak={n_weak}, sat={n_sat}",
                flush=True,
            )
            if score > best_score:
                best_score = score
                chosen_preset = pre

        for nm in bg_names:
            sess.send(nm, "bgstop", pause_s=0.015)
        time.sleep(0.25)

        print(f"  [Exp B2 Topo {topo_idx}] Selected regime: {chosen_preset}", flush=True)
        configure_and_verify_radios(sess, proto_pairs, channel, chosen_preset["proto_dbm"], 0)
        configure_and_verify_radios(sess, bg_pairs, channel, chosen_preset["bg_dbm"], 0)

        # 2. Idle baseline hardware power measurement (15 s completely silent; OML already active!)
        print(f"  [Exp B2 Topo {topo_idx}] Measuring 15s idle hardware power baseline (16 proto boards silent)...", flush=True)
        idle_t0 = time.time()
        time.sleep(15.0)
        idle_t1 = time.time()
        idle_window = (idle_t0, idle_t1)

        # Start physical co-channel burst traffic identically for calibration AND all held-out runs!
        for nm in bg_names:
            sess.send(
                nm,
                f"bgstart {chosen_preset['blen']} {chosen_preset['intra_ms']} {chosen_preset['inter_ms']}",
                pause_s=0.02,
            )
        time.sleep(0.4)

        # 3. Independent Calibration Phase: 80 physical probes per board under active burst interference
        n_probes = 80
        print(
            f"  [Exp B2 Topo {topo_idx}] Independent calibration under active physical burst traffic "
            f"({n_nodes}x{n_probes} probes)...",
            flush=True,
        )
        sess.clear_buffer()
        for s_idx, nm in enumerate(proto_names):
            sess.send(nm, f"probe 955 {n_probes} 16", pause_s=0.01)
            time.sleep(n_probes * 0.016 + 0.14)
        time.sleep(0.5)

        rx_cal = parse_tagged_lines(sess.snapshot_lines(), "RX")
        cal_cnt = np.zeros((n_nodes, n_nodes), dtype=np.int64)
        for _, rnm, flds in rx_cal:
            if len(flds) >= 10 and int(flds[0]) == 955 and rnm in name_to_idx:
                s_i = int(flds[3]) - 1
                r_i = name_to_idx[rnm]
                if 0 <= s_i < n_nodes and s_i != r_i:
                    cal_cnt[s_i, r_i] += 1

        P_hat = np.clip(cal_cnt / float(n_probes), 0.0, 1.0)
        np.fill_diagonal(P_hat, 0.0)
        pos_links = P_hat[P_hat > 0.02]
        inter_links = P_hat[(P_hat >= 0.10) & (P_hat <= 0.85)]
        pred_adv, _, _ = predicted_policy_advantage_over_srr(P_hat, budget)
        print(
            f"  [Exp B2 Topo {topo_idx}] Calibrated P_hat under burst load: {pos_links.size}/240 active, "
            f"{inter_links.size} intermediate [0.10,0.85], mean_active={pos_links.mean() if pos_links.size else 0:.3f}, "
            f"pred(curv-srr)={pred_adv:+.3f}",
            flush=True,
        )

        # 4. Freeze schedules & SHA-256 predictions strictly from P_hat BEFORE held-out runs!
        policies = ["persistent", "uniform_random", "round_robin", "strength_round_robin", "curvature_guided"]
        valid_sources = [i for i in range(n_nodes) if int(np.sum(P_hat[i] > 0.02)) >= 6]
        if len(valid_sources) < 6:
            valid_sources = sorted(range(n_nodes), key=lambda i: -int(np.sum(P_hat[i] > 0.02)))[:10]
        rng_src = np.random.default_rng(2026800 + topo_idx)
        sources = [int(valid_sources[i % len(valid_sources)]) for i in range(n_msgs)]
        rng_src.shuffle(sources)

        frozen_scheds: dict[str, list[list[int]]] = {}
        for p_idx, pol in enumerate(policies):
            rng_p = np.random.default_rng(2027100 + 31 * topo_idx + p_idx)
            s_list = []
            preds = []
            for src in sources:
                sc = build_exp_b_schedule(pol, P_hat[src], budget, rng_p)
                s_list.append(sc)
                cm: dict[int, int] = defaultdict(int)
                for dst in sc:
                    cm[dst] += 1
                preds.append(sum(1.0 - ((1.0 - float(P_hat[src, dst])) ** c) for dst, c in cm.items()))
            frozen_scheds[pol] = s_list
            frozen_preds_by_pol[pol] = float(np.mean(preds))

        lock_payload = {
            "experiment": "expB2_transitional_burst_interference",
            "topology_idx": topo_idx,
            "iotlab_exp_id": exp_id,
            "proto_nodes": proto_names,
            "bg_nodes": bg_names,
            "preset": chosen_preset,
            "sources": sources,
            "budget": budget,
            "schedules": frozen_scheds,
            "predicted_unique_per_msg": frozen_preds_by_pol,
        }
        lock_sha256 = canonical_sha256(lock_payload)
        (out_dir / f"hw_exp_b2_topo{topo_idx}_frozen_lock.json").write_text(
            json.dumps({"payload_sha256": lock_sha256, "payload": lock_payload}, indent=2) + "\n",
            encoding="utf-8",
        )
        print(
            f"  [Exp B2 Topo {topo_idx}] Frozen predictions (SHA-256 {lock_sha256[:12]}): "
            + ", ".join(f"{p[:4]}={frozen_preds_by_pol[p]:.3f}" for p in policies),
            flush=True,
        )

        # 5. Live interleaved held-out runs under active physical burst interference
        pol_codes = {
            "persistent": 3,
            "uniform_random": 4,
            "round_robin": 5,
            "strength_round_robin": 7,
            "curvature_guided": 6,
        }
        rng_ord = random.Random(2027300 + topo_idx)
        run_counter = 200
        gap_ms = 18
        slot_s = budget * (gap_ms / 1000.0) + 0.085

        for blk in range(n_blocks):
            order = list(policies)
            rng_ord.shuffle(order)
            for pol in order:
                run_counter += 1
                pcode = pol_codes[pol]
                sess.clear_buffer()
                t_start = time.time()

                for m_idx, (src, dst_list) in enumerate(zip(sources, frozen_scheds[pol])):
                    msg_t0 = time.time()
                    dst_args = " ".join(str(d + 1) for d in dst_list)
                    sess.send(proto_names[src], f"txlist {run_counter} {m_idx} {pcode} {gap_ms} {dst_args}", pause_s=0.0)
                    rem = slot_s - (time.time() - msg_t0)
                    if rem > 0.0:
                        time.sleep(rem)

                time.sleep(0.25)
                t_end = time.time()

                lines = sess.snapshot_lines()
                rx_rows = parse_tagged_lines(lines, "RX")
                txl_rows = parse_tagged_lines(lines, "TXLIST_DONE")

                reached_by_msg: dict[int, set[int]] = defaultdict(set)
                rx_seqs_by_msg_dst: dict[tuple[int, int], list[int]] = defaultdict(list)
                rssis = []
                for _, rnm, flds in rx_rows:
                    if len(flds) >= 10 and int(flds[0]) == run_counter and rnm in name_to_idx:
                        m_i = int(flds[2])
                        r_i = name_to_idx[rnm]
                        if 0 <= m_i < n_msgs and r_i != sources[m_i]:
                            reached_by_msg[m_i].add(r_i)
                            rx_seqs_by_msg_dst[(m_i, r_i)].append(int(flds[6]))
                            rssis.append(int(flds[8]))

                # Record exact per-attempt stream for Block 0 & Block 1 (for failure retention & burst correlation!)
                if blk in (0, 1):
                    for m_idx, (src, dst_list) in enumerate(zip(sources, frozen_scheds[pol])):
                        seen_cnt: dict[int, int] = defaultdict(int)
                        for a_idx, dst in enumerate(dst_list):
                            seen_cnt[dst] += 1
                            n_rx = len(rx_seqs_by_msg_dst[(m_idx, dst)])
                            attempt_rows.append({
                                "platform": "fit_iotlab_grenoble_m3_burst",
                                "iotlab_exp_id": exp_id,
                                "topology_idx": topo_idx,
                                "block_idx": blk,
                                "policy": pol,
                                "msg_id": m_idx,
                                "attempt_idx": a_idx,
                                "source_id": src,
                                "target_id": dst,
                                "delivered": seen_cnt[dst] <= n_rx,
                                "calibrated_p": float(P_hat[src, dst]),
                            })

                sent_tot = sum(int(f[4]) for _, _, f in txl_rows if len(f) >= 8 and int(f[0]) == run_counter)
                l2_ok_tot = sum(int(f[6]) for _, _, f in txl_rows if len(f) >= 8 and int(f[0]) == run_counter)
                l2_fail_tot = sum(int(f[7]) for _, _, f in txl_rows if len(f) >= 8 and int(f[0]) == run_counter)

                uniq_per_msg = [len(reached_by_msg[m_i]) for m_i in range(n_msgs)]
                uniq_total = int(sum(uniq_per_msg))
                trials_rows.append({
                    "execution_mode": "live_fit_iotlab_grenoble_m3_burst",
                    "iotlab_exp_id": exp_id,
                    "topology_idx": topo_idx,
                    "block_idx": blk,
                    "policy": pol,
                    "proto_tx_dbm": chosen_preset["proto_dbm"],
                    "bg_preset": chosen_preset["name"],
                    "offered_transmissions": n_msgs * budget,
                    "sent_confirmed": sent_tot,
                    "l2_ack_success": l2_ok_tot,
                    "l2_ack_failed": l2_fail_tot,
                    "unique_deliveries_total": uniq_total,
                    "unique_deliveries_per_msg": float(np.mean(uniq_per_msg)),
                    "predicted_unique_per_msg": frozen_preds_by_pol[pol],
                    "prediction_error_unique": float(np.mean(uniq_per_msg)) - frozen_preds_by_pol[pol],
                    "physical_reach_fraction": float(np.mean(uniq_per_msg)) / float(n_nodes - 1),
                    "mean_rssi_dbm": float(np.mean(rssis)) if rssis else float("nan"),
                    "t_start_unix": t_start,
                    "t_end_unix": t_end,
                })
            print(
                f"  [Exp B2 Topo {topo_idx} Blk {blk+1}/{n_blocks}] "
                + ", ".join(
                    f"{r['policy'][:4]}={r['unique_deliveries_per_msg']:.2f}"
                    for r in trials_rows[-len(policies):]
                ),
                flush=True,
            )

        for nm in bg_names:
            sess.send(nm, "bgstop", pause_s=0.015)
        time.sleep(0.2)
        sess.close()
    finally:
        subprocess.run(["iotlab-experiment", "stop", "-i", str(exp_id)], check=False)

    proto_names = [n["name"] for n in proto_nodes]
    cons_dir = Path.home() / ".iot-lab" / str(exp_id) / "consumption"
    wait_for_oml_flush(cons_dir, len(proto_nodes))

    idle_e = integrate_deployment_energy(cons_dir, proto_names, idle_window[0], idle_window[1])
    idle_power_w = idle_e["mean_total_power_w"]
    n_oml_idle = idle_e["n_nodes_monitored"]
    print(
        f"  [Exp B2 Topo {topo_idx}] Measured {n_oml_idle}-node proto idle = {idle_power_w:.4f} W "
        f"({idle_power_w/max(1, n_oml_idle)*1000:.2f} mW/node)",
        flush=True,
    )

    for row in trials_rows:
        e_info = integrate_deployment_energy(cons_dir, proto_names, row["t_start_unix"], row["t_end_unix"])
        e_tot = e_info["energy_total_j"]
        row["energy_total_j"] = e_tot
        row["mean_power_w"] = e_info["mean_total_power_w"]
        row["deliveries_per_joule"] = row["unique_deliveries_total"] / max(e_tot, 1e-6)
        row["oml_nodes_monitored"] = e_info["n_nodes_monitored"]

    return {
        "topology_idx": topo_idx,
        "iotlab_exp_id": exp_id,
        "preset": chosen_preset,
        "proto_nodes": proto_nodes,
        "bg_nodes": bg_nodes,
        "P_hat": P_hat.tolist(),
        "oml_nodes_monitored_idle": n_oml_idle,
        "idle_power_w_total": idle_power_w,
        "idle_power_mw_per_node": idle_power_w / max(1, n_oml_idle) * 1000.0,
        "prediction_lock_sha256": lock_sha256,
        "trials": trials_rows,
        "attempt_sample": attempt_rows,
    }


# =============================================================================
# FOLLOW-UP 2 (Exp B3): Live physical 2-hop multi-hop forwarding across ~30 m corridors
# =============================================================================
def select_b3_corridors(free: list[dict[str, Any]], n_topos: int = 3, n_reserve: int = 20) -> list[list[dict[str, Any]]]:
    """Select ``n_topos`` disjoint ~30 m Grenoble corridors so end nodes require physical 2-hop relaying."""
    corridor_specs = [
        (0.0, 5.0, 0.0, 31.0),     # South corridor west half (31 m)
        (0.0, 5.0, 31.5, 62.5),    # South corridor east half (31 m)
        (24.0, 28.0, 2.0, 33.0),   # North corridor west half (31 m)
        (24.0, 28.0, 33.5, 62.5),  # North corridor east half (29 m)
    ]
    topos: list[list[dict[str, Any]]] = []
    used: set[int] = set()
    for y_lo, y_hi, x_lo, x_hi in corridor_specs:
        if len(topos) >= n_topos:
            break
        cand = [
            n for n in free
            if n["nid"] not in used and y_lo <= n["y"] <= y_hi and x_lo <= n["x"] <= x_hi
        ]
        cand.sort(key=lambda d: (d["x"], d["z"], d["y"]))
        if len(cand) >= n_reserve:
            idxs = np.linspace(0, len(cand) - 1, n_reserve, dtype=int)
            chosen = [cand[i] for i in idxs]
            for c in chosen:
                used.add(c["nid"])
            topos.append(chosen)
    if len(topos) < n_topos:
        raise RuntimeError(f"Only found {len(topos)} disjoint 30 m corridors with >= {n_reserve} free nodes")
    return topos


def exact_twohop_expected_reach(src: int, counts: dict[int, int], P_hat: np.ndarray, k_fwd: int = 2) -> float:
    """Exact independent-channel two-hop expected unique reach (excluding source)."""
    n = P_hat.shape[0]
    q1 = np.zeros(n, dtype=np.float64)
    for r, c in counts.items():
        if c > 0 and r != src:
            q1[r] = 1.0 - ((1.0 - float(P_hat[src, r])) ** c)
    # Hop-2 forwarding success probability when relay r broadcasts k_fwd times
    q2 = 1.0 - ((1.0 - P_hat) ** k_fwd)
    np.fill_diagonal(q2, 0.0)

    total = 0.0
    for u in range(n):
        if u == src:
            continue
        p_miss = 1.0 - q1[u]
        for r in range(n):
            if r != src and r != u and q1[r] > 0.0 and q2[r, u] > 0.0:
                p_miss *= (1.0 - q1[r] * q2[r, u])
        total += 1.0 - p_miss
    return float(total)


def build_exp_b3_schedule(
    policy: str,
    src: int,
    P_hat: np.ndarray,
    budget: int,
    k_fwd: int,
    rng: np.random.Generator,
) -> list[int]:
    p_row = P_hat[src]
    eligible = [int(j) for j in np.where(p_row > 0.02)[0] if j != src]
    if not eligible:
        eligible = [j for j in range(P_hat.shape[0]) if j != src][:4]

    if policy in ("persistent", "uniform_random", "round_robin"):
        return build_exp_b_schedule(policy, p_row, budget, rng)
    if policy == "curvature_1hop":
        # Myopic 1-hop curvature baseline (breaks exact P_hat ties randomly so corridor index order does not bias it)
        counts: dict[int, int] = {j: 0 for j in eligible}
        tie_order = {j: float(rng.random()) for j in eligible}
        sched: list[int] = []
        for _ in range(budget):
            best_j = max(
                eligible,
                key=lambda j: (float(p_row[j]) * ((1.0 - float(p_row[j])) ** counts[j]), tie_order[j]),
            )
            sched.append(best_j)
            counts[best_j] += 1
        return sched
    if policy == "curvature_2hop":
        counts: dict[int, int] = {j: 0 for j in eligible}
        sched: list[int] = []
        cur_val = 0.0
        for _ in range(budget):
            best_j = eligible[0]
            best_gain = -1.0
            for j in eligible:
                counts[j] += 1
                val = exact_twohop_expected_reach(src, counts, P_hat, k_fwd=k_fwd)
                counts[j] -= 1
                gain = val - cur_val
                if gain > best_gain + 1e-12:
                    best_gain = gain
                    best_j = j
            sched.append(best_j)
            counts[best_j] += 1
            cur_val += max(0.0, best_gain)
        return sched
    raise ValueError(policy)


def run_live_exp_b3_topology(
    topo_idx: int,
    reserved_nodes: list[dict[str, Any]],
    out_dir: Path,
    *,
    channel: int = 26,
    n_blocks: int = 6,
    n_msgs: int = 16,
    budget: int = 3,
    k_fwd: int = 2,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    res_ids = [n["nid"] for n in reserved_nodes]
    exp_id = submit_specific_nodes(f"curvature_live_expB3_t{topo_idx}", 22, res_ids)

    trials_rows: list[dict[str, Any]] = []
    idle_window = (0.0, 0.0)
    nodes: list[dict[str, Any]] = []
    chosen_tx_dbm = -12
    P_hat = np.zeros((16, 16), dtype=np.float64)
    lock_sha256 = ""
    frozen_preds_by_pol: dict[str, float] = {}

    try:
        sess = SerialSession(exp_id)
        time.sleep(3.5)

        pairs0 = [(n["name"], idx + 1) for idx, n in enumerate(reserved_nodes)]
        confirmed = configure_and_verify_radios(sess, pairs0, channel, -12, 0)
        healthy = [n for n in reserved_nodes if n["name"] in confirmed]
        print(f"  [Exp B3 Topo {topo_idx}] Verified responsive M3 boards: {len(healthy)}/{len(reserved_nodes)}", flush=True)
        if len(healthy) < 16:
            raise RuntimeError(f"Only {len(healthy)} healthy boards (need 16)")
        nodes = healthy[:16]
        n_nodes = len(nodes)
        node_names = [n["name"] for n in nodes]
        name_to_idx = {nm: idx for idx, nm in enumerate(node_names)}
        active_pairs = [(nm, idx + 1) for idx, nm in enumerate(node_names)]

        # Disable relaying during power sweep and calibration!
        for nm in node_names:
            sess.send(nm, "relaymode 0", pause_s=0.015)
        time.sleep(0.3)

        # 1. Power sweep (-17, -12, -9, -5 dBm) selecting genuine multi-hop range (end nodes reach 25-55% on hop 1!)
        best_score = -1e9
        for cand_dbm in (-17, -12, -9, -5):
            configure_and_verify_radios(sess, active_pairs, channel, cand_dbm, 0)
            sess.clear_buffer()
            end_senders = [0, 1, 14, 15]
            for s_idx in end_senders:
                sess.send(node_names[s_idx], "probe 920 20 15", pause_s=0.01)
                time.sleep(0.40)
            time.sleep(0.30)
            rx_rows = parse_tagged_lines(sess.snapshot_lines(), "RX")
            pair_cnt: dict[tuple[int, int], int] = defaultdict(int)
            for _, rnm, flds in rx_rows:
                if len(flds) >= 6 and int(flds[0]) == 920 and rnm in name_to_idx:
                    pair_cnt[(int(flds[3]) - 1, name_to_idx[rnm])] += 1
            # For each end sender, count hop-1 neighbors vs unreachable (potential 2-hop) nodes
            deg_list = [sum(1 for r in range(n_nodes) if r != s and pair_cnt[(s, r)] >= 1) for s in end_senders]
            mean_deg = float(np.mean(deg_list))
            # Sweet spot for 2-hop topology: end nodes reach ~6-9 nodes directly on hop 1, leaving 6-9 nodes for hop 2!
            score = -abs(mean_deg - 7.5) - (5.0 if mean_deg < 3.0 or mean_deg > 12.5 else 0.0)
            print(
                f"  [Exp B3 Topo {topo_idx}] 2-hop sweep {cand_dbm:+3d} dBm: end-node hop1 degrees={deg_list} (mean={mean_deg:.1f}/15)",
                flush=True,
            )
            if score > best_score:
                best_score = score
                chosen_tx_dbm = cand_dbm

        print(f"  [Exp B3 Topo {topo_idx}] Selected physical TX power = {chosen_tx_dbm} dBm for 2-hop corridor", flush=True)
        configure_and_verify_radios(sess, active_pairs, channel, chosen_tx_dbm, 0)

        # 2. Independent full 16x16 directed link calibration (60 probes per node)
        n_probes = 60
        print(f"  [Exp B3 Topo {topo_idx}] Full 16x16 link calibration ({n_nodes}x{n_probes} probes)...", flush=True)
        sess.clear_buffer()
        for s_idx, nm in enumerate(node_names):
            sess.send(nm, f"probe 960 {n_probes} 15", pause_s=0.01)
            time.sleep(n_probes * 0.015 + 0.14)
        time.sleep(0.5)

        rx_cal = parse_tagged_lines(sess.snapshot_lines(), "RX")
        cal_cnt = np.zeros((n_nodes, n_nodes), dtype=np.int64)
        for _, rnm, flds in rx_cal:
            if len(flds) >= 10 and int(flds[0]) == 960 and rnm in name_to_idx:
                s_i = int(flds[3]) - 1
                r_i = name_to_idx[rnm]
                if 0 <= s_i < n_nodes and s_i != r_i:
                    cal_cnt[s_i, r_i] += 1
        P_hat = np.clip(cal_cnt / float(n_probes), 0.0, 1.0)
        np.fill_diagonal(P_hat, 0.0)

        # Pick sources with the strongest genuine 2-hop opportunity (direct deg >= 4 AND >= 3 non-1-hop reachable via 2 hops!)
        twohop_scores = []
        for s in range(n_nodes):
            h1_set = {j for j in range(n_nodes) if j != s and P_hat[s, j] > 0.02}
            h2_only = {
                u for u in range(n_nodes)
                if u != s and u not in h1_set and any(P_hat[r, u] > 0.10 for r in h1_set)
            }
            twohop_scores.append((len(h2_only), len(h1_set), s))
        twohop_scores.sort(key=lambda t: (-t[0], -abs(t[1] - 7)))
        valid_sources = [s for h2n, h1n, s in twohop_scores if h1n >= 3 and h2n >= 2][:8]
        if len(valid_sources) < 4:
            valid_sources = [s for _, _, s in twohop_scores[:8]]
        print(
            f"  [Exp B3 Topo {topo_idx}] Selected multi-hop sources={valid_sources} "
            f"(top (h2_only, h1_deg)={twohop_scores[:4]})",
            flush=True,
        )

        # 3. Idle baseline hardware power measurement (15 s silent)
        print(f"  [Exp B3 Topo {topo_idx}] Measuring 15s idle hardware power baseline...", flush=True)
        idle_t0 = time.time()
        time.sleep(15.0)
        idle_t1 = time.time()
        idle_window = (idle_t0, idle_t1)

        # 4. Freeze schedules & exact analytical 2-hop reach predictions BEFORE held-out runs!
        policies = ["persistent", "uniform_random", "round_robin", "curvature_1hop", "curvature_2hop"]
        rng_src = np.random.default_rng(2028000 + topo_idx)
        sources = [int(valid_sources[i % len(valid_sources)]) for i in range(n_msgs)]
        rng_src.shuffle(sources)

        frozen_scheds: dict[str, list[list[int]]] = {}
        for p_idx, pol in enumerate(policies):
            rng_p = np.random.default_rng(2028400 + 31 * topo_idx + p_idx)
            s_list = []
            preds = []
            for src in sources:
                sc = build_exp_b3_schedule(pol, src, P_hat, budget, k_fwd, rng_p)
                s_list.append(sc)
                cm: dict[int, int] = defaultdict(int)
                for dst in sc:
                    cm[dst] += 1
                preds.append(exact_twohop_expected_reach(src, cm, P_hat, k_fwd=k_fwd))
            frozen_scheds[pol] = s_list
            frozen_preds_by_pol[pol] = float(np.mean(preds))

        lock_payload = {
            "experiment": "expB3_physical_2hop_forwarding",
            "topology_idx": topo_idx,
            "iotlab_exp_id": exp_id,
            "nodes": node_names,
            "tx_power_dbm": chosen_tx_dbm,
            "sources": sources,
            "budget_hop1": budget,
            "relay_nfwd": k_fwd,
            "schedules": frozen_scheds,
            "predicted_twohop_unique_per_msg": frozen_preds_by_pol,
        }
        lock_sha256 = canonical_sha256(lock_payload)
        (out_dir / f"hw_exp_b3_topo{topo_idx}_frozen_lock.json").write_text(
            json.dumps({"payload_sha256": lock_sha256, "payload": lock_payload}, indent=2) + "\n",
            encoding="utf-8",
        )
        print(
            f"  [Exp B3 Topo {topo_idx}] Frozen 2-hop predictions (SHA-256 {lock_sha256[:12]}): "
            + ", ".join(f"{p}={frozen_preds_by_pol[p]:.2f}" for p in policies),
            flush=True,
        )

        # 5. Enable hardware 2-hop relay forwarding with clean hop-1 guard (80 ms) + non-overlapping 22 ms TDMA slots!
        for nm in node_names:
            sess.send(nm, f"relaymode 1 {k_fwd} 8 22 80", pause_s=0.02)
        time.sleep(0.5)

        pol_codes = {
            "persistent": 10,
            "uniform_random": 11,
            "round_robin": 12,
            "curvature_1hop": 13,
            "curvature_2hop": 14,
        }
        rng_ord = random.Random(2028800 + topo_idx)
        run_counter = 300
        # Hop-1 (3*18=54ms) < 80ms guard; max relay slot = 80 + 15*22 + 16 = 426ms -> 520ms clean per-msg slot!
        slot_s = 0.520

        for blk in range(n_blocks):
            order = list(policies)
            rng_ord.shuffle(order)
            for pol in order:
                run_counter += 1
                pcode = pol_codes[pol]
                sess.clear_buffer()
                t_start = time.time()

                for m_idx, (src, dst_list) in enumerate(zip(sources, frozen_scheds[pol])):
                    msg_t0 = time.time()
                    dst_args = " ".join(str(d + 1) for d in dst_list)
                    sess.send(node_names[src], f"txlist {run_counter} {m_idx} {pcode} 18 {dst_args}", pause_s=0.0)
                    rem = slot_s - (time.time() - msg_t0)
                    if rem > 0.0:
                        time.sleep(rem)

                time.sleep(0.35)
                t_end = time.time()

                lines = sess.snapshot_lines()
                rx_rows = parse_tagged_lines(lines, "RX")
                txl_rows = parse_tagged_lines(lines, "TXLIST_DONE")

                hop1_by_msg: dict[int, set[int]] = defaultdict(set)
                total_by_msg: dict[int, set[int]] = defaultdict(set)
                hop2_only_by_msg: dict[int, set[int]] = defaultdict(set)
                n_hop2_rx = 0
                for _, rnm, flds in rx_rows:
                    if len(flds) >= 10 and rnm in name_to_idx:
                        try:
                            if int(flds[0]) != run_counter:
                                continue
                            m_i = int(flds[2])
                            hop = int(flds[7])
                        except ValueError:
                            continue
                        r_i = name_to_idx[rnm]
                        if 0 <= m_i < n_msgs and r_i != sources[m_i]:
                            total_by_msg[m_i].add(r_i)
                            if hop == 1:
                                hop1_by_msg[m_i].add(r_i)
                            elif hop == 2:
                                n_hop2_rx += 1
                for m_i in range(n_msgs):
                    hop2_only_by_msg[m_i] = total_by_msg[m_i] - hop1_by_msg[m_i]

                sent_tot = 0
                for _, _, f in txl_rows:
                    if len(f) >= 8:
                        try:
                            if int(f[0]) == run_counter:
                                sent_tot += int(f[4])
                        except ValueError:
                            continue
                tot_per_msg = [len(total_by_msg[m_i]) for m_i in range(n_msgs)]
                h1_per_msg = [len(hop1_by_msg[m_i]) for m_i in range(n_msgs)]
                h2_only_per_msg = [len(hop2_only_by_msg[m_i]) for m_i in range(n_msgs)]
                uniq_total = int(sum(tot_per_msg))

                trials_rows.append({
                    "execution_mode": "live_fit_iotlab_grenoble_m3_2hop",
                    "iotlab_exp_id": exp_id,
                    "topology_idx": topo_idx,
                    "block_idx": blk,
                    "policy": pol,
                    "tx_power_dbm": chosen_tx_dbm,
                    "offered_hop1_tx": n_msgs * budget,
                    "sent_hop1_confirmed": sent_tot,
                    "hop1_unique_per_msg": float(np.mean(h1_per_msg)),
                    "hop2_only_unique_per_msg": float(np.mean(h2_only_per_msg)),
                    "total_unique_per_msg": float(np.mean(tot_per_msg)),
                    "total_unique_deliveries": uniq_total,
                    "predicted_twohop_unique_per_msg": frozen_preds_by_pol[pol],
                    "prediction_error_unique": float(np.mean(tot_per_msg)) - frozen_preds_by_pol[pol],
                    "n_hop2_rx_frames": n_hop2_rx,
                    "t_start_unix": t_start,
                    "t_end_unix": t_end,
                })
            print(
                f"  [Exp B3 Topo {topo_idx} Blk {blk+1}/{n_blocks}] "
                + ", ".join(
                    f"{r['policy'][:4] + r['policy'][-2:]}={r['total_unique_per_msg']:.2f}(h2+{r['hop2_only_unique_per_msg']:.2f})"
                    for r in trials_rows[-len(policies):]
                ),
                flush=True,
            )

        for nm in node_names:
            sess.send(nm, "relaymode 0", pause_s=0.015)
        sess.close()
    finally:
        subprocess.run(["iotlab-experiment", "stop", "-i", str(exp_id)], check=False)

    node_names = [n["name"] for n in nodes]
    cons_dir = Path.home() / ".iot-lab" / str(exp_id) / "consumption"
    wait_for_oml_flush(cons_dir, len(nodes))

    idle_e = integrate_deployment_energy(cons_dir, node_names, idle_window[0], idle_window[1])
    idle_power_w = idle_e["mean_total_power_w"]
    n_oml_idle = idle_e["n_nodes_monitored"]
    print(
        f"  [Exp B3 Topo {topo_idx}] Measured {n_oml_idle}-node idle = {idle_power_w:.4f} W "
        f"({idle_power_w/max(1, n_oml_idle)*1000:.2f} mW/node)",
        flush=True,
    )

    for row in trials_rows:
        e_info = integrate_deployment_energy(cons_dir, node_names, row["t_start_unix"], row["t_end_unix"])
        e_tot = e_info["energy_total_j"]
        row["energy_total_j"] = e_tot
        row["mean_power_w"] = e_info["mean_total_power_w"]
        row["deliveries_per_joule"] = row["total_unique_deliveries"] / max(e_tot, 1e-6)
        row["oml_nodes_monitored"] = e_info["n_nodes_monitored"]

    return {
        "topology_idx": topo_idx,
        "iotlab_exp_id": exp_id,
        "tx_power_dbm": chosen_tx_dbm,
        "nodes": nodes,
        "P_hat": P_hat.tolist(),
        "oml_nodes_monitored_idle": n_oml_idle,
        "idle_power_w_total": idle_power_w,
        "idle_power_mw_per_node": idle_power_w / max(1, n_oml_idle) * 1000.0,
        "prediction_lock_sha256": lock_sha256,
        "trials": trials_rows,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Execute live FIT IoT-LAB Grenoble M3 Follow-Ups B2 & B3")
    parser.add_argument("--stage", choices=["expB2", "expB3", "both"], default="both")
    parser.add_argument("--n-topos", type=int, default=3)
    parser.add_argument("--out-dir", type=Path, default=Path.home() / "curvature_live_followups")
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    if args.stage in ("expB2", "both"):
        free = get_free_grenoble_m3()
        topos = select_b2_wings(free, n_topos=args.n_topos, n_reserve=22)
        all_rows: list[dict[str, Any]] = []
        all_attempts: list[dict[str, Any]] = []
        metas = []
        for t_idx, nodes in enumerate(topos):
            res = run_live_exp_b2_topology(t_idx, nodes, args.out_dir)
            all_rows.extend(res["trials"])
            all_attempts.extend(res["attempt_sample"])
            metas.append({k: v for k, v in res.items() if k not in ("trials", "attempt_sample")})
        csv_path = args.out_dir / "hw_exp_b2_trials.csv"
        with csv_path.open("w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=list(all_rows[0].keys()))
            w.writeheader()
            w.writerows(all_rows)
        (args.out_dir / "hw_exp_b2_meta.json").write_text(json.dumps(metas, indent=2) + "\n", encoding="utf-8")
        with (args.out_dir / "hw_exp_b2_events_sample.jsonl").open("w", encoding="utf-8") as f:
            for ev in all_attempts:
                f.write(json.dumps(ev) + "\n")
        print(f"[Exp B2] COMPLETE! {len(all_rows)} runs + {len(all_attempts)} attempts -> {csv_path}", flush=True)

    if args.stage in ("expB3", "both"):
        free = get_free_grenoble_m3()
        topos = select_b3_corridors(free, n_topos=args.n_topos, n_reserve=20)
        all_rows3: list[dict[str, Any]] = []
        metas3 = []
        for t_idx, nodes in enumerate(topos):
            res = run_live_exp_b3_topology(t_idx, nodes, args.out_dir)
            all_rows3.extend(res["trials"])
            metas3.append({k: v for k, v in res.items() if k != "trials"})
        csv_path3 = args.out_dir / "hw_exp_b3_trials.csv"
        with csv_path3.open("w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=list(all_rows3[0].keys()))
            w.writeheader()
            w.writerows(all_rows3)
        (args.out_dir / "hw_exp_b3_meta.json").write_text(json.dumps(metas3, indent=2) + "\n", encoding="utf-8")
        print(f"[Exp B3] COMPLETE! {len(all_rows3)} live 2-hop runs -> {csv_path3}", flush=True)


if __name__ == "__main__":
    main()
