"""Live FIT IoT-LAB Grenoble M3 hardware runner for Experiments A & B.

Designed to be uploaded and executed directly on ``grenoble.iot-lab.info`` so
``serial_aggregator``, ``iotlab-experiment``, and ``~/.iot-lab/EXP_ID/consumption/*.oml``
run with local loopback latency and zero SSH buffering artifacts.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import random
import subprocess
import sys
import threading
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

import numpy as np

ELF_PATH = str(Path.home() / "curvature_fw" / "bin" / "iotlab-m3" / "curvature_wireless.elf")
PROFILE_NAME = "curvature_energy"


def canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def parse_oml_window(oml_path: Path, t_start: float, t_end: float) -> tuple[float, float, int]:
    """Integrate OML v5 consumption trace (Watts) over [t_start, t_end] Unix epoch seconds."""
    ts: list[float] = []
    pw: list[float] = []
    with oml_path.open("r", encoding="utf-8") as f:
        for line in f:
            if not line or line[0].isalpha() or line[0] == "#":
                continue
            parts = line.split()
            if len(parts) >= 8 and parts[1] == "1":
                t = float(parts[3]) + float(parts[4]) * 1e-6
                if t_start <= t <= t_end:
                    ts.append(t)
                    pw.append(float(parts[5]))
    if len(ts) < 2:
        return 0.0, 0.0, len(ts)
    t_arr = np.asarray(ts, dtype=np.float64)
    p_arr = np.asarray(pw, dtype=np.float64)
    order = np.argsort(t_arr)
    t_arr, p_arr = t_arr[order], p_arr[order]
    e_j = float(np.trapezoid(p_arr, t_arr))
    dur = float(t_arr[-1] - t_arr[0])
    return e_j, dur, len(ts)


def integrate_deployment_energy(cons_dir: Path, node_names: list[str], t_start: float, t_end: float) -> dict[str, float]:
    """Sum hardware energy (J) across all active nodes over [t_start, t_end]."""
    total_e = 0.0
    n_valid = 0
    dur_win = max(t_end - t_start, 1e-6)
    for nm in node_names:
        oml = cons_dir / f"{nm.replace('-', '_')}.oml"
        if oml.exists():
            e_j, dur, cnt = parse_oml_window(oml, t_start, t_end)
            if cnt >= 2 and dur > 0.1:
                mean_p = e_j / dur
                total_e += mean_p * dur_win
                n_valid += 1
    return {
        "n_nodes_monitored": n_valid,
        "window_s": dur_win,
        "energy_total_j": total_e,
        "mean_total_power_w": total_e / dur_win,
    }


def wait_for_oml_flush(cons_dir: Path, expected_nodes: int, timeout_s: float = 60.0) -> None:
    """Wait until OML consumption files exist and finish flushing (size stable for 4 s)."""
    t0 = time.time()
    last_total = -1
    stable_ticks = 0
    while time.time() - t0 < timeout_s:
        files = list(cons_dir.glob("*.oml"))
        sizes = [f.stat().st_size for f in files]
        nonempty = sum(1 for s in sizes if s > 1024)
        tot = sum(sizes)
        if nonempty >= max(1, expected_nodes - 2) and tot > 0:
            if tot == last_total:
                stable_ticks += 1
                if stable_ticks >= 2:
                    return
            else:
                stable_ticks = 0
            last_total = tot
        time.sleep(2.0)


def get_free_grenoble_m3() -> list[dict[str, Any]]:
    raw = subprocess.check_output(
        ["iotlab-status", "--nodes", "--site", "grenoble", "--archi", "m3:at86rf231", "--state", "Alive"],
        text=True,
    )
    items = json.loads(raw)["items"]
    out = []
    for it in items:
        try:
            nid = int(it["network_address"].split(".")[0].split("-")[1])
            out.append({
                "name": f"m3-{nid}",
                "nid": nid,
                "x": float(it["x"]),
                "y": float(it["y"]),
                "z": float(it["z"]),
            })
        except Exception:
            pass
    out.sort(key=lambda d: d["nid"])
    return out


def submit_specific_nodes(name: str, duration_min: int, node_ids: list[int]) -> int:
    id_str = "+".join(str(i) for i in sorted(node_ids))
    spec = f"grenoble,m3,{id_str},{ELF_PATH},{PROFILE_NAME}"
    out = subprocess.check_output(
        ["iotlab-experiment", "submit", "-n", name, "-d", str(duration_min), "-l", spec],
        text=True,
    )
    exp_id = int(json.loads(out)["id"])
    print(f"Submitted {name}: EXP_ID={exp_id} ({len(node_ids)} M3 nodes)", flush=True)
    subprocess.run(["iotlab-experiment", "wait", "-i", str(exp_id)], check=True)
    return exp_id


class SerialSession:
    """Thread-safe wrapper around ``serial_aggregator -i EXP_ID``."""

    def __init__(self, exp_id: int) -> None:
        self.exp_id = exp_id
        self.proc = subprocess.Popen(
            ["serial_aggregator", "-i", str(exp_id)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            bufsize=1,
        )
        self._lock = threading.Lock()
        self._lines: list[str] = []
        self._thread = threading.Thread(target=self._reader, daemon=True)
        self._thread.start()
        time.sleep(3.5)

    def _reader(self) -> None:
        assert self.proc.stdout is not None
        for line in self.proc.stdout:
            s = line.strip()
            if s:
                with self._lock:
                    self._lines.append(s)

    def send(self, node_name: str, cmd: str, pause_s: float = 0.015) -> None:
        assert self.proc.stdin is not None
        self.proc.stdin.write(f"{node_name};{cmd}\n")
        self.proc.stdin.flush()
        if pause_s > 0.0:
            time.sleep(pause_s)

    def clear_buffer(self) -> None:
        with self._lock:
            self._lines.clear()

    def snapshot_lines(self) -> list[str]:
        with self._lock:
            return list(self._lines)

    def close(self) -> None:
        try:
            self.proc.terminate()
            self.proc.wait(timeout=3)
        except Exception:
            self.proc.kill()


def parse_tagged_lines(lines: list[str], tag: str) -> list[tuple[float, str, list[str]]]:
    """Parse ``<unix_ts>;<node_name>;[> ]<TAG>,<csv...>`` robustly even with RIOT shell prompt."""
    out = []
    marker = f"{tag},"
    for line in lines:
        idx = line.find(marker)
        if idx < 0:
            continue
        head = line[:idx]
        parts_h = head.split(";")
        if len(parts_h) < 2:
            continue
        try:
            ts = float(parts_h[0])
        except ValueError:
            continue
        node = parts_h[1].strip()
        fields = line[idx + len(marker):].split(",")
        out.append((ts, node, fields))
    return out


def configure_and_verify_radios(
    sess: SerialSession,
    node_id_pairs: list[tuple[str, int]],
    channel: int,
    tx_dbm: int,
    retrans: int,
) -> set[str]:
    """Send paced ``setradio`` commands and retry until all responsive nodes confirm ``OK radio``."""
    confirmed: set[str] = set()
    for attempt in range(3):
        pending = [(nm, lid) for nm, lid in node_id_pairs if nm not in confirmed]
        if not pending:
            break
        sess.clear_buffer()
        for nm, lid in pending:
            sess.send(nm, f"setradio {lid} {channel} {tx_dbm} {retrans}", pause_s=0.025)
        time.sleep(0.9)
        for line in sess.snapshot_lines():
            if "OK radio" in line:
                parts = line.split(";")
                if len(parts) >= 2:
                    confirmed.add(parts[1].strip())
    return confirmed


# =============================================================================
# LIVE EXPERIMENT A: Identical periodic clocks, synchronized vs random vs staggered
# =============================================================================
def run_live_experiment_a(out_dir: Path, channel: int = 26) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    free = get_free_grenoble_m3()
    # Reserve 20 colocated corridor nodes so we can verify 17 100%-responsive nodes (1 sink + 16 TX)
    corridor = [n for n in free if abs(n["y"] - 26.8) < 0.5 and 14.0 <= n["x"] <= 42.0]
    if len(corridor) < 20:
        corridor = [n for n in free if abs(n["y"] - 0.9) < 0.5]
    corridor.sort(key=lambda d: d["x"])
    reserved = corridor[:20]
    res_ids = [n["nid"] for n in reserved]

    exp_id = submit_specific_nodes("curvature_live_expA", 25, res_ids)
    trials_meta: list[dict[str, Any]] = []
    idle_window: tuple[float, float] = (0.0, 0.0)
    sink_node: dict[str, Any] = reserved[len(reserved) // 2]
    tx_nodes: list[dict[str, Any]] = []
    all_nodes: list[dict[str, Any]] = []

    try:
        sess = SerialSession(exp_id)
        # Wait briefly for all boards to finish booting & OML daemon to start recording
        time.sleep(4.0)

        # Configure all 20 reserved nodes & verify OK radio replies
        pairs = [(n["name"], idx + 1) for idx, n in enumerate(reserved)]
        confirmed = configure_and_verify_radios(sess, pairs, channel, 0, 3)
        healthy = [n for n in reserved if n["name"] in confirmed]
        print(f"[Exp A] Verified responsive M3 boards: {len(healthy)}/{len(reserved)}", flush=True)
        if len(healthy) < 17:
            raise RuntimeError(f"Only {len(healthy)} healthy nodes verified (need 17)")

        # Pick central healthy node as sink (node_id=99), then verify 10/10 RF reachability from sink!
        sink_node = healthy[len(healthy) // 2]
        cand_tx = [n for n in healthy if n["nid"] != sink_node["nid"]]
        init_pairs = [(sink_node["name"], 99)] + [(n["name"], i) for i, n in enumerate(cand_tx, start=1)]
        configure_and_verify_radios(sess, init_pairs, channel, 0, 3)

        # Send 10 broadcast RF health probes from sink so we exclude any node with a broken/marginal antenna
        sess.clear_buffer()
        sess.send(sink_node["name"], "probe 999 10 25", pause_s=0.01)
        time.sleep(0.75)
        rx_health = parse_tagged_lines(sess.snapshot_lines(), "RX")
        rx_cnt_by_node: dict[str, int] = defaultdict(int)
        for _, rnm, flds in rx_health:
            if len(flds) >= 6 and int(flds[0]) == 999:
                rx_cnt_by_node[rnm] += 1
        rf_good = [n for n in cand_tx if rx_cnt_by_node[n["name"]] >= 9]
        print(
            f"[Exp A] RF-verified transmitters (>=9/10 probes from {sink_node['name']}): "
            f"{len(rf_good)}/{len(cand_tx)}",
            flush=True,
        )
        if len(rf_good) < 16:
            # Fallback to sorting by highest reception count if < 16 hit >=9/10
            rf_good = sorted(cand_tx, key=lambda n: -rx_cnt_by_node[n["name"]])
        tx_nodes = rf_good[:16]
        all_nodes = [sink_node] + tx_nodes

        # Re-assign clean logical IDs (sink=99, tx=1..16) and verify
        final_pairs = [(sink_node["name"], 99)] + [(n["name"], i) for i, n in enumerate(tx_nodes, start=1)]
        confirmed2 = configure_and_verify_radios(sess, final_pairs, channel, 0, 3)
        print(f"[Exp A] Final logical ID verification: {len(confirmed2)}/{len(final_pairs)} nodes ready", flush=True)

        # Ensure OML monitoring stream is active (~15 s after Running), then record 15 s idle baseline
        time.sleep(8.0)
        print("[Exp A] Measuring 15s idle hardware power baseline (all 17 active boards silent)...", flush=True)
        idle_t0 = time.time()
        time.sleep(15.0)
        idle_t1 = time.time()
        idle_window = (idle_t0, idle_t1)

        # Grid: n_tx in {4, 8, 16}, period_ms in {50, 100, 250}, 3 conditions, 4 interleaved reps = 108 trials
        rng = random.Random(20261211)
        trial_duration_s = 5.0
        cond_map = {"synchronized": 0, "random_phase": 1, "staggered": 2}
        trial_seq = 0

        for rep in range(4):
            for n_tx in (4, 8, 16):
                for period_ms in (50, 100, 250):
                    conds = ["synchronized", "random_phase", "staggered"]
                    rng.shuffle(conds)
                    n_pkts = max(16, int(round((trial_duration_s * 1000.0) / period_ms)))
                    active_tx = tx_nodes[:n_tx]
                    active_names = {n["name"] for n in active_tx}

                    for cond in conds:
                        trial_seq += 1
                        pol_id = cond_map[cond]
                        sess.clear_buffer()
                        sess.send(sink_node["name"], "stats reset", pause_s=0.04)

                        # Arm all active transmitters & wait for ARMED confirmation from every node!
                        cmd_by_node: dict[str, str] = {}
                        for i, n in enumerate(active_tx):
                            if cond == "synchronized":
                                ph = 0
                            elif cond == "staggered":
                                ph = int(round((i * period_ms) / n_tx))
                            else:
                                ph = rng.randint(0, max(0, period_ms - 1))
                            cmd = f"waitsched {trial_seq} {pol_id} {period_ms} {ph} {n_pkts} 99"
                            cmd_by_node[n["name"]] = cmd
                            sess.send(n["name"], cmd, pause_s=0.015)

                        # Wait up to 1.0 s for all n_tx ARMED confirmations (retrying any straggler once)
                        arm_deadline = time.time() + 1.0
                        retried_arm = False
                        armed_set: set[str] = set()
                        while time.time() < arm_deadline:
                            armed_rows = parse_tagged_lines(sess.snapshot_lines(), "ARMED")
                            armed_set = {
                                nm for _, nm, flds in armed_rows
                                if len(flds) >= 2 and int(flds[0]) == trial_seq and nm in active_names
                            }
                            if len(armed_set) >= n_tx:
                                break
                            if (not retried_arm) and (time.time() > arm_deadline - 0.55):
                                for nm in active_names - armed_set:
                                    sess.send(nm, cmd_by_node[nm], pause_s=0.015)
                                retried_arm = True
                            time.sleep(0.03)

                        t_start = time.time()
                        # Broadcast 3 rapid OTA hardware SYNC beacons from sink (<0.1 ms alignment!)
                        sess.send(sink_node["name"], f"syncbeacon {trial_seq}", pause_s=0.01)

                        # Wait for exact trial duration AND until all n_tx TXSUM/TXSKIP lines arrive
                        min_end = t_start + trial_duration_s + 0.35
                        max_end = t_start + trial_duration_s + 2.40
                        done_set: set[str] = set()
                        while time.time() < max_end:
                            cur_lines = sess.snapshot_lines()
                            done_set = {
                                nm for _, nm, flds in parse_tagged_lines(cur_lines, "TXSUM")
                                if len(flds) >= 10 and int(flds[0]) == trial_seq and nm in active_names
                            }
                            done_set |= {
                                nm for _, nm, flds in parse_tagged_lines(cur_lines, "TXSKIP")
                                if len(flds) >= 2 and int(flds[0]) == trial_seq and nm in active_names
                            }
                            if time.time() >= min_end and len(done_set) >= len(armed_set):
                                break
                            time.sleep(0.05)
                        t_end = time.time()
                        # Measure energy over exact fixed active window [t_start, t_start + trial_duration_s + 0.30]
                        e_win_end = min(t_end, t_start + trial_duration_s + 0.30)

                        lines = sess.snapshot_lines()
                        rx_rows = parse_tagged_lines(lines, "RX")
                        tx_rows = parse_tagged_lines(lines, "TXSUM")

                        delivered_keys = set()
                        rssis = []
                        for _, rnode, flds in rx_rows:
                            if rnode == sink_node["name"] and len(flds) >= 10:
                                if int(flds[0]) == trial_seq:
                                    delivered_keys.add((int(flds[3]), int(flds[6])))
                                    rssis.append(int(flds[8]))

                        queued_tot = 0
                        l2_uni_tot = 0
                        l2_ok_tot = 0
                        l2_fail_tot = 0
                        active_reporting = 0
                        mean_tx_us_list = []
                        max_tx_us_list = []
                        for _, _, flds in tx_rows:
                            if len(flds) >= 10 and int(flds[0]) == trial_seq:
                                active_reporting += 1
                                queued_tot += int(flds[3])
                                l2_uni_tot += int(flds[4])
                                l2_ok_tot += int(flds[5])
                                l2_fail_tot += int(flds[6])
                                mean_tx_us_list.append(int(flds[8]))
                                max_tx_us_list.append(int(flds[9]))

                        offered = n_tx * n_pkts
                        n_deliv = len(delivered_keys)
                        row = {
                            "execution_mode": "live_fit_iotlab_grenoble_m3",
                            "iotlab_exp_id": exp_id,
                            "trial_seq": trial_seq,
                            "rep_idx": rep,
                            "n_tx": n_tx,
                            "active_tx_reporting": active_reporting,
                            "period_ms": period_ms,
                            "condition": cond,
                            "n_pkts_per_tx": n_pkts,
                            "offered_packets": offered,
                            "queued_packets": queued_tot,
                            "delivered_at_sink": n_deliv,
                            "delivery_fraction": n_deliv / max(1, offered),
                            "l2_tx_unicast": l2_uni_tot,
                            "l2_tx_success": l2_ok_tot,
                            "l2_tx_failed": l2_fail_tot,
                            "l2_ack_fraction": l2_ok_tot / max(1, l2_uni_tot),
                            "l2_fail_rate": l2_fail_tot / max(1, l2_uni_tot),
                            "mean_tx_dur_ms": float(np.mean(mean_tx_us_list)) / 1000.0 if mean_tx_us_list else float("nan"),
                            "max_tx_dur_ms": float(np.max(max_tx_us_list)) / 1000.0 if max_tx_us_list else float("nan"),
                            "mean_rssi_dbm": float(np.mean(rssis)) if rssis else float("nan"),
                            "t_start_unix": t_start,
                            "t_end_unix": e_win_end,
                        }
                        trials_meta.append(row)

                        if trial_seq % 9 == 0 or active_reporting != n_tx:
                            print(
                                f"  [Exp A {trial_seq:3d}/108] n={n_tx:2d}({active_reporting:2d}) T={period_ms:3d}ms {cond:12s}: "
                                f"deliv={n_deliv}/{offered} ({n_deliv/offered*100:5.1f}%), "
                                f"L2_ACK={l2_ok_tot}/{l2_uni_tot} ({l2_ok_tot/max(1,l2_uni_tot)*100:5.1f}%), "
                                f"L2_fail={l2_fail_tot}",
                                flush=True,
                            )

        sess.close()
    finally:
        subprocess.run(["iotlab-experiment", "stop", "-i", str(exp_id)], check=False)

    node_names = [n["name"] for n in all_nodes]
    cons_dir = Path.home() / ".iot-lab" / str(exp_id) / "consumption"
    print(f"[Exp A] Waiting for OML hardware power traces in {cons_dir}...", flush=True)
    wait_for_oml_flush(cons_dir, len(all_nodes))

    idle_e = integrate_deployment_energy(cons_dir, node_names, idle_window[0], idle_window[1])
    idle_power_w = idle_e["mean_total_power_w"]
    n_oml_idle = idle_e["n_nodes_monitored"]
    print(
        f"[Exp A] Measured {n_oml_idle}-node idle power = {idle_power_w:.4f} W "
        f"({idle_power_w/max(1, n_oml_idle)*1000:.2f} mW/node)",
        flush=True,
    )

    for row in trials_meta:
        e_info = integrate_deployment_energy(cons_dir, node_names, row["t_start_unix"], row["t_end_unix"])
        e_tot = e_info["energy_total_j"]
        e_idle_eq = idle_power_w * e_info["window_s"]
        e_inc = max(e_tot - e_idle_eq, 1e-6)
        row["energy_total_j"] = e_tot
        row["energy_idle_equiv_j"] = e_idle_eq
        row["energy_incremental_j"] = e_inc
        row["mean_power_w"] = e_info["mean_total_power_w"]
        row["deliveries_per_joule"] = row["delivered_at_sink"] / max(e_tot, 1e-6)
        row["l2_ack_per_joule"] = row["l2_tx_success"] / max(e_tot, 1e-6)
        row["oml_nodes_monitored"] = e_info["n_nodes_monitored"]

    csv_path = out_dir / "hw_exp_a_trials.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(trials_meta[0].keys()))
        w.writeheader()
        w.writerows(trials_meta)

    meta = {
        "iotlab_exp_id": exp_id,
        "site": "grenoble",
        "channel": channel,
        "sink_node": sink_node,
        "tx_nodes": tx_nodes,
        "oml_nodes_monitored_idle": n_oml_idle,
        "idle_power_w_total": idle_power_w,
        "idle_power_mw_per_node": idle_power_w / max(1, n_oml_idle) * 1000.0,
        "n_trials": len(trials_meta),
    }
    (out_dir / "hw_exp_a_meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    print(f"[Exp A] COMPLETE! Saved {len(trials_meta)} live hardware trials -> {csv_path}", flush=True)
    return meta


# =============================================================================
# LIVE EXPERIMENT B: Heterogeneous physical links, frozen curvature-guided scheduling & energy
# =============================================================================
def build_exp_b_schedule(policy: str, p_row: np.ndarray, budget: int, rng: np.random.Generator) -> list[int]:
    eligible = [int(j) for j in np.where(p_row > 0.02)[0]]
    if not eligible:
        eligible = [int(j) for j in range(len(p_row)) if p_row[j] >= 0.0][:6]
    counts = {j: 0 for j in eligible}
    sched: list[int] = []

    if policy == "persistent":
        k = min(2, len(eligible))
        subset = list(rng.choice(eligible, size=k, replace=False))
        for a in range(budget):
            j = int(subset[a % k])
            sched.append(j)
            counts[j] += 1
    elif policy == "uniform_random":
        for _ in range(budget):
            j = int(rng.choice(eligible))
            sched.append(j)
            counts[j] += 1
    elif policy == "round_robin":
        order = list(eligible)
        rng.shuffle(order)
        for a in range(budget):
            j = int(order[a % len(order)])
            sched.append(j)
            counts[j] += 1
    elif policy == "strength_round_robin":
        # Calibrated link-ranking baseline: visits eligible links in descending P_hat order
        # without using nonlinear marginal curvature to decide retries vs. weak-link exploration.
        order = sorted(eligible, key=lambda j: (-float(p_row[j]), j))
        for a in range(budget):
            j = int(order[a % len(order)])
            sched.append(j)
            counts[j] += 1
    elif policy == "curvature_guided":
        for _ in range(budget):
            best_j = max(eligible, key=lambda j: (float(p_row[j]) * ((1.0 - float(p_row[j])) ** counts[j]), -j))
            sched.append(best_j)
            counts[best_j] += 1
    else:
        raise ValueError(policy)
    return sched


def select_spatial_topologies(free: list[dict[str, Any]], n_topos: int = 4, n_reserve: int = 18) -> list[list[dict[str, Any]]]:
    """Select ``n_topos`` disjoint ~18 m corridor wings on Grenoble for rich multi-distance RF heterogeneity.

    Each wing spans ~16-20 m along one corridor so physical links span strong (~1-5 m, P~0.95),
    intermediate (~6-13 m, P in [0.10, 0.85]), and weak fringe (~14-19 m, P in [0.02, 0.15]) regimes.
    """
    wing_specs = [
        (0.0, 5.0, 0.0, 18.5),    # Wing 0: South corridor west (y ~ 0.9, x in [0, 18.5])
        (0.0, 5.0, 19.5, 39.0),   # Wing 1: South corridor center (y ~ 0.9, x in [19.5, 39])
        (0.0, 5.0, 41.0, 62.5),   # Wing 2: South corridor east (y ~ 0.9, x in [41, 62.5])
        (24.0, 28.0, 19.5, 39.5), # Wing 3: North corridor center + ceiling (y ~ 26.8, z in [0, 3.2])
        (24.0, 28.0, 41.0, 62.5), # Wing 4: North corridor east + ceiling (y ~ 26.8, z in [0, 3.2])
        (24.0, 28.0, 0.0, 19.0),  # Wing 5: North corridor west (y ~ 26.8, x in [0, 19])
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
        raise RuntimeError(f"Only found {len(topos)} disjoint corridor wings with >= {n_reserve} free nodes")
    return topos


def run_live_experiment_b_topology(
    topo_idx: int,
    reserved_nodes: list[dict[str, Any]],
    out_dir: Path,
    *,
    channel: int = 26,
    n_blocks: int = 6,
    n_msgs: int = 20,
    budget: int = 10,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    res_ids = [n["nid"] for n in reserved_nodes]

    exp_id = submit_specific_nodes(f"curvature_live_expB_t{topo_idx}", 20, res_ids)
    trials_rows: list[dict[str, Any]] = []
    event_sample_rows: list[dict[str, Any]] = []
    idle_window = (0.0, 0.0)
    chosen_tx_dbm = -17
    nodes: list[dict[str, Any]] = []
    P_hat = np.zeros((16, 16), dtype=np.float64)
    RSSI_hat = np.full((16, 16), np.nan, dtype=np.float64)
    lock_sha256 = ""
    frozen_preds_by_pol: dict[str, float] = {}

    try:
        sess = SerialSession(exp_id)
        time.sleep(3.5)

        # Verify responsive boards and select exact 16 healthy nodes
        pairs0 = [(n["name"], idx + 1) for idx, n in enumerate(reserved_nodes)]
        confirmed = configure_and_verify_radios(sess, pairs0, channel, -12, 0)
        healthy = [n for n in reserved_nodes if n["name"] in confirmed]
        print(f"  [Exp B Topo {topo_idx}] Verified responsive M3 boards: {len(healthy)}/{len(reserved_nodes)}", flush=True)
        if len(healthy) < 16:
            raise RuntimeError(f"Only {len(healthy)} healthy nodes verified (need 16)")
        nodes = healthy[:16]
        n_nodes = len(nodes)
        node_names = [n["name"] for n in nodes]
        name_to_idx = {n["name"]: idx for idx, n in enumerate(nodes)}
        active_pairs = [(nm, idx + 1) for idx, nm in enumerate(node_names)]

        # 1. Rapid TX-power auto-calibration sweep (-12 to +3 dBm) for rich heterogeneous physical links
        best_score = -1e9
        for cand_dbm in (-12, -9, -5, -2, 0, 3):
            configure_and_verify_radios(sess, active_pairs, channel, cand_dbm, 0)
            sess.clear_buffer()
            sample_senders = [0, 5, 10, 15]
            for s_idx in sample_senders:
                sess.send(node_names[s_idx], "probe 900 20 15", pause_s=0.01)
                time.sleep(0.42)
            time.sleep(0.30)
            rx_rows = parse_tagged_lines(sess.snapshot_lines(), "RX")
            pair_cnt: dict[tuple[int, int], int] = defaultdict(int)
            for _, rnm, flds in rx_rows:
                if len(flds) >= 6 and int(flds[0]) == 900 and rnm in name_to_idx:
                    pair_cnt[(int(flds[3]) - 1, name_to_idx[rnm])] += 1
            probs = [pair_cnt[(s, r)] / 20.0 for s in sample_senders for r in range(n_nodes) if r != s]
            n_elig = sum(1 for p in probs if p > 0.02)
            n_inter = sum(1 for p in probs if 0.08 <= p <= 0.88)
            n_sat = sum(1 for p in probs if p > 0.95)
            mean_p = float(np.mean(probs))
            # Maximize intermediate + eligible link heterogeneity while avoiding both dead and all-1.0 saturated links
            score = 2.5 * n_inter + 0.8 * n_elig - 1.5 * max(0, n_sat - 28) - 18.0 * abs(mean_p - 0.50)
            print(
                f"  [Exp B Topo {topo_idx}] Power sweep {cand_dbm:+3d} dBm: "
                f"mean_P={mean_p:.3f}, elig={n_elig}/{len(probs)}, inter={n_inter}, sat={n_sat}",
                flush=True,
            )
            if score > best_score:
                best_score = score
                chosen_tx_dbm = cand_dbm

        print(f"  [Exp B Topo {topo_idx}] Selected physical TX power = {chosen_tx_dbm} dBm (retrans=0, CSMA+autoACK)", flush=True)
        configure_and_verify_radios(sess, active_pairs, channel, chosen_tx_dbm, 0)

        # 2. Independent Calibration Phase: 60 broadcast probes per physical M3 board (960 total probes)
        n_probes = 60
        print(f"  [Exp B Topo {topo_idx}] Running independent link calibration ({n_nodes}x{n_probes} physical probes)...", flush=True)
        sess.clear_buffer()
        for s_idx, nm in enumerate(node_names):
            sess.send(nm, f"probe 950 {n_probes} 15", pause_s=0.01)
            time.sleep(n_probes * 0.015 + 0.14)
        time.sleep(0.5)

        rx_cal = parse_tagged_lines(sess.snapshot_lines(), "RX")
        cal_cnt = np.zeros((n_nodes, n_nodes), dtype=np.int64)
        cal_rssi: dict[tuple[int, int], list[int]] = defaultdict(list)
        for _, rnm, flds in rx_cal:
            if len(flds) >= 10 and int(flds[0]) == 950 and rnm in name_to_idx:
                s_i = int(flds[3]) - 1
                r_i = name_to_idx[rnm]
                if 0 <= s_i < n_nodes and s_i != r_i:
                    cal_cnt[s_i, r_i] += 1
                    cal_rssi[(s_i, r_i)].append(int(flds[8]))

        P_hat = np.clip(cal_cnt / float(n_probes), 0.0, 1.0)
        np.fill_diagonal(P_hat, 0.0)
        for (s_i, r_i), vals in cal_rssi.items():
            RSSI_hat[s_i, r_i] = float(np.mean(vals))

        pos_links = P_hat[P_hat > 0.02]
        inter_links = P_hat[(P_hat >= 0.10) & (P_hat <= 0.85)]
        print(
            f"  [Exp B Topo {topo_idx}] Calibrated P_hat: {pos_links.size}/240 active links, "
            f"{inter_links.size} intermediate [0.10,0.85], mean_active={pos_links.mean() if pos_links.size else 0:.3f}",
            flush=True,
        )

        # 3. Idle baseline hardware power measurement (20 seconds silent; OML already active >30 s!)
        print(f"  [Exp B Topo {topo_idx}] Measuring 20s idle hardware power baseline...", flush=True)
        idle_t0 = time.time()
        time.sleep(20.0)
        idle_t1 = time.time()
        idle_window = (idle_t0, idle_t1)

        # 4. Freeze schedules & SHA-256 predictions strictly from P_hat BEFORE held-out hardware runs!
        policies = ["persistent", "uniform_random", "round_robin", "strength_round_robin", "curvature_guided"]
        valid_sources = [i for i in range(n_nodes) if int(np.sum(P_hat[i] > 0.02)) >= 6]
        if len(valid_sources) < 6:
            valid_sources = sorted(range(n_nodes), key=lambda i: -int(np.sum(P_hat[i] > 0.02)))[:10]
        rng_src = np.random.default_rng(2026500 + topo_idx)
        sources = [int(valid_sources[i % len(valid_sources)]) for i in range(n_msgs)]
        rng_src.shuffle(sources)

        frozen_scheds: dict[str, list[list[int]]] = {}
        for p_idx, pol in enumerate(policies):
            rng_p = np.random.default_rng(2026900 + 31 * topo_idx + p_idx)
            s_list = []
            preds = []
            for src in sources:
                sc = build_exp_b_schedule(pol, P_hat[src], budget, rng_p)
                s_list.append(sc)
                cnt_map: dict[int, int] = defaultdict(int)
                for dst in sc:
                    cnt_map[dst] += 1
                preds.append(sum(1.0 - ((1.0 - float(P_hat[src, dst])) ** c) for dst, c in cnt_map.items()))
            frozen_scheds[pol] = s_list
            frozen_preds_by_pol[pol] = float(np.mean(preds))

        lock_payload = {
            "topology_idx": topo_idx,
            "iotlab_exp_id": exp_id,
            "nodes": node_names,
            "tx_power_dbm": chosen_tx_dbm,
            "sources": sources,
            "budget": budget,
            "schedules": frozen_scheds,
            "predicted_unique_per_msg": frozen_preds_by_pol,
        }
        lock_sha256 = canonical_sha256(lock_payload)
        (out_dir / f"hw_exp_b_topo{topo_idx}_frozen_lock.json").write_text(
            json.dumps({"payload_sha256": lock_sha256, "payload": lock_payload}, indent=2) + "\n",
            encoding="utf-8",
        )
        print(
            f"  [Exp B Topo {topo_idx}] Frozen predictions (SHA-256 {lock_sha256[:12]}): "
            + ", ".join(f"{p}={frozen_preds_by_pol[p]:.2f}" for p in policies),
            flush=True,
        )

        # 5. Live interleaved held-out hardware execution (n_blocks x 5 policies)
        pol_codes = {
            "persistent": 3,
            "uniform_random": 4,
            "round_robin": 5,
            "strength_round_robin": 7,
            "curvature_guided": 6,
        }
        rng_ord = random.Random(2026700 + topo_idx)
        run_counter = 100
        slot_s = budget * 0.022 + 0.080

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
                    sess.send(node_names[src], f"txlist {run_counter} {m_idx} {pcode} 22 {dst_args}", pause_s=0.0)
                    # Wait strictly matched slot duration so all 4 policies have identical energy windows
                    rem = slot_s - (time.time() - msg_t0)
                    if rem > 0.0:
                        time.sleep(rem)

                time.sleep(0.25)
                t_end = time.time()

                lines = sess.snapshot_lines()
                rx_rows = parse_tagged_lines(lines, "RX")
                txl_rows = parse_tagged_lines(lines, "TXLIST_DONE")

                reached_by_msg: dict[int, set[int]] = defaultdict(set)
                rx_count_by_msg_dst: dict[tuple[int, int], int] = defaultdict(int)
                rx_rssi_by_msg_dst: dict[tuple[int, int], list[int]] = defaultdict(list)
                rssis = []
                for _, rnm, flds in rx_rows:
                    if len(flds) >= 10 and int(flds[0]) == run_counter and rnm in name_to_idx:
                        m_i = int(flds[2])
                        r_i = name_to_idx[rnm]
                        if 0 <= m_i < n_msgs and r_i != sources[m_i]:
                            reached_by_msg[m_i].add(r_i)
                            rx_count_by_msg_dst[(m_i, r_i)] += 1
                            rx_rssi_by_msg_dst[(m_i, r_i)].append(int(flds[8]))
                            rssis.append(int(flds[8]))

                # Record unified attempt-level EventRecords (both successful & failed!) for Block 0
                if blk == 0:
                    for m_idx, (src, dst_list) in enumerate(zip(sources, frozen_scheds[pol])):
                        # Count scheduled attempts vs received frames per recipient
                        seen_so_far: dict[int, int] = defaultdict(int)
                        for a_idx, dst in enumerate(dst_list):
                            seen_so_far[dst] += 1
                            n_rx = rx_count_by_msg_dst[(m_idx, dst)]
                            # Mark first n_rx attempts to dst as delivered, remaining as failed
                            ok = seen_so_far[dst] <= n_rx
                            rssi_vals = rx_rssi_by_msg_dst[(m_idx, dst)]
                            event_sample_rows.append({
                                "platform": "fit_iotlab_grenoble_m3",
                                "iotlab_exp_id": exp_id,
                                "topology_idx": topo_idx,
                                "policy": pol,
                                "msg_id": m_idx,
                                "attempt_idx": a_idx,
                                "source_id": src,
                                "target_id": dst,
                                "delivered": ok,
                                "calibrated_p": float(P_hat[src, dst]),
                                "rssi_dbm": float(rssi_vals[min(seen_so_far[dst] - 1, len(rssi_vals) - 1)]) if (ok and rssi_vals) else None,
                            })

                sent_tot = 0
                l2_ok_tot = 0
                l2_fail_tot = 0
                for _, _, flds in txl_rows:
                    if len(flds) >= 8 and int(flds[0]) == run_counter:
                        sent_tot += int(flds[4])
                        l2_ok_tot += int(flds[6])
                        l2_fail_tot += int(flds[7])

                uniq_per_msg = [len(reached_by_msg[m_i]) for m_i in range(n_msgs)]
                uniq_total = int(sum(uniq_per_msg))
                row = {
                    "execution_mode": "live_fit_iotlab_grenoble_m3",
                    "iotlab_exp_id": exp_id,
                    "topology_idx": topo_idx,
                    "block_idx": blk,
                    "policy": pol,
                    "tx_power_dbm": chosen_tx_dbm,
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
                }
                trials_rows.append(row)
            print(
                f"  [Exp B Topo {topo_idx} Blk {blk+1}/{n_blocks}] "
                + ", ".join(
                    f"{r['policy'][:4]}={r['unique_deliveries_per_msg']:.2f}"
                    for r in trials_rows[-len(policies):]
                ),
                flush=True,
            )

        sess.close()
    finally:
        subprocess.run(["iotlab-experiment", "stop", "-i", str(exp_id)], check=False)

    node_names = [n["name"] for n in nodes]
    cons_dir = Path.home() / ".iot-lab" / str(exp_id) / "consumption"
    print(f"  [Exp B Topo {topo_idx}] Waiting for OML hardware power traces in {cons_dir}...", flush=True)
    wait_for_oml_flush(cons_dir, len(nodes))

    idle_e = integrate_deployment_energy(cons_dir, node_names, idle_window[0], idle_window[1])
    idle_power_w = idle_e["mean_total_power_w"]
    n_oml_idle = idle_e["n_nodes_monitored"]
    print(
        f"  [Exp B Topo {topo_idx}] Measured {n_oml_idle}-node idle power = {idle_power_w:.4f} W "
        f"({idle_power_w/max(1, n_oml_idle)*1000:.2f} mW/node)",
        flush=True,
    )

    for row in trials_rows:
        e_info = integrate_deployment_energy(cons_dir, node_names, row["t_start_unix"], row["t_end_unix"])
        e_tot = e_info["energy_total_j"]
        e_idle_eq = idle_power_w * e_info["window_s"]
        e_inc = max(e_tot - e_idle_eq, 1e-6)
        row["energy_total_j"] = e_tot
        row["energy_idle_equiv_j"] = e_idle_eq
        row["energy_incremental_j"] = e_inc
        row["mean_power_w"] = e_info["mean_total_power_w"]
        row["deliveries_per_joule"] = row["unique_deliveries_total"] / max(e_tot, 1e-6)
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
        "event_sample": event_sample_rows,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Execute live FIT IoT-LAB Grenoble M3 Experiments A & B")
    parser.add_argument("--stage", choices=["expA", "expB", "both"], default="both")
    parser.add_argument("--n-topos", type=int, default=4)
    parser.add_argument("--out-dir", type=Path, default=Path.home() / "curvature_live_results")
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    if args.stage in ("expA", "both"):
        run_live_experiment_a(args.out_dir)

    if args.stage in ("expB", "both"):
        free = get_free_grenoble_m3()
        topos = select_spatial_topologies(free, n_topos=args.n_topos, n_reserve=18)
        all_rows: list[dict[str, Any]] = []
        all_events: list[dict[str, Any]] = []
        topo_metas = []
        for t_idx, nodes in enumerate(topos):
            res = run_live_experiment_b_topology(t_idx, nodes, args.out_dir)
            all_rows.extend(res["trials"])
            all_events.extend(res["event_sample"])
            topo_metas.append({k: v for k, v in res.items() if k not in ("trials", "event_sample")})

        csv_path = args.out_dir / "hw_exp_b_trials.csv"
        with csv_path.open("w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=list(all_rows[0].keys()))
            w.writeheader()
            w.writerows(all_rows)
        (args.out_dir / "hw_exp_b_meta.json").write_text(json.dumps(topo_metas, indent=2) + "\n", encoding="utf-8")
        ev_path = args.out_dir / "hw_exp_b_events_sample.jsonl"
        with ev_path.open("w", encoding="utf-8") as f:
            for ev in all_events:
                f.write(json.dumps(ev) + "\n")
        print(
            f"[Exp B] COMPLETE! Saved {len(all_rows)} live physical trials + {len(all_events)} attempt records "
            f"across {args.n_topos} topologies -> {csv_path}",
            flush=True,
        )


if __name__ == "__main__":
    main()
