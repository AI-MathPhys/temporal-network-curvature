"""Collect FIT IoT-LAB serial logs and ~/.iot-lab/EXP_ID/consumption/ OML power traces.

Converts hardware serial CSV lines (``EVT,...``) into the shared ``EventRecord`` JSONL
schema and integrates M3 voltage/current/power traces into total and incremental energy.
"""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path
from typing import Any

import numpy as np

from experiments.common.event_schema import EventRecord, save_event_stream


def parse_oml_power_file(oml_path: Path, t_start_unix: float | None = None, t_end_unix: float | None = None) -> dict[str, float]:
    """Integrate a real FIT IoT-LAB M3 OML v5 consumption trace.

    Columns (schema 1, control_node_measures_consumption):
        0: rel_t  1: stream_id  2: seq  3: timestamp_s  4: timestamp_us  5: power_w  6: voltage_v  7: current_a
    """
    ts: list[float] = []
    pw: list[float] = []
    with oml_path.open("r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#") or ":" in line.split()[0]:
                continue
            parts = line.split()
            if len(parts) >= 8 and parts[1] == "1":
                t = float(parts[3]) + float(parts[4]) * 1e-6
                if t_start_unix is not None and t < t_start_unix:
                    continue
                if t_end_unix is not None and t > t_end_unix:
                    continue
                p = float(parts[5])
                ts.append(t)
                pw.append(p)
    if len(ts) < 2:
        return {"duration_s": 0.0, "energy_j": 0.0, "mean_power_w": 0.0, "n_samples": len(ts)}
    t_arr = np.asarray(ts, dtype=np.float64)
    p_arr = np.asarray(pw, dtype=np.float64)
    order = np.argsort(t_arr)
    t_arr, p_arr = t_arr[order], p_arr[order]
    energy = float(np.trapezoid(p_arr, t_arr))
    dur = float(t_arr[-1] - t_arr[0])
    return {"duration_s": dur, "energy_j": energy, "mean_power_w": energy / max(dur, 1e-9), "n_samples": len(ts)}


def parse_serial_aggregator_log(log_path: Path, *, condition: str, run_id: str) -> list[EventRecord]:
    """Parse ``EVT,...`` lines from firmware/telemetry.c into unified ``EventRecord`` objects."""
    events: list[EventRecord] = []
    with log_path.open("r", encoding="utf-8") as f:
        for line in f:
            idx = line.find("EVT,")
            if idx < 0:
                continue
            parts = line[idx:].strip().split(",")
            if len(parts) < 15:
                continue
            _, exp_id, node_id, kind, msg_id, src_id, snd_id, rcv_id, seq, hop, retries, rssi, lqi, sched_us, actual_us = parts[:15]
            k_int = int(kind)
            etype = "delivery" if k_int == 2 else "attempt"
            events.append(EventRecord(
                experiment_id=f"iotlab_hw_{exp_id}",
                run_id=run_id,
                condition=condition,
                timestamp=int(actual_us) * 1e-6,
                sender_id=f"m3-{int(snd_id):02d}",
                receiver_id=f"m3-{int(rcv_id):02d}",
                event_type=etype,
                message_id=str(msg_id),
                success=(k_int == 2),
                resource_cost=0.0,
                metadata={
                    "node_id": int(node_id),
                    "source_id": int(src_id),
                    "seq": int(seq),
                    "hop": int(hop),
                    "retries": int(retries),
                    "rssi_dbm": int(rssi),
                    "lqi": int(lqi),
                    "sched_s": int(sched_us) * 1e-6,
                },
            ))
    return events


def main() -> None:
    parser = argparse.ArgumentParser(description="Collect IoT-LAB hardware serial & power logs")
    parser.add_argument("--serial-log", type=Path, required=True)
    parser.add_argument("--consumption-dir", type=Path, default=None)
    parser.add_argument("--condition", type=str, required=True)
    parser.add_argument("--run-id", type=str, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()

    events = parse_serial_aggregator_log(args.serial_log, condition=args.condition, run_id=args.run_id)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    out_jsonl = save_event_stream(events, args.output_dir / f"{args.run_id}_events.jsonl")

    energy_summary: dict[str, Any] = {}
    if args.consumption_dir is not None and args.consumption_dir.exists():
        per_node = {p.stem: parse_oml_power_file(p) for p in sorted(args.consumption_dir.glob("*.oml"))}
        energy_summary = {
            "n_nodes": len(per_node),
            "total_energy_j": float(sum(v["energy_j"] for v in per_node.values())),
            "per_node": per_node,
        }
        (args.output_dir / f"{args.run_id}_energy.json").write_text(json.dumps(energy_summary, indent=2) + "\n", encoding="utf-8")

    print(f"Collected {len(events)} hardware events -> {out_jsonl} (total_energy_j={energy_summary.get('total_energy_j', 'n/a')})")


if __name__ == "__main__":
    main()
