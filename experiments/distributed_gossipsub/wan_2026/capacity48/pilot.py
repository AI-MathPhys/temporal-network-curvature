"""Fixed phase capacity reversal. Local commands never allocate cloud resources."""

import itertools
import json
import random
import sys
from pathlib import Path

from core.controller import trial
from core.design import HOSTS, digest, schedule, topology

BASE = Path(__file__).resolve().parent
PHASES = json.loads((BASE / "phases.json").read_text())
CFG = {
    "protocol": "capacity48-v1",
    "phases": PHASES,
    "hosts": HOSTS["robust"],
    "n_publishers": 16,
    "publisher_period_ms": 400,
    "validator_window_ms": 20,
    "payload_bytes": 512,
    "deadline_ms": 140,
    "warmup_seconds": 15,
    "drain_seconds": 5,
    "clock_targets": {
        "cross_vm_error_bound_ms": 8,
        "median_absolute_phase_error_ms": 1,
        "p95_absolute_phase_error_ms": 3,
    },
    "min_complete": 7,
    "min_gain_pp": 3,
    "min_fraction": 0.80,
}
BINARY = BASE / "build" / ("pilot.exe" if sys.platform == "win32" else "pilot")


def read(path):
    return json.loads(path.read_text())


def fingerprint(obj):
    return digest(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode())


def plan():
    rng = random.Random(20261217048)
    rows = []
    for b in range(1, 9):
        arms = list(itertools.product("AB", (0, 1, 2)))
        rng.shuffle(arms)
        for name, k in arms:
            row = {
                "order": len(rows) + 1,
                "block": b,
                "run_id": f"cap_b{b:02}_{name}_k{k}",
                "topology_seed": 48121700 + b,
                "schedule_seed": 48221700 + b,
                "n_nodes": 32,
                "mesh_degree": 4,
                "n_publishers": 16,
                "schedule": name,
                "val_cap": k,
                "layout": "robust",
                "messages_per_publisher": 50,
                "scheduled_messages": 800,
                "measurement_seconds": 20,
            }
            row["graph_sha256"] = fingerprint(topology(row))
            row["sends_sha256"] = fingerprint(schedule(CFG, row, PHASES[name]))
            rows.append(row)
    return {"config": CFG, "trials": rows}


def verify():
    lock = read(BASE / "plan.json")
    if (
        lock != plan()
        or fingerprint(lock) != (BASE / "plan.sha256").read_text().strip()
    ):
        raise ValueError("plan or phase lock mismatch")
    return lock["trials"]


def rehearse(root, short=True):
    rows = verify()
    root.mkdir(parents=True, exist_ok=False)
    for r in rows[:6]:
        print("Rehearsal", r["run_id"], flush=True)
        s = trial(
            root / r["run_id"],
            CFG,
            r,
            BINARY,
            phases=PHASES[r["schedule"]],
            short=short,
        )
        if (
            s["quality_ok"]
            or s["mode"] != "loopback_rehearsal"
            or not s["mesh_connected"]
        ):
            raise ValueError("invalid rehearsal")
        if s["counts"].get("published") != (48 if short else 800):
            raise ValueError("incomplete rehearsal")
    print("Six loopback conditions verified. Excluded from live analyses.")


if __name__ == "__main__":
    if sys.argv[1:] == ["verify"]:
        print(len(verify()), "locked assignments")
    elif len(sys.argv) == 3 and sys.argv[1] in ("short", "full"):
        rehearse(Path(sys.argv[2]), sys.argv[1] == "short")
    else:
        raise SystemExit("pilot.py verify | short NEW_DIR | full NEW_DIR")
