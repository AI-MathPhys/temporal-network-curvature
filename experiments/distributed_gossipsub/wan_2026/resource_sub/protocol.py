"""Fixed assignment order, prepared before calibration. No cloud actions."""

import functools
import operator
import random
import sys
from pathlib import Path

from core.controller import trial
from core.design import digest, write

SEED = 20261220
STATIC = ["staggered", "delay", "guided"]
CFG = {
    "seed": SEED,
    "n_publishers": 16,
    "publisher_period_ms": 400,
    "validator_window_ms": 20,
    "deadline_ms": 140,
    "warmup_seconds": 15,
    "drain_seconds": 5,
    "payload_bytes": 512,
    "optimizer": {
        "target_capacity": 1,
        "phase_grid_ms": 5,
        "training_scenarios": 128,
        "random_starts": 8,
        "maximum_sweeps": 10,
        "evaluation_scenarios": 256,
    },
    "competitor": {"kernel_ms": 20, "seed": SEED + 333},
    "phases": {
        "staggered": list(range(0, 400, 25)),
        "synchronized": [0] * 16,
        "feedback": list(range(0, 400, 25)),
    },
    "clock_targets": {
        "cross_vm_error_bound_ms": 8,
        "median_absolute_phase_error_ms": 1,
        "p95_absolute_phase_error_ms": 3,
    },
}
RULE = {
    "sla": 0.90,
    "blocks_per_fleet": 8,
    "minimum_pass_per_fleet": 7,
    "minimum_complete_per_fleet": 7,
    "overall_pass": 21,
    "bootstrap": 4000,
    "primary": "T4",
    "target_slot_saving": 0.25,
    "secondary": "T6",
}


def row(f, b, arm, policy, level):
    seed = SEED + 100 * f + b
    return {
        "run_id": f"F{f}_b{b:02}_{arm}_{policy}_{level}",
        "fleet": f,
        "block": b,
        "arm": arm,
        "level": level,
        "schedule": policy,
        "topology_seed": seed,
        "schedule_seed": seed + 1000,
        "layout": "resource",
        "val_cap": 0,
        "mesh_degree": 4,
        "n_nodes": 32,
        "n_publishers": 16,
        "messages_per_publisher": 50,
        "measurement_seconds": 20,
        "scheduled_messages": 800,
    }


def assignments(f):
    if not f:
        # Stage 1 fits the independent competitor. Stage 2 tests it without leakage.
        a = [
            row(0, b, "pilot", p, "free")
            for b in range(1, 5)
            for p in ["synchronized", "staggered"]
        ]
        z = [row(0, b, "pilot", "delay", "free") for b in range(1, 5)]
        random.Random(SEED).shuffle(a)
        random.Random(SEED + 1).shuffle(z)
        return a + z
    rows = []
    for b in range(1, 9):
        group = [
            row(f, b, arm, p, l)
            for arm in ("T4", "T6")
            for p in (STATIC if arm == "T4" else STATIC + ["feedback"])
            for l in (
                ["low", "mid", "high", "free"]
                if arm == "T4"
                else ["low", "mid", "high"]
            )
        ]
        random.Random(group[0]["schedule_seed"]).shuffle(group)
        rows.extend(group)
    return rows


def bind(r, grid):
    if r["level"] == "free":
        return r
    if r["arm"] == "T4":
        return dict(r, slots=grid["vectors"][r["schedule"]][r["level"]])
    return dict(r, rate=grid["rates"][r["level"]])


def smoke(binary, root):
    cfg = dict(
        CFG,
        phases=dict(CFG["phases"], delay=list(range(375, -1, -25)), guided=[0] * 16),
        nominal=[
            [0.01 + 0.02 * abs(i % 4 - j % 4) for i in range(32)] for j in range(16)
        ],
    )
    vectors = {"low": [1] * 32, "mid": [1, 2] * 16, "high": [2] * 32}
    grid = {
        "vectors": {k: vectors for k in STATIC},
        "rates": {"low": 40, "mid": 48, "high": 60},
    }
    for r in assignments(1)[:24]:
        s = trial(
            root / r["run_id"],
            cfg,
            bind(r, grid),
            binary,
            phases=cfg["phases"][r["schedule"]],
            short=True,
        )
        if (
            not s["mesh_connected"]
            or s["counts"]["published"] != 48
            or s["counts"].get("unfinished")
        ):
            raise ValueError("loopback failed")
        print(s["run"], s["counts"].get("reject", 0), s["unique"], flush=True)
    print("24 local tests complete. Rehearsal only.")


if __name__ == "__main__":
    if sys.argv[1] == "smoke":
        smoke(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == "prepare":
        folder = Path(sys.argv[2])
        folder.mkdir(parents=True, exist_ok=False)
        rows = functools.reduce(operator.iadd, [assignments(i) for i in range(4)], [])
        write(folder / "assignments.json", {"config": CFG, "rule": RULE, "rows": rows})
        print(len(rows), digest((folder / "assignments.json").read_bytes()))
