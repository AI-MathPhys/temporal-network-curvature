"""Deterministic designs shared by the planner, calibration and distributed runner."""

import hashlib
import json
import random
from collections import Counter
from pathlib import Path

from .prepare_live import make_plan

HERE = Path(__file__).resolve().parent
HOSTS = {
    "primary": ["sfo3", "nyc3"],
    "transfer": ["tor1", "lon1"],
    "robust": ["sfo3", "nyc1", "tor1", "lon1"] * 2,
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write(path, obj):
    with path.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(obj, f, sort_keys=True, indent=2, allow_nan=False)
        f.write("\n")


ARMS = ["staggered", "grouped_staggered", "delay_aware", "curvature_guided"]
REGIONS = HOSTS["robust"]


def design(scope="full"):
    if scope not in ("full", "focused"):
        raise ValueError("unknown scope")
    cfg = json.loads((HERE / "protocol_fabric_live.json").read_text())
    cfg.update(
        programme="robust8_" + scope,
        protocol_version="robust8-v1",
        seed=39061213,
        execution_mode="digitalocean_live",
        status="planned_not_executed",
        sites=REGIONS[:4],
        infrastructure={
            "hosts": REGIONS,
            "size": "s-4vcpu-8gb-240gb-intel", "cpu":"shared",
            "cores_per_vm": 4,
            "ram_gb_per_vm": 8,
            "private_peering": False,
            "transport": "WireGuard over public IPv4 between pinned workers, MTU 1380",
            "links": 28,
            "price_usd_hour": 64/672,
        },
        validator_window_ms=20,
        primary_comparison={
            "stage": "F4",
            "capacity": 1,
            "treatment": "curvature_guided",
            "controls": ARMS[:-1],
            "correction": "Holm",
        },
        execution_gates=[
            "eight private workers and all routes verified",
            "clock and scheduling checks each host",
            "freeze training and record SHA256 before holdouts",
            "no automatic replacement of measured trials",
        ],
        open_design_decisions=[],
    )
    cfg["clock_targets"]["cross_vm_error_bound_ms"] = 8
    cfg["optimizer"].update(target_capacity=1, seed=cfg["seed"])
    cfg["stages"].pop("F5")
    cfg["stages"]["F1"]["capacities"] = [0, 1, 2]
    for stage in ("F2", "F3", "F4"):
        spec = cfg["stages"][stage]
        spec["schedules"] = ARMS.copy()
        if scope == "full":
            spec["schedules"] += ["regular", "bursty", "synchronized"]
        else:
            spec["capacities"] = [1]
        spec["role"] = "primary" if stage == "F4" else "secondary"
    cfg["competitor"] = {
        "method": "circular median-delay arrival separation",
        "kernel_ms": 12.5,
        "seed": cfg["seed"] + 800000,
    }
    cfg["grouped"] = {
        "order": "all 24 region permutations",
        "rotations_ms": [0, 5, 10, 15],
    }
    rows = make_plan(cfg)
    for r in rows:
        if r["stage"] == "F4" and r["val_cap"] != 1:
            r["role"] = "secondary"
        r["layout"] = "robust"
        r["run_id"] = scope + "_" + r["run_id"]
        counts = Counter(
            (i, j % 8) for a, b in topology(r) for i, j in ((a, b), (b, a))
        )
        if max(counts.values()) > 8:
            raise ValueError("topology exceeds per-IP allowance")
    return cfg, rows


def schedule(cfg, row, phases=None):
    rng = random.Random(row["schedule_seed"])
    policy = row["schedule"]
    n, period = cfg["n_publishers"], cfg["publisher_period_ms"]
    count = row["messages_per_publisher"]
    span = count * period
    events = []
    for pub in range(n):
        if policy == "bursty":
            gaps = [
                rng.weibullvariate(1, cfg["bursty_weibull_shape"]) for _ in range(count)
            ]
            t = rng.random() * 0.03 * span
            scale = span * 0.96 / sum(gaps)
            for gap in gaps:
                t += gap * scale
                events.append([round(t * 1e6), pub])
            continue
        if policy == "regular":
            phase = rng.random() * period
        elif policy == "synchronized":
            phase = 0
        elif policy == "staggered":
            phase = pub * period / n
        elif policy in ARMS[1:] and phases is not None and len(phases) == n:
            phase = phases[pub]
        else:
            raise ValueError("unknown schedule or missing locked phases")
        if not 0 <= phase < period:
            raise ValueError("phase outside period")
        events.extend([round((phase + i * period) * 1e6), pub] for i in range(count))
    return sorted(events)


def topology(row):
    # Preserve the original ring, opposite peer and random chords.
    n = row["n_nodes"]
    rng = random.Random(row["topology_seed"] + 77777)
    edges = set()
    for i in range(n):
        for j in [(i + 1) % n, (i + 2) % n, (i + n // 2) % n] + [
            rng.randrange(n) for _ in range(max(6, row["mesh_degree"] + 2) - 3)
        ]:
            if i != j:
                edges.add((min(i, j), max(i, j)))
    return sorted(edges)
