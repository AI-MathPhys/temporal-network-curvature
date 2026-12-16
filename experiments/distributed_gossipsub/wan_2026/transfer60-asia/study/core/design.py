"""Deterministic designs shared by the planner, calibration and distributed runner."""

import hashlib
import json
import random
from collections import Counter
from pathlib import Path

from .prepare_live import make_plan

HERE = Path(__file__).resolve().parent
HOSTS = {
    "robust": ["sfo2", "nyc1", "sgp1", "lon1"] * 2,
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write(path, obj):
    with path.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(obj, f, sort_keys=True, indent=2, allow_nan=False)
        f.write("\n")


ARMS = ["staggered", "grouped_staggered", "delay_aware", "curvature_guided"]
REGIONS = HOSTS["robust"]


def design():
    cfg = json.loads((HERE / "protocol_fabric_live.json").read_text())
    cfg.update(
        programme="dedicated60_transfer",
        protocol_version="confirm60-asia-v2",
        seed=60121426,
        scope="Geographic transfer after fresh local fitting. No pooling with exploratory or other campaign results.",
        diagnostics={
            "directed_pairs": 16,
            "deadlines_ms": [140, 200],
            "also_report": "observed through drain, and Singapore cross-region versus all other opportunities",
            "inference": "descriptive only",
        },
        paired_interval={
            "method": "percentile bootstrap across complete blocks",
            "seed": 60121427,
            "draws": 10000,
            "coverage": 0.95,
            "multiplicity_adjusted": False,
        },
        execution_mode="digitalocean_live",
        status="planned_not_executed",
        sites=REGIONS[:4],
        open_design_decisions=[],
        infrastructure={
            "hosts": REGIONS,
            "cpu": "dedicated",
            "preferred_size": "c-4",
            "cores_per_vm": 4,
            "minimum_ram_gib": 8,
            "identical_sizes": True,
            "transport": "WireGuard over public IPv4 between pinned workers, MTU 1380",
            "links": 28,
        },
        validator_window_ms=20,
        primary_endpoint="delivery within 140 ms of send attempt, denominator 101600 per F4 trial",
        primary_comparison={
            "stage": "F4",
            "capacity": 1,
            "treatment": ARMS[-1],
            "controls": ARMS[:-1],
            "correction": "Holm",
            "alpha": 0.05,
            "test": "two-sided exact sign flips of matched on-time counts",
            "sample": "all complete strict four-arm blocks, report every exclusion",
        },
        execution_gates=[
            "eight identical dedicated workers with verified region, size, pinned keys and routes",
            "per-host and pooled publication limits, drift <=1 ms, worst-pair clock <=8 ms",
            "all readiness and training trials pass; freeze phases and report digest before F4",
            "60 assigned blocks; preserve all attempts, no measured replacements or early efficacy stop",
        ],
    )
    cfg["clock_targets"].update(cross_vm_error_bound_ms=8, maximum_drift_ms=1)
    cfg["optimizer"].update(target_capacity=1, seed=cfg["seed"])
    spec = cfg["stages"]
    spec["F0"].update(peers=128, mesh_degree=6, capacities=[1], schedules=["staggered"])
    spec["F1"].update(
        capacities=[0], schedules=["regular", "synchronized", "staggered"]
    )
    spec["F4"].update(repeats=60, capacities=[1], schedules=ARMS.copy(), role="primary")
    cfg["stages"] = {k: spec[k] for k in ("F0", "F1", "F4")}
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
        r["run_id"] = "transfer60_" + r["run_id"]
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
