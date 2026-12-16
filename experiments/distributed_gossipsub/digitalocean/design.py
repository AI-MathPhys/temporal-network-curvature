"""Deterministic designs shared by the planner, calibration and distributed runner."""

import csv
import hashlib
import json
import random
from collections import Counter
from pathlib import Path

from ..orchestrator.prepare_live import make_plan

HERE = Path(__file__).resolve().parent
HOSTS = {
    "primary": ["sfo3", "nyc3"],
    "transfer": ["tor1", "lon1"],
    "robust": ["sfo3", "nyc3", "tor1", "lon1"] * 2,
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write(path, obj):
    with path.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(obj, f, sort_keys=True, indent=2, allow_nan=False)
        f.write("\n")


def design(layout):
    cfg = json.loads((HERE.parent / "configs/protocol_fabric_live.json").read_text())
    cfg.update(
        programme="do_gossip_" + layout,
        execution_mode="digitalocean_live",
        sites=list(dict.fromkeys(HOSTS[layout])),
        status="planned_not_executed",
        infrastructure={
            "hosts": HOSTS[layout],
            "size": "c-4",
            "private_peering": True,
            "cores_per_vm": 4,
            "ram_gb_per_vm": 8,
            "disk_gb_per_vm": 50,
        },
        geographical_transfer_sites=HOSTS["transfer"] if layout == "primary" else None,
        execution_gates=[
            "clock and mesh checks",
            "F0 before F1",
            "lock before holdout",
        ],
        open_design_decisions=["review and publish prediction lock before holdout"],
    )
    if layout == "robust":
        cfg["seed"] += 1000000
        cfg["stages"].pop("F5")
        cfg["primary_comparison"]["stage"] = "F4"
    elif layout != "primary":
        raise ValueError("transfer uses primary design and phases")
    rows = make_plan(cfg)
    for row in rows:
        row["layout"] = "transfer" if row["stage"] == "F5" else layout
        row["run_id"] = row["layout"] + "_" + row["run_id"]
    return cfg, rows


def plan(root):
    root.mkdir(parents=True, exist_ok=False)
    for name in ("primary", "robust"):
        cfg, rows = design(name)
        path = root / name
        path.mkdir()
        write(path / "protocol.json", cfg)
        with (path / "order.csv").open("x", newline="") as out:
            writer = csv.DictWriter(out, fieldnames=rows[0])
            writer.writeheader()
            writer.writerows(rows)
        seconds = sum(cfg[k + "_seconds"] for k in ("measurement", "warmup", "drain"))
        summary = {
            "trials": len(rows),
            "stages": dict(Counter(r["stage"] for r in rows)),
            "minimum_hours": len(rows) * seconds / 3600,
            "minimum_compute_usd": len(rows)
            * seconds
            / 3600
            * len(HOSTS[name])
            * 0.125,
            "messages": sum(r["scheduled_messages"] for r in rows),
            "regions": cfg["sites"],
            "status": cfg["status"],
        }
        write(path / "summary.json", summary)
        write(
            path / "hashes.json",
            {p.name: digest(p.read_bytes()) for p in path.iterdir()},
        )
        print(name, summary)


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
        elif policy == "curvature_guided" and phases is not None and len(phases) == n:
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
