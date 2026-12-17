"""Deterministic designs shared by the planner, calibration and distributed runner."""

import hashlib
import json
import random

HOSTS = {
    "robust": ["sfo3", "nyc1", "tor1", "lon1"] * 2,
}


def schedule(cfg, row, phases):
    if phases != cfg["phases"][row["schedule"]]:
        raise ValueError("unlocked phases")
    return sorted(
        [(phase + i * cfg["publisher_period_ms"]) * 1000000, pub]
        for pub, phase in enumerate(phases)
        for i in range(row["messages_per_publisher"])
    )


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write(path, obj):
    with path.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(obj, f, sort_keys=True, indent=2, allow_nan=False)
        f.write("\n")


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
