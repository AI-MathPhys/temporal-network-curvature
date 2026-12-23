"""Paths and deterministic streams for the isolated response-control study."""

import hashlib
import json
import os
import sys
from pathlib import Path

import numpy as np
import pandas as pd

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
OUT = Path(os.environ.get("RC_OUTPUT", REPO / "data" / "response_control")).resolve()
TMP = Path(os.environ.get("RC_WORK", "tmp/rcontrol")).resolve()
for p in [OUT, TMP]:
    p.mkdir(exist_ok=True, parents=True)
for p in [
    REPO / "src",
    REPO / "scripts/atlas_toolkit",
    REPO / "experiments/theory_benchmarks",
    HERE,
]:
    sys.path.insert(0, str(p))


def seed(*parts):
    return (
        int.from_bytes(
            hashlib.sha256("|".join(map(str, ("RC120", *parts))).encode()).digest()[:4],
            "little",
        )
        & 0x7FFFFFFF
    )


def stream(*parts):
    return np.random.default_rng(seed(*parts))


def save(rows, name):
    frame = pd.DataFrame(rows)
    if name.endswith(".csv"):
        frame.to_csv(OUT / name, index=False, lineterminator="\n")
    else:
        frame.to_parquet(OUT / name, compression="zstd", index=False)
    return frame


def dump(d, name):
    (OUT / name).write_text(
        json.dumps(d, indent=2, allow_nan=False, default=lambda v: v.item()) + "\n"
    )


def block(i):
    with np.load(TMP / f"blocks/{i}.npz", allow_pickle=False) as z:
        return z["time"], z["ptr"], z["flat"], int(z["n"]), float(z["mu"])


HUMAN = {
    "cornell-temporal-hypergraphs:contact-high-school": "High school",
    "cornell-temporal-hypergraphs:contact-primary-school": "Primary school",
    "network-repository:ia-hospital-ward-proximity": "Hospital",
    "network-repository:ia-workplace-contacts": "Office",
    "crawdad:uoi-haggle:haggle-one-infocom2006-complete": "Conference",
    "sociopatterns:contact-patterns-in-a-village-in-rural-malawi": "Malawi",
}
GRID = [1, 2, 5, 10, 20, 50, 100, 200]
BUDGET = [0.05, 0.10, 0.20, 0.40]
