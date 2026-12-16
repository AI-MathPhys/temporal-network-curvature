import csv
import itertools
import json
import random
import tempfile
from collections import Counter
from pathlib import Path

import pytest

from core.design import ARMS, design, digest, schedule, topology
from core.model import fit
from rehearse import simulated
from study import exact, export, lockcheck, metadata, report, sha


def test_exact():
    rng = random.Random(607)
    for n in range(1, 12):
        for _ in range(8):
            ds = [rng.randrange(-5, 6) for _ in range(n)]
            assert (
                exact(ds)
                == sum(
                    abs(sum(x * y for x, y in zip(ds, v))) >= abs(sum(ds))
                    for v in itertools.product([-1, 1], repeat=n)
                )
                / 2**n
            )
    assert exact([14] * 60) == 2**-59
    assert exact([0] * 60) == 1
    assert exact([1] * 30 + [-1] * 29 + [0]) == 1
    with pytest.raises(ValueError):
        exact([1] * 61)


def test_plan():
    c, rows = design()
    assert len(set(r["run_id"] for r in rows)) == len(rows) == 252
    assert Counter(r["stage"] for r in rows) == {"F0": 3, "F1": 9, "F4": 240}
    assert len(set(r["topology_seed"] for r in rows)) == 66
    assert c["infrastructure"]["cpu"] == "dedicated" and c["deadline_ms"] == 140
    assert (
        c["validator_window_ms"] == 20
        and c["clock_targets"]["cross_vm_error_bound_ms"] == 8
    )
    for j in range(12, 252, 4):
        b = rows[j : j + 4]
        assert {r["schedule"] for r in b} == set(ARMS)
        assert all(
            r["requires_prediction_lock"]
            and r["stage"] == "F4"
            and r["n_nodes"] == 128
            and r["val_cap"] == 1
            and topology(r) == topology(b[0])
            for r in b
        )
    for r in rows:
        events = schedule(c, r, list(range(0, 400, 25)))
        assert len(events) == 800 and Counter(p % 8 for _, p in events) == {
            i: 100 for i in range(8)
        }
    with tempfile.TemporaryDirectory(dir=".") as tmp:
        folder = Path(tmp) / "plan"
        export(folder, c, rows)
        assert all(
            sha(folder / k) == v
            for k, v in json.loads(Path("plan/SHA256.json").read_text()).items()
        )
        assert len(list(csv.DictReader((folder / "trials.csv").open()))) == 252


def test_analysis():
    _, rows = design()
    data = []
    for r in rows[12:]:
        n = 80000 + 1016 * ARMS.index(r["schedule"])
        data.append(
            (
                r,
                {
                    "quality_ok": True,
                    "counts": {"on_time": n},
                    "deadline_interval": [n / 101600, n / 101600],
                },
            )
        )
    out = report(data)
    assert out["strict_complete"] == 60
    assert [x["mean_gain_pp"] for x in out["comparisons"]] == [3, 2, 1]
    assert all(x["holm_p"] == 3 * 2**-59 for x in out["comparisons"])
    data[0][1]["quality_ok"] = False
    assert report(data)["strict_complete"] == 59
    with pytest.raises(ValueError):
        report(data[:-1])


def test_lock():
    c, rows = design()
    c["optimizer"].update(
        random_starts=1, training_scenarios=5, evaluation_scenarios=10
    )
    trained = fit(simulated(), c)
    code = metadata(c, rows)
    lock = {"training_files": {}, "metadata": code, "fit": trained}
    h = digest(json.dumps(trained["phases"], sort_keys=True).encode())
    lockcheck(lock, h, code, {})
    with pytest.raises(ValueError):
        lockcheck(lock, "changed", code, {})
    with pytest.raises(ValueError):
        lockcheck(lock, h, code, {"altered": True})
