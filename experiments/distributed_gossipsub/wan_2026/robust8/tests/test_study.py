import json
from collections import Counter

import numpy as np
import pytest

from core.controller import clock_envelope
from core.design import ARMS, REGIONS, design, digest, schedule, topology
from core.model import delay_aware, fit
from rehearse import simulated
from study import estimate, lockcheck, main, report


@pytest.mark.parametrize(
    "scope,count,blocks", [("full", 809, 110), ("focused", 159, 30)]
)
def test_design(scope, count, blocks):
    cfg, rows = design(scope)
    assert len({r["run_id"] for r in rows}) == len(rows) == count
    assert len(set(REGIONS)) == 4 and len(REGIONS) == 8
    assert cfg["validator_window_ms"] == 20
    assert (
        sum(
            r["stage"] == "F1" and r["val_cap"] == 0 and r["schedule"] != "bursty"
            for r in rows
        )
        == 9
    )
    groups = {}
    seeds = {r["topology_seed"] for r in rows if not r["requires_prediction_lock"]}
    for r in rows:
        if r["requires_prediction_lock"]:
            assert r["topology_seed"] not in seeds
            groups.setdefault(r["block_id"], []).append(r)
        if r["schedule"] in ARMS[1:]:
            with pytest.raises(ValueError):
                schedule(cfg, r)
        events = schedule(cfg, r, list(range(0, 400, 25)))
        assert Counter(p % 8 for t, p in events) == {i: 100 for i in range(8)}
        assert 0 <= events[0][0] <= events[-1][0] < 20 * 10**9
    assert len(groups) == blocks
    for group in groups.values():
        assert all(sum(r["schedule"] == arm for r in group) == 1 for arm in ARMS)
        assert all(topology(r) == topology(group[0]) for r in group)
    assert estimate(rows)["publications"] == count * 800


def test_delay_objective_independent():
    cfg, _ = design()
    x = simulated()
    a = delay_aware(x, cfg)
    cfg["validator_window_ms"] = 50
    cfg["optimizer"]["target_capacity"] = 8
    assert delay_aware(x, cfg) == a
    x[:, :, 3] += 75
    assert delay_aware(x, cfg)["phases_ms"] != a["phases_ms"]


def test_fit_and_freeze():
    cfg, _ = design()
    cfg["optimizer"].update(
        random_starts=1, training_scenarios=5, evaluation_scenarios=10
    )
    fit1 = fit(simulated(), cfg)
    assert fit1 == fit(simulated(), cfg)
    p = fit1["phases"]
    assert p["staggered"] == list(range(0, 400, 25))
    q = p["grouped_staggered"]
    assert np.all(np.diff(sorted(q)) == 25)
    order = [REGIONS[i % 8] for i in np.argsort(q)]
    assert all(len(set(order[j : j + 4])) == 1 for j in range(0, 16, 4))
    lock = {"metadata": {}, "training_files": {}, "fit": fit1}
    sha = digest(json.dumps(p, sort_keys=True).encode())
    lockcheck(lock, sha, {}, {})
    with pytest.raises(ValueError):
        lockcheck(lock, sha, {}, {"a": "changed"})
    p["delay_aware"][0] = 5
    with pytest.raises(ValueError):
        lockcheck(lock, sha, {}, {})
    with pytest.raises(ValueError):
        fit(simulated()[:, :31], cfg)


def test_clock():
    def sample(i):
        return f"192.0.2.1,2,1792095447,0,0,0,0,0,0,{i / 500},0,2,Normal"

    m = {
        "start": {"T0": 10000000000, "Duration": 20000000000},
        "clocks_before": [sample(1)] * 8,
    }
    series = [str(x) for j in range(12) for x in (j * 3000000000, sample(1))]
    post = {
        "samples": [series[:] for _ in range(8)],
        "clocks_after": [sample(1)] * 8,
        "drift_ns": [100000] * 8,
    }
    post["samples"][3][5] = sample(3)
    post["samples"][6][9] = sample(4)
    assert clock_envelope(m, post) == pytest.approx(7.2)
    post["samples"][6][9] = sample(6)
    assert clock_envelope(m, post) > 8
    post["samples"].pop()
    with pytest.raises(ValueError):
        clock_envelope(m, post)


def test_comparisons():
    _, rows = design("focused")
    data = []
    for r in rows:
        reach = 0.8 if r["schedule"] == "curvature_guided" else 0.7
        data.append(
            (
                r,
                {
                    "deadline_reach": reach,
                    "deadline_interval": [reach - 0.01, reach + 0.01],
                },
            )
        )
    out = report(data)
    assert len(out) == 9 and sum(x["primary"] for x in out) == 3
    for v in out:
        assert v["lower_pp"] == pytest.approx(8)
        assert v["upper_pp"] == pytest.approx(12)
        if v["primary"]:
            assert v["holm_p"] == pytest.approx(6 / 1024)
    with pytest.raises(ValueError):
        report(data[:-1])


def test_live_cannot_skip_training(tmp_path, monkeypatch):
    p = tmp_path / "unused"
    p.write_text("not-a-credential")
    monkeypatch.setattr(
        "sys.argv",
        [
            "study.py",
            "live",
            str(tmp_path / "campaign"),
            "--stage",
            "F4",
            "--limit",
            "1",
            "--inventory",
            str(p),
            "--key",
            str(p),
            "--known-hosts",
            str(p),
        ],
    )
    with pytest.raises(ValueError, match="start F0"):
        main()
