import numpy as np
from core.design import ARMS, design, schedule
from core.geography import breakdown, interval, route_counts
from core.model import delay_aware
from rehearse import simulated


def test_actual_slot_mapping_and_deadlines():
    cfg, rows = design()
    assert cfg["sites"] == ["sfo2", "nyc1", "sgp1", "lon1"]
    assert cfg["infrastructure"]["hosts"] == cfg["sites"] * 2
    r = next(r for r in rows if r["stage"] == "F4" and r["schedule"] == "staggered")
    plan = schedule(cfg, r)
    mid = next(i + 1 for i, (_, p) in enumerate(plan) if p == 10)
    seen = {
        (i, mid): (v, 0)
        for i, v in [(0, 140000000), (4, 140000001), (8, 200000000), (12, 200000001)]
    }
    routes = route_counts(cfg, 128, plan, seen)
    assert len(routes) == 16
    assert routes["sgp1->sfo2"] == dict(total=6400, by140=1, by200=3, observed=4)
    assert routes["sgp1->sgp1"]["total"] == 6200
    assert sum(c["total"] for c in routes.values()) == 101600
    d = breakdown({"block": {arm: {"routes": routes} for arm in ARMS}})
    assert d["singapore_cross"]["staggered"]["opportunities"] == 38400
    assert d["other_routes"]["staggered"]["opportunities"] == 63200
    assert d["all_routes"]["delay_aware"]["by140_pct"] == 100 / 101600
    assert d["all_routes"]["delay_aware"]["observed_pct"] == 400 / 101600


def test_missing_and_ties():
    assert interval([3] * 60) == [3, 3]
    assert interval([1]) is None
    assert interval([1, 2, -1]) == interval([1, 2, -1])
    assert breakdown({}) == {}


def test_independent_competitor():
    cfg, _ = design()
    x = simulated()
    assert np.nanmax(x) > 140
    cfg["optimizer"]["random_starts"] = 1
    vector = delay_aware(x, cfg)
    cfg["validator_window_ms"] = 50
    cfg["optimizer"]["target_capacity"] = 5
    cfg["deadline_ms"] = 200
    assert vector == delay_aware(x, cfg)
