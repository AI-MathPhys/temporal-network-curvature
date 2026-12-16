import json
from collections import Counter
from pathlib import Path

import numpy as np
import pytest

from experiments.distributed_gossipsub.digitalocean.controller import (
    check_clock,
    remote,
    summarize,
)
from experiments.distributed_gossipsub.digitalocean.design import (
    HOSTS,
    design,
    schedule,
    topology,
)
from experiments.distributed_gossipsub.digitalocean.model import load_result, optimize


def test_mesh_requires_paths_in_both_directions():
    from experiments.distributed_gossipsub.digitalocean.controller import connected

    addrs = ["/p2p/a", "/p2p/b", "/p2p/c"]
    assert connected(addrs, [{"0": ["b"], "2": ["a"]}, {"1": ["c"]}])
    assert not connected(addrs, [{"0": ["b"], "2": ["b"]}, {"1": ["c"]}])
    assert not connected(addrs, [{"0": ["b"]}, {"1": ["a"]}])


def test_matching_across_hosts():
    ids = set()
    seeds = set()
    for name, count in [("primary", 739), ("robust", 589)]:
        cfg, rows = design(name)
        assert len(rows) == count
        assert not seeds.intersection(r["topology_seed"] for r in rows)
        seeds.update(r["topology_seed"] for r in rows)
        blocks = {}
        for r in rows:
            assert r["run_id"] not in ids
            ids.add(r["run_id"])
            n = r["n_nodes"]
            hosts = HOSTS[r["layout"]]
            assert len(hosts) == (8 if name == "robust" else 2)
            assert set(hosts) == set(r["site_pair"].split("|"))
            assert n % len(hosts) == 16 % len(hosts) == 0
            e = topology(r)
            assert e == blocks.setdefault(r["block_id"], e)
            assert all(a < b < n for a, b in e)
            assert len({p for pair in e for p in pair}) == n
            if r["schedule"] == "curvature_guided":
                with pytest.raises(ValueError):
                    schedule(cfg, r)
            events = schedule(cfg, r, list(range(16)))
            assert Counter(p for t, p in events) == {i: 50 for i in range(16)}
            assert 0 <= events[0][0] <= events[-1][0] < 20_000_000_000
    assert len(ids) == 1328


def test_clock():
    base = "192.0.2.10,9,1792095447.918149107,0.000009140,-0.000005161,0.000005161,-0.051,-0.543,0.713,0.000028311,0.000129153,2.0,Normal"
    for report in [base, "C000020A," + base]:
        assert check_clock(report) == pytest.approx(0.1524485)
    for report in [
        base.replace("Normal", "Not synchronised"),
        base.replace("0.000009140", "nan"),
        "",
    ]:
        with pytest.raises(ValueError):
            check_clock(report)


def test_directional_optimizer():
    cfg, _ = design("robust")
    opt = cfg["optimizer"]
    opt.update(random_starts=1, training_scenarios=10, evaluation_scenarios=12)
    # Every staggered message lands in the same window at this receiver.
    blocks = np.tile((400 - 25 * np.arange(16)) % 400, (10, 32, 1)).astype(float)
    for i in range(16):
        blocks[:, i, i] = np.nan
    fit = optimize(blocks, cfg)
    pred = fit["predicted_overflow"]
    assert pred["staggered"]["2"] > 0.8
    assert pred["curvature_guided"]["2"] < 0.02
    assert all(t % 5 == 0 and 0 <= t < 400 for t in fit["phases_ms"])
    assert fit["missing_rate_excluding_self"] == 0


def test_inventory_rejected_before_ssh(tmp_path):
    inventory = tmp_path / "bad.json"
    inventory.write_text(
        json.dumps(
            [
                {"public": "127.0.0.1", "private": "10.0.0.1", "region": r}
                for r in HOSTS["primary"]
            ]
        )
    )
    with pytest.raises(ValueError, match="invalid or duplicate"):
        remote("primary", inventory, Path("missing"), Path("missing"))


def test_missing_log_never_passes(tmp_path):
    cfg, rows = design("primary")
    m = {
        "mode": "loopback_rehearsal",
        "trial": rows[0],
        "specs": [{}, {}],
        "start": {"Schedule": schedule(cfg, rows[0])},
    }
    (tmp_path / "manifest.json").write_text(json.dumps(m))
    (tmp_path / "checksums.json").write_text("{}")
    with pytest.raises(ValueError, match="corrupt"):
        load_result(tmp_path, rows[0], "")
    with pytest.raises(ValueError, match="incomplete"):
        summarize(tmp_path, cfg)


def test_account_preflight_distinguishes_quotas():
    from experiments.distributed_gossipsub.digitalocean.access import describe

    replies = {
        "/account": {"account": {"status": "active", "droplet_limit": 6}},
        "/droplets?per_page=1": {"meta": {"total": 2}},
        "/account/keys?per_page=200": {"ssh_keys": [{"id": 3}]},
        "/sizes?per_page=200&page=1": {
            "sizes": [
                {
                    "slug": "c-4",
                    "available": True,
                    "memory": 8192,
                    "vcpus": 4,
                    "disk": 50,
                    "price_hourly": 0.125,
                    "regions": HOSTS["robust"],
                }
            ]
        },
    }
    assert describe(replies.__getitem__)["advertised_layouts"] == {
        "primary": True,
        "robust": False,
        "transfer": True,
    }


def test_no_local_result_can_be_frozen(tmp_path):
    from experiments.distributed_gossipsub.digitalocean.design import digest, write

    _, rows = design("primary")
    write(tmp_path / "summary.json", {"quality_ok": True, "run": rows[0]["run_id"]})
    write(
        tmp_path / "manifest.json",
        {
            "mode": "loopback_rehearsal",
            "trial": rows[0],
            "specs": [{}, {}],
            "worker": "same",
        },
    )
    for name in ["post.json", "resources.json", "0.jsonl.gz", "1.jsonl.gz"]:
        (tmp_path / name).touch()
    write(
        tmp_path / "checksums.json",
        {f.name: digest(f.read_bytes()) for f in tmp_path.iterdir()},
    )
    with pytest.raises(ValueError, match="invalid trial"):
        load_result(tmp_path, rows[0], "same")
    (tmp_path / "0.jsonl.gz").write_bytes(b"changed")
    with pytest.raises(ValueError, match="corrupt"):
        load_result(tmp_path, rows[0], "same")
