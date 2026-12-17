"""Recompute from raw logs. Missing or ineligible runs never become zeros."""

import json
import sys
from pathlib import Path
from statistics import mean

import pilot
from core.controller import records, summarize
from core.design import digest, schedule, topology, write
from pilot import CFG, PHASES, read, verify


def require(cond, reason):
    if not cond:
        raise ValueError(reason)


def extract(path, row, binary, live=True):
    m = read(path / "manifest.json")
    names = {f"{i}.jsonl.gz" for i in range(8)}
    required = names | {"manifest.json", "summary.json", "resources.json", "post.json"}
    sums = read(path / "checksums.json")
    require(required <= sums.keys(), "missing checksum")
    for name in required:
        require(digest((path / name).read_bytes()) == sums[name], "checksum mismatch")
    require({p.name for p in path.glob("*.jsonl.gz")} == names, "worker inventory")
    mode = "digitalocean_live" if live else "loopback_rehearsal"
    expected = row if live else dict(row, execution_mode=mode, status="rehearsal_only")
    require(
        m["trial"] == expected and m["mode"] == mode and m["worker"] == binary,
        "assignment mismatch",
    )
    require(
        m["start"]["Schedule"] == schedule(CFG, row, PHASES[row["schedule"]])
        and m["start"]["Duration"] == 20000000000
        and m["start"]["Drain"] == 5000000000,
        "send plan mismatch",
    )
    require(
        m["manifest"]["Edges"] == [list(x) for x in topology(row)], "overlay mismatch"
    )
    for i, s in enumerate(m["specs"]):
        require(
            s
            == {
                "IP": f"10.77.1.{i + 1}" if live else "127.0.0.1",
                "Slot": i,
                "Workers": 8,
                "Nodes": 32,
                "D": 4,
                "K": row["val_cap"],
                "Window": 20,
                "Size": 512,
                "Publishers": 16,
                "Topic": "tnc-" + row["run_id"],
            },
            "incorrect worker specification",
        )
    result = summarize(path, CFG)
    require(
        read(path / "summary.json") == json.loads(json.dumps(result)),
        "summary does not match logs",
    )
    counts = result["counts"]
    eligible = (
        live
        and result["clock_ok"]
        and result["max_drift_ns"] <= 1000000
        and result["phase_median_ms"] <= 1
        and result["phase_p95_ms"] <= 3
        and result["mesh_connected"]
        and counts.get("published") == 800
        and all(counts.get(k, 0) == 0 for k in ("failed", "clock_violation", "drops"))
    )
    strict = all(h["median_ms"] <= 1 and h["p95_ms"] <= 3 for h in result["host_stats"])
    require(result["quality_ok"] == bool(eligible and strict), "quality mismatch")
    shadow = [0, 0]
    timely = 0
    seen = set()
    sent = {}
    offers = []
    for _, peer in records(path):
        for e in peer["events"] or []:
            if e["Kind"] == "attempt":
                sent[e["ID"]] = e["Sent"]
            if e["Kind"] in ("accept", "reject"):
                offers.append(e)
    for e in offers:
        key = (e["Peer"], e["ID"])
        require(
            key not in seen and sent[e["ID"]] == e["Sent"], "ambiguous validator event"
        )
        seen.add(key)
        latency = e["At"] - e["Sent"]
        if latency <= 140000000:
            timely += int(e["Kind"] == "accept")
            if row["val_cap"] == 0:
                for k in (1, 2):
                    shadow[k - 1] += int(e["Rank"] <= k)
    scale = 100 / 24800
    return {
        "run": row["run_id"],
        "block": row["block"],
        "arm": row["schedule"] + str(row["val_cap"]),
        "eligible": eligible,
        "strict": result["quality_ok"],
        "host_timing_ok": strict,
        "p95_ms": result["phase_p95_ms"],
        "clock_ms": result.get("max_clock_ms"),
        "offers": len(seen),
        "rejected": counts.get("reject", 0),
        "timely_admitted": timely,
        "eventual_pct": result["unique"] * scale,
        "pct": result["deadline_reach"] * 100,
        "low": result["deadline_interval"][0] * 100,
        "high": result["deadline_interval"][1] * 100,
        "shadow_pct": [v * scale for v in shadow] if not row["val_cap"] else None,
    }


def report(metrics, field="eligible"):
    blocks = []
    for b in range(1, 9):
        selected = [m for m in metrics if m["block"] == b and m[field]]
        rows = {m["arm"]: m for m in selected}
        require(len(rows) == len(selected), "duplicate arm")
        if set(rows) != {"A0", "B0", "A1", "B1", "A2", "B2"}:
            continue
        a, h = rows["A0"], rows["B0"]
        blocks.append(
            {
                "block": b,
                "unlimited_A_minus_B": a["pct"] - h["pct"],
                "gain1": rows["A1"]["pct"] - rows["B1"]["pct"],
                "gain2": rows["B2"]["pct"] - rows["A2"]["pct"],
                "lower1": rows["A1"]["low"] - rows["B1"]["high"],
                "lower2": rows["B2"]["low"] - rows["A2"]["high"],
                "shadow1": a["shadow_pct"][0] - h["shadow_pct"][0],
                "shadow2": h["shadow_pct"][1] - a["shadow_pct"][1],
            }
        )
    if not blocks:
        return {"complete": 0, "advance": False, "blocks": []}
    means = {key: mean(x[key] for x in blocks) for key in blocks[0] if key != "block"}
    wins = sum(x["gain1"] > 0 and x["gain2"] > 0 for x in blocks)
    advance = (
        len(blocks) >= CFG["min_complete"]
        and wins / len(blocks) >= CFG["min_fraction"]
        and min(means["gain1"], means["gain2"]) >= CFG["min_gain_pp"]
        and min(means[k] for k in ("lower1", "lower2", "shadow1", "shadow2")) > 0
    )
    return {
        "complete": len(blocks),
        "both_wins": wins,
        "mean_pp": means,
        "advance": advance,
        "blocks": blocks,
    }


def audit(root, live=True):
    plan = verify()
    if live:
        lock = read(root / "lock.json")
        require(lock["plan"] == pilot.fingerprint(pilot.plan()), "lock changed")
        binary = lock["binary"]
    else:
        plan = plan[:6]
        binary = read(root / plan[0]["run_id"] / "manifest.json")["worker"]
    metrics = []
    for row in plan:
        path = root / row["run_id"]
        metrics.append(extract(path, row, binary, live))
    return {
        "mode": "live" if live else "rehearsal",
        "trials": metrics,
        "primary": report(metrics),
        "original_strict": report(metrics, "strict"),
    }


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("live", "rehearsal"):
        raise SystemExit("analysis.py live|rehearsal DIRECTORY")
    root = Path(sys.argv[2])
    result = audit(root, sys.argv[1] == "live")
    write(root / "analysis.json", result)
    print(
        "Audited",
        len(result["trials"]),
        "runs. Complete blocks",
        result["primary"]["complete"],
    )
