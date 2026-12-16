"""Eight-host study. No provisioning or billing API. Default command is offline."""

import argparse
import csv
import json
import statistics
from collections import Counter
from pathlib import Path

import numpy as np

from core import controller
from core.geography import interval, breakdown
from core.design import ARMS, design, digest, schedule, topology, write
from core.model import fit, sample_blocks

BASE = Path(__file__).resolve().parent
BIN = BASE / "worker-linux-amd64"


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(p):
    return digest(p.read_bytes())


def read(p):
    return json.loads(p.read_text())


def metadata(cfg, rows):
    code = [
        *sorted((BASE / "core").glob("*.py")),
        Path(__file__),
        BASE / "core" / "protocol_fabric_live.json",
    ]
    return {
        "design_sha": digest(json.dumps([cfg, rows], sort_keys=True).encode()),
        "worker_sha": sha(BIN),
        "scripts": {p.name: sha(p) for p in code},
        "programme": cfg["programme"],
    }


def estimate(rows):
    scenarios = {}
    for label, seconds, setup, mult in [
        ("typical", 50, 0.75, 1),
        ("buffered", 65, 1.0, 1.5),
    ]:
        hours = len(rows) * seconds / 3600 + setup
        tx = sum(0.075 if r["stage"] == "F1" else 0.361 for r in rows) * mult
        scenarios[label] = {
            "seconds_per_trial": seconds,
            "setup_hours": setup,
            "hours": hours,
            "transfer_gib": tx,
            "transfer_if_no_allowance_usd": tx * 0.01,
            "fleet": {
                sku: {
                    "hourly_usd": 8 * rate,
                    "compute_usd": 8 * rate * hours,
                    "no_allowance_total_usd": 8 * rate * hours + tx * 0.01,
                    "accrued_gib": 8 * hours * 5000 / 672,
                }
                for sku, rate in [("c-4", 0.125)]
            },
        }
    return {
        "trials": len(rows),
        "publications": sum(r["scheduled_messages"] for r in rows),
        "stages": dict(Counter(r["stage"] for r in rows)),
        "scenarios": scenarios,
        "note": "Planning estimates before tax. No rental, reservation or budget authorization.",
    }


def export(folder, cfg, rows):
    folder.mkdir(parents=True)
    for label, doc in [
        ("protocol", cfg),
        ("design", metadata(cfg, rows)),
        ("budget", estimate(rows)),
    ]:
        write(folder / (label + ".json"), doc)
    with (folder / "trials.csv").open("x", newline="") as f:
        w = csv.DictWriter(f, fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)
    write(folder / "SHA256.json", {p.name: sha(p) for p in folder.iterdir()})


def verify(root, row, cfg, meta, phases, deep=False):
    p = root / row["run_id"]
    files = read(p / "checksums.json")
    required = {"manifest.json", "post.json", "resources.json", "summary.json"} | {
        f"{i}.jsonl.gz" for i in range(8)
    }
    check(
        required <= files.keys() and all(sha(p / k) == files[k] for k in required),
        "missing or modified files",
    )
    m = read(p / "manifest.json")
    check(
        m["trial"] == row
        and m["worker"] == meta["worker_sha"]
        and m["mode"] == "digitalocean_live",
        "wrong trial",
    )
    check(
        m["start"]["Schedule"] == schedule(cfg, row, phases.get(row["schedule"]))
        and m["manifest"]["Edges"] == [list(x) for x in topology(row)],
        "wrong schedule or topology",
    )
    check(
        len(m["specs"]) == 8
        and all(
            x["K"] == row["val_cap"]
            and x["Window"] == 20
            and x["Slot"] == i
            and x["Workers"] == 8
            and x["Nodes"] == row["n_nodes"]
            for i, x in enumerate(m["specs"])
        ),
        "wrong deployment",
    )
    summary = read(p / "summary.json")
    check(
        summary["run"] == row["run_id"]
        and (summary["quality_ok"] or row["stage"] == "F4")
        and summary["scheduled"] == 800
        and summary["workers"] == 8,
        "quality gate failed, preserve for review",
    )
    if deep:
        check(
            json.loads(json.dumps(controller.summarize(p, cfg))) == summary,
            "summary mismatch",
        )
    return summary


def exact(ds):
    # Distribution of signed sums via subset sums. At most 2**60 counts.
    check(
        1 <= len(ds) <= 60 and all(type(d) is int and abs(d) <= 101600 for d in ds),
        "bad counts",
    )
    cutoff = abs(sum(ds))
    if cutoff == 0:
        return 1.0
    weights = [abs(d) for d in ds if d]
    limit = (sum(weights) - cutoff) // 2
    ways = np.zeros(limit + 1, dtype=np.uint64)
    ways[0] = 1
    for w in weights:
        if w <= limit:
            ways[w:] += ways[:-w].copy()
    return 2 * int(ways.sum()) / 2 ** len(weights)


def report(data):
    blocks = {}
    for r, s in data:
        if r["stage"] != "F4":
            continue
        b = blocks.setdefault(r["block_id"], {})
        check(r["schedule"] not in b, "duplicate policy")
        b[r["schedule"]] = s
    check(
        len(blocks) == 60 and all(set(b) == set(ARMS) for b in blocks.values()),
        "incomplete assignments",
    )
    excluded = {
        key: [a for a in ARMS if not b[a]["quality_ok"]] for key, b in blocks.items()
    }
    excluded = {k: v for k, v in excluded.items() if v}
    good = {k: b for k, b in blocks.items() if k not in excluded}
    out = []
    result = {
        "assigned": 60,
        "strict_complete": len(good),
        "failed_arms": excluded,
        "comparisons": out,
    }
    if not good:
        return result
    for ctrl in ARMS[:-1]:
        pairs = [(b[ARMS[-1]], b[ctrl]) for b in good.values()]
        diffs = [a["counts"]["on_time"] - b["counts"]["on_time"] for a, b in pairs]
        out.append(
            {
                "control": ctrl,
                "pairs": len(diffs),
                "wins": sum(d > 0 for d in diffs),
                "ties": diffs.count(0),
                "mean_gain_pp": statistics.mean(diffs) / 1016,
                "control_pct": statistics.mean(b["counts"]["on_time"] for a, b in pairs)
                / 1016,
                "guided_pct": statistics.mean(a["counts"]["on_time"] for a, b in pairs)
                / 1016,
                "clock_lower_pp": 100
                * statistics.mean(
                    a["deadline_interval"][0] - b["deadline_interval"][1]
                    for a, b in pairs
                ),
                "clock_upper_pp": 100
                * statistics.mean(
                    a["deadline_interval"][1] - b["deadline_interval"][0]
                    for a, b in pairs
                ),
                "bootstrap95_pp": interval([d / 1016 for d in diffs]),
                "paired_counts": dict(zip(good, diffs)),
                "p": exact(diffs),
            }
        )
    running = 0
    for i, r in enumerate(sorted(out, key=lambda row: row["p"])):
        running = max(running, min(1, (3 - i) * r["p"]))
        r["holm_p"] = running
    return result


def lockcheck(lock, expected, meta, cal):
    check(
        lock["metadata"] == meta and lock["training_files"] == cal,
        "training or executable changed",
    )
    check(set(lock["fit"]["phases"]) == set(ARMS), "missing policy")
    for ph in lock["fit"]["phases"].values():
        check(
            len(ph) == 16
            and all(isinstance(x, int) and x in range(0, 400, 5) for x in ph),
            "invalid phase",
        )
    check(
        lock["fit"]["phases"]["staggered"] == list(range(0, 400, 25)),
        "changed baseline",
    )
    check(
        digest(json.dumps(lock["fit"]["phases"], sort_keys=True).encode()) == expected,
        "phase mismatch",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["plan", "live", "freeze", "report"])
    parser.add_argument("folder", type=Path)
    parser.add_argument("--stage", choices=["F0", "F1", "F4"])
    for arg in ["key", "inventory", "known-hosts"]:
        parser.add_argument("--" + arg, type=Path)
    parser.add_argument("--lock-sha256")
    parser.add_argument("--limit", type=int)
    a = parser.parse_args()
    cfg, rows = design()
    root = a.folder
    if a.action == "plan":
        export(root, cfg, rows)
        return
    meta = metadata(cfg, rows)
    plan = BASE / "plan"
    check(
        all(sha(plan / k) == v for k, v in read(plan / "SHA256.json").items())
        and read(plan / "design.json") == meta,
        "frozen plan changed",
    )
    marker = root / "campaign.json"
    if a.action == "live":
        check(
            a.stage
            and a.limit
            and 0 < a.limit <= len(rows)
            and all(p and p.is_file() for p in [a.key, a.inventory, a.known_hosts]),
            "need explicit stage, positive limit, key, inventory and pinned host keys",
        )
        hosts = json.loads(a.inventory.read_text(encoding="utf-8-sig"))
        check(
            len(hosts) == 8
            and len({h["size"] for h in hosts}) == 1
            and hosts[0]["size"] == "c-4"
            and [h["region"] for h in hosts] == cfg["infrastructure"]["hosts"],
            "need eight matching dedicated workers",
        )
        root.mkdir(parents=True, exist_ok=True)
        meta.update(inventory_sha=sha(a.inventory), hosts_sha=sha(a.known_hosts))
        if not marker.exists():
            check(
                a.stage == "F0" and not any(root.iterdir()), "start F0 in empty folder"
            )
            write(marker, meta)
    else:
        saved = read(marker)
        meta.update(inventory_sha=saved["inventory_sha"], hosts_sha=saved["hosts_sha"])
    check(read(marker) == meta, "campaign changed")
    lockpath = root / "predictions.json"
    final = a.action == "report" or (a.action == "live" and a.stage == "F4")
    if not final:
        check(
            not lockpath.exists()
            and not any(
                (root / r["run_id"]).exists()
                for r in rows
                if r["requires_prediction_lock"]
            ),
            "training closed",
        )
    cal = {}
    data = []
    phases = {}
    todo = []
    for r in rows:
        if a.action == "live" and r["stage"] > a.stage:
            break
        if r["requires_prediction_lock"] and a.action == "freeze":
            break
        if r["requires_prediction_lock"] and not phases:
            check(
                sha(lockpath) == a.lock_sha256,
                "supply previously recorded phase lock hash",
            )
            lock = read(lockpath)
            lockcheck(lock, lock["vector_sha"], meta, cal)
            phases = lock["fit"]["phases"]
        path = root / r["run_id"]
        if not path.exists():
            check(
                a.action == "live" and r["stage"] == a.stage,
                "missing prerequisite trial",
            )
            todo.append(r)
        else:
            check(not todo, "out-of-order run")
            data.append((r, verify(root, r, cfg, meta, phases, a.action != "live")))
            if not r["requires_prediction_lock"]:
                cal[r["run_id"]] = sha(path / "checksums.json")
    if a.action == "freeze":
        blocks = sample_blocks(root, rows)
        check(blocks.shape == (450, 32, 16), "unexpected training shape")
        fitted = fit(blocks, cfg)
        write(
            lockpath,
            {
                "metadata": meta,
                "training_files": cal,
                "fit": fitted,
                "vector_sha": digest(
                    json.dumps(fitted["phases"], sort_keys=True).encode()
                ),
            },
        )
        print("Record SHA-256", sha(lockpath))
    elif a.action == "report":
        result = report(data)
        strict = {}
        for r, s in data:
            if r["stage"] == "F4" and r["block_id"] not in result["failed_arms"]:
                strict.setdefault(r["block_id"], {})[r["schedule"]] = s
        result["geography_descriptive"] = breakdown(strict)
        print(json.dumps(result, indent=2, allow_nan=False))
    elif todo:
        dep = controller.remote(
            "robust", a.inventory, a.key, BIN, known_hosts=a.known_hosts
        )
        for r in todo[: a.limit]:
            v = phases.get(r["schedule"])
            if r["requires_prediction_lock"]:
                check(sha(lockpath) == a.lock_sha256, "lock changed")
            controller.trial(root / r["run_id"], cfg, r, BIN, dep, phases=v)
            s = verify(root, r, cfg, meta, phases)
            print(r["run_id"], s["max_clock_ms"], s["quality_ok"], flush=True)


if __name__ == "__main__":
    main()
