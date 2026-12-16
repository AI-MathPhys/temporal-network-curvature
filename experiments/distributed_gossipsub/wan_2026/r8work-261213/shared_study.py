"""Eight-host study. No provisioning or billing API. Default command is offline."""

import argparse
from shared_rule import eligible
import csv
import itertools
import json
import statistics
from collections import Counter
from pathlib import Path

from core import controller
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
    code = [*sorted((BASE / "core").glob("*.py")), Path(__file__)]
    return {
        "design_sha": digest(json.dumps([cfg, rows], sort_keys=True).encode()),
        "worker_sha": sha(BIN),
        "scripts": {p.name: sha(p) for p in code},
        "programme": cfg["programme"],
    }


def estimate(rows, hosts=8, rate=64/672):
    # Private TX measured per two-VM trial, extrapolated for mesh degree 6 at 128.
    tx = {16: 0.01243, 32: 0.02877, 64: 0.06776, 128: 0.06776 * 2 * 1.5}
    raw = sum(tx[r["n_nodes"]] for r in rows)
    costs = {}
    for scenario, seconds, setup, traffic in [
        ("low", 50, 0.5, 1.5),
        ("central", 55, 0.75, 2),
        ("high", 65, 1, 3),
    ]:
        hours = len(rows) * seconds / 3600 + setup
        gib = raw * traffic
        costs[scenario] = {
            "seconds_per_trial": seconds,
            "setup_hours": setup,
            "hours": hours,
            "transfer_gib": gib,
            "compute_usd": hours * rate * hosts,
            "transfer_usd": gib * 0.01,
            "total_usd": hours * rate * hosts + gib * 0.01,
        }
    return {
        "trials": len(rows),
        "publications": sum(r["scheduled_messages"] for r in rows),
        "stages": dict(Counter(r["stage"] for r in rows)),
        "minimum_hours": len(rows) * 40 / 3600,
        "minimum_compute_usd": len(rows) * 40 / 3600 * rate * hosts,
        "rate_usd_host_hour": rate,
        "scenarios": costs,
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
        and eligible(summary)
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
    observed = abs(sum(ds))
    return sum(
        abs(sum(x * y for x, y in zip(ds, s))) >= observed - 1e-12
        for s in itertools.product([-1, 1], repeat=len(ds))
    ) / 2 ** len(ds)


def report(data):
    cells = {}
    for row, s in data:
        if row["requires_prediction_lock"] and row["schedule"] in ARMS:
            cells.setdefault((row["stage"], row["val_cap"]), {}).setdefault(
                row["replicate"], {}
            )[row["schedule"]] = s
    out = []
    for (stage, k), blocks in cells.items():
        check(
            len(blocks) == 10 and all(set(b) == set(ARMS) for b in blocks.values()),
            "incomplete cell",
        )
        for arm in ARMS[:-1]:
            pairs = [(b["curvature_guided"], b[arm]) for b in blocks.values()]
            ds = [a["deadline_reach"] - b["deadline_reach"] for a, b in pairs]
            out.append(
                {
                    "stage": stage,
                    "capacity": k,
                    "control": arm,
                    "pairs": len(ds),
                    "wins": sum(x > 0 for x in ds),
                    "mean_gain_pp": 100 * statistics.mean(ds),
                    "control_pct": 100
                    * statistics.mean(b["deadline_reach"] for a, b in pairs),
                    "guided_pct": 100
                    * statistics.mean(a["deadline_reach"] for a, b in pairs),
                    "lower_pp": 100
                    * statistics.mean(
                        a["deadline_interval"][0] - b["deadline_interval"][1]
                        for a, b in pairs
                    ),
                    "upper_pp": 100
                    * statistics.mean(
                        a["deadline_interval"][1] - b["deadline_interval"][0]
                        for a, b in pairs
                    ),
                    "p": exact(ds),
                    "primary": stage == "F4" and k == 1,
                }
            )
    running = 0
    primary = sorted((r for r in out if r["primary"]), key=lambda r: r["p"])
    check(len(primary) == 3, "primary family incomplete")
    for i, r in enumerate(primary):
        running = max(running, min(1, (3 - i) * r["p"]))
        r["holm_p"] = running
    return out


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
    parser.add_argument("--scope", choices=["full", "focused"], default="full")
    parser.add_argument("--stage", choices=["F0", "F1", "F2", "F3", "F4"])
    for arg in ["key", "inventory", "known-hosts"]:
        parser.add_argument("--" + arg, type=Path)
    parser.add_argument("--lock-sha256")
    parser.add_argument("--limit", type=int)
    a = parser.parse_args()
    cfg, rows = design(a.scope)
    root = a.folder
    if a.action == "plan":
        export(root, cfg, rows)
        return
    meta = metadata(cfg, rows)
    amendment = read(root / "amendment.json")
    check(sha(root/"campaign.json") == amendment["original_campaign_sha256"], "original campaign changed")
    check(all(sha(root/k/"checksums.json")==v for k,v in amendment["first_six"].items()), "initial trials changed")
    check(all(sha(BASE/k)==v for k,v in amendment["code"].items()), "amended code changed")
    original = read(root / "campaign.json")
    import study
    check(original == {**study.metadata(cfg,rows), "inventory_sha":original["inventory_sha"], "hosts_sha":original["hosts_sha"]}, "original plan changed")
    meta.update(amendment_sha256=sha(root / "amendment.json"))
    marker = root / "shared_campaign.json"
    if a.action == "live":
        check(
            a.stage
            and a.limit
            and 0 < a.limit <= len(rows)
            and all(p and p.is_file() for p in [a.key, a.inventory, a.known_hosts]),
            "need explicit stage, positive limit, key, inventory and pinned host keys",
        )
        root.mkdir(parents=True, exist_ok=True)
        meta.update(inventory_sha=sha(a.inventory), hosts_sha=sha(a.known_hosts))
        if not marker.exists():
            check(
                a.stage == "F1" and meta["inventory_sha"]==original["inventory_sha"] and meta["hosts_sha"]==original["hosts_sha"], "wrong amendment starting conditions"
            )
            write(marker, meta)
    else:
        saved = read(marker)
        meta.update(inventory_sha=saved["inventory_sha"], hosts_sha=saved["hosts_sha"])
    check(read(marker) == meta, "campaign changed")
    lockpath = root / "predictions.json"
    final = a.action == "report" or (a.action == "live" and a.stage >= "F2")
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
        print(json.dumps(report(data), indent=2))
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
            print(r["run_id"], s["max_clock_ms"], flush=True)


if __name__ == "__main__":
    main()
