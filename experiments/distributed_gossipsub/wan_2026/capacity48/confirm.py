"""Prospective replication. All entry points here are offline."""

import argparse
import itertools
import math
import random
from pathlib import Path
from statistics import mean

import pilot
from analysis import extract, report, require
from core.design import topology, write
from pilot import BASE, fingerprint, read

LOCK = BASE / "confirmation"
FLEETS = ("F1", "F2", "F3")
RULE = {
    "joint_wins_required": 17,
    "planned_blocks": 24,
    "minimum_complete_per_fleet": 7,
    "maximum_absolute_unlimited_mean_gap_pp": 1,
    "alpha": 0.05,
}


def design():
    original = pilot.verify()
    rng = random.Random(20261217144)
    plans = {}
    for number, fleet in enumerate(FLEETS):
        rows = []
        for block in range(1, 9):
            cells = sorted(
                (r for r in original if r["block"] == block),
                key=lambda r: (r["schedule"], r["val_cap"]),
            )
            rng.shuffle(cells)
            seed = number * 8 + block
            for cell in cells:
                row = dict(
                    cell,
                    order=len(rows) + 1,
                    run_id=f"cf_{fleet}_b{block:02}_{cell['schedule']}_k{cell['val_cap']}",
                    topology_seed=144121700 + seed,
                    schedule_seed=144221700 + seed,
                )
                row["graph_sha256"] = fingerprint(topology(row))
                rows.append(row)
        plans[fleet] = {
            "protocol": "capacity-confirm-v1",
            "fleet": fleet,
            "pilot_sha256": fingerprint(pilot.plan()),
            "decision": RULE,
            "trials": rows,
        }
    return plans


def verify():
    plans = read(LOCK / "plan.json")
    require(
        plans == design()
        and fingerprint(plans) == (LOCK / "plan.sha256").read_text().strip(),
        "confirmation plan changed",
    )
    return plans


def selected(consent):
    if consent == "RUN-48-USD3":
        pilot.verify()
        return pilot.plan()
    for f in FLEETS:
        if consent == f"RUN-{f}-USD3":
            return verify()[f]
    raise ValueError("unknown paid batch")


def tail(n, k, p):
    return sum(math.comb(n, x) * p**x * (1 - p) ** (n - x) for x in range(k, n + 1))


def evaluate(metrics):
    require(set(metrics) == set(FLEETS), "three cohorts required")
    primary = {}
    strict = {}
    incomplete = []
    for f in FLEETS:
        for field, output in (("eligible", primary), ("strict", strict)):
            result = report(metrics[f], field)
            del result["advance"]  # the pilot feasibility screen has no role here
            output[f] = result
        if primary[f]["complete"] < RULE["minimum_complete_per_fleet"]:
            incomplete.append(f)
    blocks = [b for r in primary.values() for b in r["blocks"]]
    wins = sum(r.get("both_wins", 0) for r in primary.values())
    n = RULE["planned_blocks"]
    p = tail(n, wins, 0.5)
    averages = (
        {k: mean(b[k] for b in blocks) for k in blocks[0] if k != "block"}
        if blocks
        else {}
    )
    gates = {
        "enough_blocks": not incomplete,
        "joint_reversal": wins >= RULE["joint_wins_required"] and p <= RULE["alpha"],
        "positive_means_each_fleet": all(
            r["complete"] and min(r["mean_pp"][k] for k in ("gain1", "gain2")) > 0
            for r in primary.values()
        ),
        "positive_clock_lower_means": bool(blocks)
        and min(averages["lower1"], averages["lower2"]) > 0,
        "unlimited_control": bool(blocks)
        and abs(averages["unlimited_A_minus_B"])
        <= RULE["maximum_absolute_unlimited_mean_gap_pp"],
    }
    return {
        "status": "insufficient"
        if incomplete
        else ("confirmed" if all(gates.values()) else "not_confirmed"),
        "gates": gates,
        "joint_wins": wins,
        "planned": n,
        "complete": len(blocks),
        "one_sided_p": p,
        "mean_pp": averages,
        "primary": primary,
        "strict": strict,
    }


def session(root, plan):
    lock = read(root / "lock.json")
    require(lock["plan"] == fingerprint(plan), "wrong fleet, pilot, or altered lock")
    cleanup = read(root / "cleanup.json")
    require(
        cleanup["verified_empty"] is True and cleanup["prefix"] == lock["prefix"],
        "cleanup not verified",
    )
    metrics = [extract(root / r["run_id"], r, lock["binary"]) for r in plan["trials"]]
    return {
        "fleet": plan["fleet"],
        "lock": lock,
        "finished": cleanup["utc_epoch"],
        "trials": metrics,
    }


def combine(sessions):
    require(tuple(s["fleet"] for s in sessions) == FLEETS, "wrong fleet order")
    locks = [s["lock"] for s in sessions]
    require(len({r["prefix"] for r in locks}) == 3, "reused deployment")
    require(
        len({(r["commit"], r["binary"]) for r in locks}) == 1,
        "source or worker changed",
    )
    require(
        all(r["lock"]["created"] < r["finished"] for r in sessions)
        and all(
            a["finished"] < b["lock"]["created"]
            for a, b in itertools.pairwise(sessions)
        ),
        "overlap or invalid time",
    )
    return {
        "analysis": evaluate({s["fleet"]: s["trials"] for s in sessions}),
        "sessions": sessions,
    }


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(required=True, dest="action")
    sub.add_parser("verify")
    smoke = sub.add_parser("smoke")
    smoke.add_argument("consent")
    smoke.add_argument("root", type=Path)
    audit = sub.add_parser("audit")
    audit.add_argument("consent")
    audit.add_argument("root", type=Path)
    combine_cmd = sub.add_parser("analyze")
    combine_cmd.add_argument("roots", type=Path, nargs=3)
    combine_cmd.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.action == "verify":
        plans = verify()
        print("Confirmed plan digest", fingerprint(plans))
        print("Locked assignments", sum(len(p["trials"]) for p in plans.values()))
        for p in (0.5, 0.7, 0.75, 0.8, 0.85):
            print(f"P(win)={p:.2f}  P(17+ joint wins)={tail(24, 17, p):.5f}")
    elif args.action == "smoke":
        plan = selected(args.consent)
        require("fleet" in plan, "confirmation only")
        args.root.mkdir(parents=True, exist_ok=False)
        for row in plan["trials"][:6]:
            s = pilot.trial(
                args.root / row["run_id"],
                pilot.CFG,
                row,
                pilot.BINARY,
                phases=pilot.PHASES[row["schedule"]],
                short=True,
            )
            require(
                s["mode"] == "loopback_rehearsal"
                and not s["quality_ok"]
                and s["mesh_connected"]
                and s["counts"].get("published") == 48,
                "invalid local rehearsal",
            )
            print("Loopback verified", row["run_id"], flush=True)
    elif args.action == "audit":
        plan = selected(args.consent)
        require("fleet" in plan, "confirmation only")
        write(args.root / "session.json", session(args.root, plan))
        print("Verified all 48 assignments for", plan["fleet"])
    else:
        plans = verify()
        sessions = [
            session(root, plans[f]) for f, root in zip(FLEETS, args.roots, strict=True)
        ]
        result = combine(sessions)
        write(args.output, result)
        print(result["analysis"]["status"])


if __name__ == "__main__":
    main()
