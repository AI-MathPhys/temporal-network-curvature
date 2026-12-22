"""Audit the Singapore continuation without pooling separate deployments.

python -m results_1284.campaign_588.singapore.report F2/live F3a/live F3b/live analysis
"""

import argparse
import csv
from pathlib import Path

import numpy as np

from core.design import digest, write
from freeze import deployment, read, verified
from protocol import RULE, assignments, bind

PLAN = 'd07f35edbf575f5b1b7025339d9d95b9579c1774cd3ce5a871ef8960d2e45261'
STUDY = Path(__file__).resolve().parents[3]
LEVELS = ["low", "mid", "high", "free"]


def save(dest, records):
    with dest.open("x", encoding="utf8", newline="") as handle:
        w = csv.DictWriter(handle, fieldnames=records[0].keys())
        w.writeheader()
        w.writerows(records)


def compare(rows, f, label):
    # Validity is paired across the whole arm within one block.
    incomplete = {(r["arm"], r["block"]) for r in rows if not r["valid"] or (f == 3 and r["block"] == 6)}
    grouped = {}
    for row in rows:
        row["included"] = (row["arm"], row["block"]) not in incomplete
        grouped.setdefault((row["arm"], row["level"], row["policy"]), {})[
            row["block"]
        ] = row
    out = []
    for (arm, level, policy), trial in sorted(grouped.items()):
        expected = {"F2": range(1,9), "F3a": range(1,6), "F3b": range(7,9)}[label]
        assert set(expected) <= set(trial)
        good = [b for b in sorted(trial) if trial[b]["included"]]
        scores = np.array([trial[b]["timely_pct"] for b in good])
        guided = np.array(
            [grouped[arm, level, "guided"][b]["timely_pct"] for b in good]
        )
        diff = guided - scores
        record = {
            "fleet": label,
            "arm": arm,
            "resource": trial[expected[0]]["resource"],
            "policy": policy,
            "valid_blocks": len(good),
            "intact_blocks": len(expected),
        }
        record.update(
            mean_pct=None, guided_minus_policy_pp=None, lower95_pp=None, upper95_pp=None
        )
        if good:
            sample = np.random.default_rng(20261220 + f).integers(
                len(good), size=(RULE["bootstrap"], len(good))
            )
            lo, hi = np.percentile(diff[sample].mean(axis=1), [2.5, 97.5])
            record.update(
                mean_pct=round(float(scores.mean()), 4),
                guided_minus_policy_pp=round(float(diff.mean()), 4),
                lower95_pp=round(float(lo), 4) if len(good) >= 5 else None,
                upper95_pp=round(float(hi), 4) if len(good) >= 5 else None,
            )
        for key in ["timely", "conservative", "optimistic"]:
            record[key + "_passes"] = sum(
                trial[b][key + "_pct"] >= RULE["sla"] * 100 for b in good
            )
        record["passes_robustly"] = (
            record["conservative_passes"] >= RULE["minimum_pass_per_fleet"] if f == 2 else None
        )
        out.append(record)
    return out


def audit(root, f, plan, geography, label, start, end):
    src = deployment(root)
    assert src["fleet"] == f and src["plan"] == PLAN
    assert src["machine"] == "c-4" and src["regions"] == geography["sites"]
    assert (
        src["binary"] == plan["source"]["binary"]
        and src["analysis_group"] == "Singapore transfer"
    )
    assert (
        src["commit"]
        == read(root / "cleanup.json")["commit"]
        == (root / "workflow-commit.txt").read_text().strip()
    )
    assert src["created"] > plan["source"]["finished"]
    grid = plan["grid"]
    rows = [bind(r, grid) for r in assignments(f)]
    assert len(rows) == 192 and rows == [r for r in plan["rows"] if r["fleet"] == f]
    rows = rows[start:end]
    src["deployment"] = label
    assert src["commit"] == ("f0ff2f1b63e3de39b29ce2043ec7637071e64f4d" if start else "9a11567ead29316bb7aab5e67aaa36f6d5dff042")
    assert read(root/"cleanup.json")["revocation_requested"] is False
    assert {p.name for p in root.iterdir() if p.is_dir()} == {r["run_id"] for r in rows}
    results = []
    last = src["created"] * 1e9
    for index, r in enumerate(rows):
        path = root / r["run_id"]
        m = read(path / "manifest.json")
        t = m["start"]["T0"]
        assert last < t < src["finished"] * 1e9
        last = t
        s = verified(path, r, grid["cfg"], src["binary"])
        c = s["counts"]
        assert s["scheduled"] == 800 and s["workers"] == 4 and s["peers"] == 32
        assert s["run"] == r["run_id"]
        resource = (
            "uncapped"
            if r["level"] == "free"
            else grid["rates" if r["arm"] == "T6" else "budgets"][r["level"]]
        )
        results.append(
            {
                "fleet": label,
                "arm": r["arm"],
                "level": r["level"],
                "resource": resource,
                "policy": r["schedule"],
                "block": r["block"],
                "run": r["run_id"],
                "order": index + start + 1,
                "valid": s["quality_ok"],
                "mesh_connected": s["mesh_connected"],
                "sent": c.get("published", 0),
                "eligible": 24800,
                "received": s["unique"],
                "timely": c.get("on_time", 0),
                "timely_pct": 100 * s["deadline_reach"],
                "conservative_pct": 100 * s["deadline_interval"][0],
                "optimistic_pct": 100 * s["deadline_interval"][1],
                "clock_ms": s["max_clock_ms"],
                "worst_p95_ms": max(t["p95_ms"] for t in s["host_stats"]),
                "worst_median_ms": max(t["median_ms"] for t in s["host_stats"]),
                "drops": c.get("drops", 0),
                "rejected": c.get("reject", 0),
                "carry": c.get("carry", 0),
                "unfinished": c.get("unfinished", 0),
                "pulses": c.get("pulses", 0),
                "fresh_pulses": c.get("fresh", 0),
                "target_collisions": c.get("target_collisions", 0),
                "clock_violations": c.get("clock_violation", 0),
                "checksum_sha256": digest((path / "checksums.json").read_bytes()),
            }
        )
        if (index + 1) % 24 == 0:
            print(f"Fleet {f} verified {index + 1}/{len(rows)}", flush=True)
    src["compute_usd_upper_estimate"] = (src["finished"] - src["created"]) * 0.5 / 3600
    budget = sorted(root.glob("budget-*.json"))[-1]
    assert budget.name == ("budget-128.json" if label=="F3a" else "budget-191.json")
    src["tx_gib_latest_check"] = sum(read(budget)["tx"]) / 2**30
    src["setup_retries"] = len(list((root.parent / "unmeasured").glob("*")))
    src["trial_count"] = len(results)
    src["valid"] = sum(r["valid"] for r in results)
    src["max_clock_ms"] = max(r["clock_ms"] for r in results)
    src["max_host_p95_ms"] = max(r["worst_p95_ms"] for r in results)
    src["cleanup_verified"] = True
    return results, src


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("roots", nargs=3, type=Path)
    ap.add_argument("dest", type=Path)
    args = ap.parse_args()
    fleets = [(2,"F2",0,192),(3,"F3a",0,128),(3,"F3b",128,192)]
    p = STUDY / "confirmation" / "plan.json"
    geo = read(STUDY / "continuation" / "geography.json")
    assert digest(p.read_bytes()) == PLAN == geo["assignment_hash"]
    plan = read(p)
    assert RULE == plan["rule"] and plan["grid"]["cfg"]["deadline_ms"] == 140
    trials = []
    summaries = []
    deployments = []
    for (f,label,start,end), root in zip(fleets, args.roots, strict=True):
        data, receipt = audit(root, f, plan, geo, label, start, end)
        if deployments:
            prev = deployments[-1]
            assert prev["finished"] < receipt["created"]
            assert (
                prev["prefix"] != receipt["prefix"]
                and prev["binary"] == receipt["binary"]
            )
        deployments.append(receipt)
        summaries.extend(compare(data, f, label))
        trials.extend(data)
    assert [t["run"] for t in trials] == [r["run_id"] for r in plan["rows"] if r["fleet"] in (2,3)]
    assert len(set(t["run"] for t in trials)) == 384
    args.dest.mkdir(exist_ok=False, parents=True)
    save(args.dest / "trials.csv", trials)
    save(args.dest / "comparisons.csv", summaries)
    write(args.dest / "verification.json", deployments)
    print("Verified", len(trials), "assignments", flush=True)


if __name__ == "__main__":
    main()
