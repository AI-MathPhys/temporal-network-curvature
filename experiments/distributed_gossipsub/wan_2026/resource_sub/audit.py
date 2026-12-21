"""Verify three complete fleet archives, then report on a fixed block denominator."""

import csv
import sys
from pathlib import Path

import numpy as np

from freeze import deployment, read, verified
from protocol import RULE, assignments, bind, digest, write


def qualify(scores):
    # shape [3,8] with NaNs for incomplete blocks
    valid = np.isfinite(scores)
    passes = np.sum(scores >= RULE["sla"], axis=1)
    return {
        "passes": passes.tolist(),
        "total": int(passes.sum()),
        "qualifies": bool(
            min(valid.sum(axis=1)) >= RULE["minimum_complete_per_fleet"]
            and min(passes) >= RULE["minimum_pass_per_fleet"]
            and passes.sum() >= RULE["overall_pass"]
        ),
    }


def interval(m, draws):
    if not np.isfinite(m).any(axis=1).all():
        return None
    v = []
    for f in range(3):
        w = m[f, np.isfinite(m[f])]
        v.append(w[(draws[f, :, : len(w)] * len(w)).astype(int)].mean(axis=1))
    return np.quantile(np.mean(v, axis=0), [0.025, 0.975]).tolist()


def analyze(entries, grid):
    # Same block mask and resampling index for every paired comparison within an arm.
    rng = np.random.default_rng(20261220)
    draws = rng.random((3, RULE["bootstrap"], 8))
    out = {}
    for arm in ["T4", "T6"]:
        arms = {k: m.copy() for k, m in entries.items() if k[0] == arm}
        bad = np.logical_or.reduce([~np.isfinite(m[:, :, 0]) for m in arms.values()])
        for m in arms.values():
            m[bad] = np.nan
        resources = grid["budgets" if arm == "T4" else "rates"]
        table = {}
        minimum = {}
        optimistic = {}
        for (_, p, l), m in sorted(arms.items()):
            nominal, lower, upper = m.transpose(2, 0, 1)
            results = [qualify(t) for t in (nominal, lower, upper)]
            delta = arms[arm, "guided", l][:, :, 0] - nominal
            table[p + "_" + l] = {
                "nominal": results[0],
                "certain": results[1],
                "possible": results[2],
                "mean": float(np.nanmean(nominal))
                if np.isfinite(nominal).any()
                else None,
                "interval": interval(nominal, draws),
                "guided_minus_policy_ci": interval(delta, draws),
                "guided_minus_policy": float(np.nanmean(delta))
                if np.isfinite(delta).any()
                else None,
            }
            if l == "free":
                continue
            for idx, d in [(1, minimum), (2, optimistic)]:
                if results[idx]["qualifies"]:
                    d[p] = min(resources[l], d.get(p, float("inf")))
        control = all(
            t["certain"]["qualifies"] for k, t in table.items() if k.endswith("_free")
        )
        savings = {}
        for p in sorted({k[1] for k in arms} - {"guided"}):
            # Count a robust win only if baseline also has an observed passing high level.
            if control and "guided" in minimum and p in minimum:
                savings[p] = 1 - minimum["guided"] / optimistic[p]
            else:
                savings[p] = None
        out[arm] = {
            "complete": (~bad).sum(axis=1).tolist(),
            "table": table,
            "minimum_tested_certain": minimum,
            "minimum_tested_possible": optimistic,
            "robust_grid_saving": savings,
            "control_ok": control,
        }
    return out


def audit(plan_file, expected_hash, roots, out):
    plan = read(plan_file)
    if (
        digest(plan_file.read_bytes()) != expected_hash
        or plan["rule"] != RULE
        or len(roots) != 3
    ):
        raise ValueError("wrong lock or fleet count")
    grid = plan["grid"]
    cfg = grid["cfg"]
    data = {}
    seen = {plan["source"]["prefix"]}
    last = plan["source"].get("finished", plan["source"]["created"])
    commit = None
    rows = []
    for f, root in enumerate(roots, 1):
        lock = deployment(root)
        end = read(root / "cleanup.json")
        commit = commit or lock["commit"]
        if (
            lock["fleet"] != f
            or lock["plan"] != expected_hash
            or lock["prefix"] in seen
            or lock["commit"] != commit
            or lock["binary"] != plan["source"]["binary"]
            or not last < lock["created"] < end["finished"]
            or lock["prefix"] != end["prefix"]
            or end["verified_empty"] is not True
        ):
            raise ValueError("fleet provenance")
        seen.add(lock["prefix"])
        last = end["finished"]
        want = [bind(r, grid) for r in assignments(f)]
        if [r for r in plan["rows"] if r["fleet"] == f] != want or {
            p.name for p in root.iterdir() if p.is_dir()
        } != {r["run_id"] for r in want}:
            raise ValueError("assignment mismatch or interrupted deployment")
        previous = 0
        for r in want:
            s = verified(root / r["run_id"], r, cfg, lock["binary"])
            epoch = read(root / r["run_id"] / "manifest.json")["start"]["T0"]
            if not max(previous, lock["created"] * 1e9) < epoch < end["finished"] * 1e9:
                raise ValueError("out-of-order trials")
            previous = epoch
            key = (r["arm"], r["schedule"], r["level"])
            m = data.setdefault(key, np.full((3, 8, 3), np.nan))
            if s["quality_ok"]:
                m[f - 1, r["block"] - 1] = [
                    s["deadline_reach"],
                    *s["deadline_interval"],
                ]
            rows.append(
                dict(
                    run=r["run_id"],
                    valid=s["quality_ok"],
                    reach=s["deadline_reach"],
                    lower=s["deadline_interval"][0],
                    upper=s["deadline_interval"][1],
                    **{
                        k: s["counts"].get(k, 0)
                        for k in (
                            "carry",
                            "pulses",
                            "fresh",
                            "backlogged",
                            "unfinished",
                            "queue_wait_ns",
                            "target_collisions",
                        )
                    },
                )
            )
    out.mkdir(exist_ok=False)
    write(out / "comparison.json", analyze(data, grid))
    with (out / "trials.csv").open("x", newline="") as fp:
        w = csv.DictWriter(fp, fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    audit(
        Path(sys.argv[1]),
        sys.argv[2],
        list(map(Path, sys.argv[3:6])),
        Path(sys.argv[6]),
    )
