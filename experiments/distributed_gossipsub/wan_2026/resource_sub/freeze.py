"""Calibration and deterministic replay. Only cleared F0 records may create a plan."""

import json
import sys
from pathlib import Path

import numpy as np

from core.controller import check_clock, records, summarize
from core.design import digest, schedule, topology, write
from core.model import delay_aware, optimize
from protocol import CFG, RULE, STATIC, assignments, bind

LEVELS = ("low", "mid", "high")


def read(p):
    return json.loads(p.read_text())


def verified(path, r, cfg, binary):
    m = read(path / "manifest.json")
    if m["mode"] != "digitalocean_live" or m["trial"] != r or m["worker"] != binary:
        raise ValueError("manifest not live or assignment changed")
    if m["start"]["Schedule"] != schedule(cfg, r, cfg["phases"][r["schedule"]]) or m[
        "manifest"
    ]["Edges"] != list(map(list, topology(r))):
        raise ValueError("unexpected timing or graph")
    for i, s in enumerate(m["specs"]):
        want = {
            "IP": "10.77.1." + str(i + 1),
            "Slot": i,
            "Workers": 4,
            "Nodes": 32,
            "D": 4,
            "K": 0,
            "KByPeer": r.get("slots", []),
            "ServiceRate": r.get("rate", 0),
            "WorkScans": 20 if r.get("rate") else 0,
            "Feedback": r["schedule"] == "feedback",
            "Nominal": cfg["nominal"] if r["schedule"] == "feedback" else [],
            "Window": 20,
            "Size": 512,
            "Publishers": 16,
            "Topic": "tnc-" + r["run_id"],
        }
        if s != want:
            raise ValueError("worker settings changed")
    hashes = read(path / "checksums.json")
    required = {
        "post.json",
        "manifest.json",
        "summary.json",
        "resources.json",
        *(f"{i}.jsonl.gz" for i in range(4)),
    }
    if not required <= set(hashes):
        raise ValueError("incomplete trial hashes")
    for name, h in hashes.items():
        if Path(name).name != name or digest((path / name).read_bytes()) != h:
            raise ValueError("changed log")
    summary = summarize(path, cfg)
    return summary


def traces(root, rows, kind):
    samples = []
    for r in rows:
        path = root / r["run_id"]
        events = read(path / "manifest.json")["start"]["Schedule"]
        x = np.full((50, 32, 16), np.nan)
        for _, node in records(path):
            for e in node["events"] or []:
                if e["Kind"] == kind:
                    cycle = events[e["ID"] - 1][0] // 400000000
                    x[cycle, node["peer"], e["Pub"]] = (e["At"] - e["Sent"]) / 1e6
        samples.append(x)
    return np.array(samples)


def fit_delay(root):
    x = traces(root, assignments(0)[:8], "accept")
    return delay_aware(x.reshape(-1, 32, 16), CFG)["phases_ms"]


def greedy(x, phases):
    # Finite replay. A slot's marginal is the count of windows reaching that rank.
    sent = np.arange(50)[None, :, None, None] * 400 + np.array(phases)
    windows = np.floor((x + sent) / 20)
    t, c, i, j = np.where(np.isfinite(x))

    # Keep receiver identity when counting the tail of the occupancy distribution.
    groups, hits = np.unique(
        np.stack([t, i, windows[t, c, i, j]], axis=1), axis=0, return_counts=True
    )
    tails = np.array(
        [
            np.bincount(groups[hits >= k, 1].astype(int), minlength=32)
            for k in range(1, 98)
        ]
    )
    cap = np.ones(32, dtype=int)
    path = {}
    total = int(tails[0].sum())
    for b in range(32, 97):
        path[b] = (cap.tolist(), float(total / x.shape[0] / 24800))
        gains = tails[cap, np.arange(32)]
        rx = gains.argmax()
        total += int(gains[rx])
        cap[rx] += 1
    return path


def fifo(x, phases):
    # x is [12,50,32,16] in ms at subscription. Missing jobs still miss the SLA.
    sent = np.broadcast_to(
        np.arange(50)[None, :, None, None] * 400 + np.array(phases), x.shape
    )

    def flat(v):
        return v.transpose(0, 2, 1, 3).reshape(len(x), 32, -1)

    a = flat(x + sent)
    perm = np.argsort(a, axis=-1, kind="stable")
    arrival = np.take_along_axis(a, perm, axis=-1)
    sent = np.take_along_axis(flat(sent), perm, axis=-1)

    def reach(rate):
        # Lindley recursion: completion[j] = max_i<=j(arrival[i]-i*t)+(j+1)*t
        t = 1000 / rate
        shift = t * np.arange(800)
        done = np.maximum.accumulate(arrival - shift, axis=2) + shift + t
        return (done - sent <= 140).sum(axis=(1, 2)) / 24800

    return reach


def calibrate(offers, jobs, delay):
    x = offers.reshape(-1, 32, 16)
    fit = optimize(x, CFG)
    phases = dict(CFG["phases"], delay=delay, guided=fit["phases_ms"])
    med = np.zeros((16, 32))
    for j in range(16):
        for i in range(32):
            if i == j:
                continue
            med[j, i] = max(float(np.nanmedian(jobs[:, :, i, j])), 0) / 1000
            if not np.isfinite(jobs[:, :, i, j]).any():
                raise ValueError("missing path")
    paths = {p: greedy(offers, phases[p]) for p in STATIC}
    threshold = {
        p: next((b for b, (_, score) in path.items() if score >= 0.95), None)
        for p, path in paths.items()
    }
    if None in threshold.values():
        raise ValueError("95% not bracketed within 96 slots")
    lo = min(94, threshold["guided"])
    hi = min(96, max(64, lo + 2, *threshold.values()))
    mid = min(hi - 1, max(lo + 1, threshold["delay"]))
    budgets = dict(zip(LEVELS, [lo, mid, hi]))
    vec = {p: {l: paths[p][b][0] for l, b in budgets.items()} for p in STATIC}
    replay = {p: fifo(jobs, phases[p]) for p in STATIC}
    critical = []
    for block in range(1, 5):
        ix = [r["block"] == block for r in assignments(0)]
        left, right = 25.0, 250.0
        if replay["guided"](right)[ix].mean() < 0.9:
            raise ValueError("unreachable service SLA")
        for _ in range(15):
            m = (left + right) / 2
            if replay["guided"](m)[ix].mean() >= 0.9:
                right = m
            else:
                left = m
        critical.append(right)
    s = float(np.ceil(np.quantile(critical, 0.9) * 10) / 10)
    rates = dict(zip(LEVELS, [s, round(s * 1.025, 2), round(s * 1.15, 2)]))
    estimates = {
        p: {l: float(fn(v).mean()) for l, v in rates.items()}
        for p, fn in replay.items()
    }
    warnings = []
    if max(threshold.values()) > 64:
        warnings.append("more than 64 slots required in calibration")
    if lo > 0.75 * hi:
        warnings.append("25% slot saving is untestable with this grid")
    if lo > 0.75 * min(threshold["staggered"], threshold["delay"]):
        warnings.append("replay does not predict 25% against both baselines")
    if all(v["low"] >= 0.90 for v in estimates.values()):
        warnings.append("all static policies pass lowest rate on average in replay")
    if any(v["high"] < 0.90 for v in estimates.values()):
        warnings.append("service bracket too low")
    return {
        "cfg": dict(CFG, phases=phases, nominal=med.tolist()),
        "fit": fit,
        "threshold": threshold,
        "budgets": budgets,
        "vectors": vec,
        "rates": rates,
        "critical": critical,
        "service_estimates": estimates,
        "warnings": warnings,
    }


def deployment(root):
    lock = read(root / "lock.json")
    end = read(root / "cleanup.json")
    readiness = read(root / "readiness.json")
    if (
        end["verified_empty"] is not True
        or end["prefix"] != lock["prefix"]
        or end["finished"] <= lock["created"]
        or len(readiness) != 3
        or any(
            len(q) != 4 or sum(sorted(map(check_clock, q))[-2:]) > 6.5
            for q in readiness
        )
    ):
        raise ValueError("deployment audit failed")
    return dict(lock, finished=end["finished"])


def freeze(root, out):
    lock = deployment(root)
    if lock["fleet"] != 0 or not read(root / "cleanup.json")["verified_empty"]:
        raise ValueError("F0 cleanup")
    delay = fit_delay(root)
    cfg = dict(CFG, phases=dict(CFG["phases"], delay=delay))
    checks = {}
    for r in assignments(0):
        path = root / r["run_id"]
        s = verified(path, r, cfg, lock["binary"])
        if not s["quality_ok"] or s["deadline_interval"][0] < 0.9:
            raise ValueError("pilot quality")
        checks[r["run_id"]] = digest((path / "checksums.json").read_bytes())
    grid = calibrate(
        traces(root, assignments(0), "accept"),
        traces(root, assignments(0), "delivery"),
        delay,
    )
    plan = {
        "grid": grid,
        "rule": RULE,
        "source": lock,
        "checks": checks,
        "rows": [bind(r, grid) for f in range(1, 4) for r in assignments(f)],
    }
    out.mkdir(exist_ok=False)
    write(out / "plan.json", plan)
    h = digest((out / "plan.json").read_bytes())
    (out / "plan.sha256").write_text(h + "\n")
    print(h, grid["budgets"], grid["rates"], grid["warnings"])


if __name__ == "__main__":
    freeze(Path(sys.argv[1]), Path(sys.argv[2]))
