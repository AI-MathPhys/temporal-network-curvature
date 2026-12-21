"""SSH controller. Does not call the cloud API or allocate resources."""

import base64
import gzip
import itertools
import json
import math
import subprocess
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack

from .design import HOSTS, digest, schedule, topology, write


def parallel(fn, items):
    with ThreadPoolExecutor(max_workers=len(items)) as pool:
        return list(pool.map(fn, items))


def check_clock(report):
    # chronyc -c tracking: system time, root delay, root dispersion, leap status.
    cols = report.strip().split(",")
    # Some versions include both the reference ID and the address.
    if (
        len(cols) not in (13, 14)
        or cols[-1].strip() != "Normal"
        or not 1 <= int(cols[-12]) <= 15
    ):
        raise ValueError("clock not synchronized")
    bound = 1000 * (
        abs(float(cols[-10])) + abs(float(cols[-4])) / 2 + abs(float(cols[-3]))
    )
    if not math.isfinite(bound):
        raise ValueError("missing clock uncertainty")
    return bound


def clocks(cmds, limit):
    if not cmds:
        return []
    reports = parallel(
        lambda cmd: subprocess.check_output(
            cmd + ["chronyc -c tracking"], text=True, timeout=15
        ).strip(),
        cmds,
    )
    errors = sorted(map(check_clock, reports), reverse=True)
    bound = sum(errors[:2])
    if not math.isfinite(bound) or bound > limit:
        raise ValueError(f"pairwise clock bound {bound:.4f} ms exceeds {limit} ms")
    return reports


def connected(addrs, snapshots):
    """Check the entire directed mesh in both directions from peer zero."""
    index = {addr.split("/")[-1]: i for i, addr in enumerate(addrs)}
    graph = {
        int(i): {index[p] for p in peers}
        for snap in snapshots
        for i, peers in snap.items()
    }
    reverse = {i: set() for i in range(len(addrs))}
    if graph.keys() != reverse.keys():
        return False
    for i, neighbors in graph.items():
        for j in neighbors:
            reverse[j].add(i)
    for links in (graph, reverse):
        seen = set()
        todo = [0]
        while todo:
            i = todo.pop()
            if i not in seen:
                seen.add(i)
                todo.extend(links[i] - seen)
        if len(seen) != len(addrs):
            return False
    return True


def trial(path, cfg, row, binary, deployment=None, phases=None, short=False):
    # On loopback each peer still has a separate TCP port and a real identity.
    workers = len(HOSTS[row["layout"]])
    ips, cmds, target = deployment or (
        ["127.0.0.1"] * workers,
        [],
        str(binary.resolve()),
    )
    if deployment and short:
        raise ValueError("short rehearsal cannot produce live results")
    mode = "digitalocean_live" if deployment else "loopback_rehearsal"
    offsets = [0] * workers
    if workers != 4 or (deployment and len(cmds) != 4):
        raise ValueError("requires exactly four workers")
    if not deployment:
        row = dict(row, execution_mode=mode, status="rehearsal_only")
    if short:
        row = dict(
            row,
            messages_per_publisher=3,
            measurement_seconds=1.2,
            scheduled_messages=48,
        )
    events = schedule(cfg, row, phases)
    edges = topology(row)
    limit = cfg["clock_targets"]["cross_vm_error_bound_ms"]
    before = clocks(cmds, limit)
    path.mkdir(parents=True, exist_ok=False)
    start = time.monotonic()
    topic = "tnc-" + row["run_id"]
    specs = [
        {
            "IP": ip,
            "Slot": i,
            "Workers": workers,
            "Nodes": row["n_nodes"],
            "D": row["mesh_degree"],
            "KByPeer": row.get("slots", []),
            "ServiceRate": row.get("rate", 0),
            "WorkScans": 20 if row.get("rate") else 0,
            "Feedback": row["schedule"] == "feedback",
            "Nominal": cfg.get("nominal", []) if row["schedule"] == "feedback" else [],
            "K": row["val_cap"],
            "Window": cfg["validator_window_ms"],
            "Size": cfg["payload_bytes"],
            "Publishers": row["n_publishers"],
            "Topic": topic,
        }
        for i, ip in enumerate(ips)
    ]
    results = []
    with ExitStack() as stack:
        procs = []
        for i in range(workers):
            err = stack.enter_context((path / f"{i}.stderr").open("xb"))
            cmd = cmds[i] + ["timeout 120 " + target] if cmds else [target]
            proc = stack.enter_context(
                subprocess.Popen(
                    cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err
                )
            )
            stack.callback(proc.kill)
            procs.append(proc)

        def exchange(payloads, timeout=35):
            for proc, data in zip(procs, payloads, strict=True):
                proc.stdin.write(json.dumps(data).encode() + b"\n")
                proc.stdin.flush()
            with ThreadPoolExecutor(max_workers=workers) as pool:
                reads = [pool.submit(p.stdout.readline) for p in procs]
                try:
                    return [json.loads(f.result(timeout=timeout)) for f in reads]
                except (OSError, ValueError, TimeoutError):
                    for p in procs:
                        p.kill()
                    raise RuntimeError(
                        f"worker exchange failed; see {path} stderr files"
                    )

        maps = exchange(specs)
        addresses = []
        for i in range(row["n_nodes"]):
            slot = i % workers
            addr = maps[slot][str(i)]
            if not addr.startswith(f"/ip4/{ips[slot]}/tcp/{31000 + i}/p2p/"):
                raise ValueError("worker returned unexpected address")
            addresses.append(addr)
        if len({a.split("/")[-1] for a in addresses}) != len(addresses):
            raise ValueError("duplicate identity")
        manifest = {"Addrs": addresses, "Edges": edges}
        meshes = exchange([manifest] * workers)
        if not connected(addresses, meshes):
            raise ValueError("disconnected initial GossipSub mesh")
        lead = max(
            2 if short else 3,
            (5 if short else cfg["warmup_seconds"]) - (time.monotonic() - start),
        )
        t0 = time.time_ns() + int(lead * 1e9)
        go = {
            "T0": t0,
            "Duration": round(row["measurement_seconds"] * 1e9),
            "Drain": int((0.6 if short else cfg["drain_seconds"]) * 1e9),
            "Schedule": events,
        }
        write(
            path / "manifest.json",
            {
                "mode": mode,
                "trial": row,
                "worker": digest(binary.read_bytes()),
                "specs": specs,
                "mesh_ready": meshes,
                "manifest": manifest,
                "start": go,
                "epoch_offsets_ns": offsets,
                "clocks_before": before,
            },
        )
        orders = [dict(go, T0=t0 + delta) for delta in offsets]
        samples = []
        if deployment:

            def sample():
                # One independent SSH session per site. Poll chrony during traffic.
                def stream(cmd):
                    remote_cmd = "for i in 1 2 3 4 5 6 7 8 9 10 11 12 13 14; do date +%s%N; chronyc -c tracking; sleep 3; done"
                    return subprocess.check_output(
                        cmd + [remote_cmd], text=True, timeout=60
                    ).splitlines()

                return parallel(stream, cmds)

            with ThreadPoolExecutor(1) as pool:
                future = pool.submit(sample)
                results = exchange(orders, 75)
                samples = future.result()
        else:
            results = exchange(orders, 75)
        for p in procs:
            if p.wait(timeout=15):
                raise RuntimeError("worker exit failure")
    for i, r in enumerate(results):
        (path / f"{i}.jsonl.gz").write_bytes(base64.b64decode(r["Log"], validate=True))
    write(
        path / "resources.json",
        [{"before": r["Before"], "after": r["After"]} for r in results],
    )
    write(
        path / "post.json",
        {
            "drift_ns": [r["Drift"] for r in results],
            "clocks_after": clocks(cmds, math.inf),
            "samples": samples,
        },
    )
    summary = summarize(path, cfg)
    write(path / "summary.json", summary)
    write(
        path / "checksums.json",
        {f.name: digest(f.read_bytes()) for f in path.iterdir()},
    )
    return summary


def records(path):
    for file in sorted(path.glob("*.jsonl.gz")):
        with gzip.open(file, "rt") as f:
            for line in f:
                yield int(file.name.split(".")[0]), json.loads(line)


def adjusted_ns(at, sent, receiver, publisher, offsets):
    return (
        at - sent + offsets[receiver % len(offsets)] - offsets[publisher % len(offsets)]
    )


def feedback_target(i, cycle, pulses, rate, paths):
    """Recompute using only publisher-local reports available before the cutoff."""
    cut = cycle * 400000000 - 3000000
    seen = [-1] * 32
    free = [0.0] * 32
    for p in pulses:
        rx = p["Receiver"]
        if p["At"] <= cut and p["Cycle"] > seen[rx]:
            seen[rx] = p["Cycle"]
            free[rx] = p["Depth"] / rate
    available = list(range(16))
    for j in range(16):
        best = float("inf")
        for k in available:
            score = worst = 0.0
            for a, d in enumerate(paths[k]):
                if a == k:
                    continue
                score += max(0.0, j * 0.025 + d - free[a])
                worst = max(worst, d)
            score -= 0.2 * worst
            if score < best:
                best = score
                winner = k
        if winner == i:
            return cycle * 400000000 + j * 25000000
        available.remove(winner)
        for a, d in enumerate(paths[winner]):
            if a != winner:
                free[a] = max(free[a], j * 0.025 + d) + 1 / rate
    raise ValueError("publisher missing")


def summarize(path, cfg):
    m = json.loads((path / "manifest.json").read_text())
    row = m["trial"]
    plan = m["start"]["Schedule"]
    workers = len(m["specs"])
    offsets = m.get("epoch_offsets_ns", [0] * workers)
    if workers != 4 or offsets != [0] * workers:
        raise ValueError("invalid epoch offsets")
    n = row["n_nodes"]
    expected = set(range(1, len(plan) + 1))
    attempts, published, failed = {}, set(), set()
    peers, delivered = set(), {}
    mesh = {}
    counts = Counter()
    offered = Counter()
    deadline = cfg["deadline_ms"] * 1e6
    err = cfg["clock_targets"]["cross_vm_error_bound_ms"] * 1e6
    times = []
    targets = {}
    rate = row.get("rate", 0)
    for slot, rec in records(path):
        i = rec["peer"]
        if i in peers or i % workers != slot:
            raise ValueError("duplicate or misplaced peer")
        peers.add(i)
        mesh[i] = rec["mesh"]
        limit = row["slots"][i] if row.get("slots") else row["val_cap"]
        end = queued = -(10**12)
        if rec["unfinished"]:
            counts["unfinished"] += rec["unfinished"]
        for key, target in rec["targets"].items():
            mid = int(key)
            offset, pub = plan[mid - 1]
            if (
                pub != i
                or (row["schedule"] != "feedback" and offset != target)
                or target // 400000000 != offset // 400000000
                or (row["schedule"] == "feedback" and target % 25000000)
            ):
                raise ValueError("invalid target")
            if row["schedule"] == "feedback" and target != feedback_target(
                i,
                offset // 400000000,
                rec["pulses"] or [],
                rate,
                m["specs"][slot]["Nominal"],
            ):
                raise ValueError(
                    "feedback target inconsistent with available telemetry"
                )
            targets[mid] = target
        if rate and i < 16:
            pulses = rec["pulses"] or []
            counts["pulses"] += len(pulses)
            counts["backlogged"] += sum(p["Depth"] > 0 for p in pulses)
            counts["fresh"] += sum(
                p["At"] <= ((p["Cycle"] + 1) * 400 - 3) * 1000000 for p in pulses
            )
            if not any(p["Receiver"] % 4 != i % 4 for p in pulses):
                raise ValueError("missing WAN control path")
        for k in ("rpc_sent", "rpc_received", "duplicates", "drops"):
            counts[k] += rec[k]
        for e in rec["events"] or []:
            mid, pub, kind = e["ID"], e["Pub"], e["Kind"]
            if mid not in expected or pub != plan[mid - 1][1] or e["Peer"] != i:
                raise ValueError("invalid event provenance")
            counts[kind] += 1
            if kind in ("attempt", "published", "failed"):
                if i != pub:
                    raise ValueError("wrong publisher")
                if kind == "attempt":
                    attempts[mid] = e["Sent"]
                else:
                    (published if kind == "published" else failed).add(mid)
            elif kind in ("accept", "reject"):
                key = (i, e["Window"])
                offered[key] += 1
                if (
                    e["Window"] != e["At"] // (cfg["validator_window_ms"] * 1000000)
                    or e["Rank"] != offered[key]
                    or (kind == "reject") != bool(limit and e["Rank"] > limit)
                ):
                    raise ValueError("validator rank mismatch")
            elif kind == "delivery" and i != pub:
                if rate:
                    if not (
                        queued <= e["Queued"] <= e["Begin"]
                        and end <= e["Begin"]
                        and e["At"] - e["Begin"] >= math.ceil(1e9 / rate)
                        and e["Depth"] >= 1
                    ):
                        raise ValueError("invalid serial work or order")
                    end, queued = e["At"], e["Queued"]
                    counts["queue_wait_ns"] += e["Begin"] - queued
                    counts["carry"] += int(
                        queued // 400000000 < e["Begin"] // 400000000
                    )
                if (i, mid) in delivered:
                    raise ValueError("duplicate receipt")
                delivered.setdefault((i, mid), (e["At"], e["Sent"]))
            else:
                raise ValueError("unexpected event")
    if (
        peers != set(range(n))
        or set(targets) != expected
        or set(attempts) != expected
        or published | failed != expected
        or counts["attempt"] != len(plan)
        or counts["published"] + counts["failed"] != len(plan)
    ):
        raise ValueError("incomplete records")
    for (i, mid), (at, sent) in delivered.items():
        if attempts[mid] != sent:
            raise ValueError("payload timestamp mismatch")
        lat = adjusted_ns(at, sent, i, plan[mid - 1][1], offsets)
        times.append(lat)
        delta = err if i % workers != plan[mid - 1][1] % workers else 0
        counts["negative"] += int(lat < 0)
        counts["clock_violation"] += int(lat < -delta)
        counts["on_time"] += int(lat <= deadline)
        counts["certain"] += int(lat + delta <= deadline)
        counts["possible"] += int(lat - delta <= deadline)
    total = len(plan) * (n - 1)
    if counts["delivery"] + counts["unfinished"] != counts["accept"]:
        raise ValueError("lost accepted job")
    phase = sorted(abs(attempts[j] - targets[j]) / 1e6 for j in expected)
    counts["target_collisions"] = len(targets) - len(set(targets.values()))
    med, p95 = [phase[math.ceil(p * len(plan)) - 1] for p in (0.5, 0.95)]
    drift = max(map(abs, json.loads((path / "post.json").read_text())["drift_ns"]))
    ready = connected(m["manifest"]["Addrs"], [mesh])
    good = (
        ready
        and not failed
        and not counts["clock_violation"]
        and not counts["drops"]
        and med <= cfg["clock_targets"]["median_absolute_phase_error_ms"]
        and p95 <= cfg["clock_targets"]["p95_absolute_phase_error_ms"]
        and drift <= err
    )
    host_stats = []
    for slot in range(workers):
        errors = sorted(
            abs(attempts[j] - targets[j]) / 1e6
            for j in expected
            if plan[j - 1][1] % workers == slot
        )
        if len(errors) * workers != len(plan):
            raise ValueError("unbalanced publishing")
        p50, p95host = [errors[math.ceil(p * len(errors)) - 1] for p in (0.5, 0.95)]
        host_stats.append({"slot": slot, "median_ms": p50, "p95_ms": p95host})
        good = (
            good
            and p50 <= cfg["clock_targets"]["median_absolute_phase_error_ms"]
            and p95host <= cfg["clock_targets"]["p95_absolute_phase_error_ms"]
        )
    extra = {"host_stats": host_stats}
    if m["mode"] == "digitalocean_live":
        post = json.loads((path / "post.json").read_text())
        worst = clock_envelope(m, post)
        extra.update(max_clock_ms=worst, clock_ok=worst <= err / 1e6)
        good = good and drift <= 1e6 and extra["clock_ok"]
    else:
        good = False
    return {
        **extra,
        "mode": m["mode"],
        "run": row["run_id"],
        "scheduled": len(plan),
        "peers": n,
        "workers": workers,
        "counts": dict(counts),
        "unique": len(times),
        "deadline_reach": counts["on_time"] / total,
        "deadline_interval": [counts["certain"] / total, counts["possible"] / total],
        "window_histogram": dict(Counter(offered.values())),
        "phase_median_ms": med,
        "phase_p95_ms": p95,
        "max_drift_ns": drift,
        "quality_ok": good,
        "mesh_connected": ready,
    }


def clock_envelope(m, post):
    families = (
        m["clocks_before"],
        post["samples"],
        post["clocks_after"],
        post["drift_ns"],
    )
    if any(len(x) != 4 for x in families):
        raise ValueError("missing host readings")
    bounds = []
    for before, series, after, drift in zip(*families):
        if len(series) != 28:
            raise ValueError("incomplete clock monitoring")
        ts = [int(t) - m["start"]["T0"] for t in series[::2]]
        if (
            ts[0] > 0
            or ts[-1] < m["start"]["Duration"]
            or any(not 0 < y - x <= 5e9 for x, y in itertools.pairwise(ts))
        ):
            raise ValueError("clock series did not cover publication")
        bounds.append(
            max(map(check_clock, [before, *series[1::2], after])) + abs(drift) / 1e6
        )
    return sum(sorted(bounds)[-2:])
