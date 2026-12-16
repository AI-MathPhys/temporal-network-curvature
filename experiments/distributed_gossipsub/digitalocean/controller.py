"""SSH controller. Does not call the cloud API or allocate resources."""

import base64
import gzip
import ipaddress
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


def remote(layout, inventory, key, binary, known_hosts=None):
    hosts = json.loads(inventory.read_text(encoding="utf-8-sig"))
    if [h["region"] for h in hosts] != HOSTS[layout]:
        raise ValueError("wrong inventory for layout")
    for field in ("public", "private"):
        ips = [ipaddress.IPv4Address(h[field]) for h in hosts]
        if len(set(ips)) != len(hosts) or any(
            not x.is_global
            if field == "public"
            else not any(
                x in ipaddress.ip_network(net)
                for net in ("10.0.0.0/8", "172.16.0.0/12", "192.168.0.0/16")
            )
            for x in ips
        ):
            raise ValueError("invalid or duplicate IP")
    opts = [
        "-i",
        str(key.resolve()),
        "-o",
        "BatchMode=yes",
        "-o",
        "IdentitiesOnly=yes",
        "-o",
        "StrictHostKeyChecking=yes",
        "-o",
        "ConnectTimeout=10",
        "-o",
        "ServerAliveInterval=10",
        "-o",
        "ServerAliveCountMax=3",
    ]
    if known_hosts is not None:
        opts.extend(["-o", "UserKnownHostsFile=" + str(known_hosts.resolve())])
    cmds = [["ssh", *opts, "root@" + h["public"]] for h in hosts]
    sha = digest(binary.read_bytes())
    target = "/root/tnc-worker-" + sha

    def install(i):
        cmd = cmds[i]
        routes = [
            "ip -4 route get "
            + h["private"]
            + " | grep -F 'src "
            + hosts[i]["private"]
            + "'"
            for j, h in enumerate(hosts)
            if j != i
        ]
        subprocess.run(
            cmd
            + [
                " && ".join(
                    [
                        "cloud-init status --wait",
                        "test $(nproc) -ge 4",
                        "command -v chronyc",
                        *routes,
                    ]
                )
            ],
            check=True,
            timeout=240,
            stdout=subprocess.DEVNULL,
        )
        verify = f"echo '{sha}  {target}' | sha256sum --check --status"
        cached = subprocess.run(
            cmd + [f"test -f {target} && {verify}"], timeout=20
        )
        if cached.returncode:
            subprocess.run(
                ["scp", "-q", "-C", *opts, str(binary), cmd[-1] + ":" + target],
                check=True,
                timeout=300,
            )
        subprocess.run(
            cmd
            + [
                f"echo '{sha}  {target}' | sha256sum --check --status && chmod 700 {target}"
            ],
            check=True,
            timeout=20,
        )

    parallel(install, range(len(hosts)))
    return [h["private"] for h in hosts], cmds, target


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


def trial(path, cfg, row, binary, deployment=None, phases=None, short=False, *, diagnostic=False, pilot_shift_ms=None):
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
    pilot = pilot_shift_ms is not None
    if pilot:
        if diagnostic or workers != 2 or pilot_shift_ms not in (-8, 0, 8) or not row["run_id"].startswith("shift_"):
            raise ValueError("offsets are restricted to the two-worker timing pilot")
        if deployment:
            mode = "timing_pilot"
    offsets = [0, pilot_shift_ms * 1000000] if pilot else [0] * workers
    if diagnostic:
        if not deployment or row["stage"] not in ("F0", "F1") or not row["run_id"].startswith("diagnostic_"):
            raise ValueError("diagnostics require a distinct pilot trial name")
        mode = "clock_diagnostic_only"
        row = dict(row, execution_mode=mode, status="excluded_from_calibration")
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
    # Collect normal, synchronized tracking reports even when uncertainty
    # is too high for the study. Diagnostic manifests cannot enter load_result.
    before = clocks(cmds, math.inf if diagnostic or pilot else limit)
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
                except (OSError, ValueError):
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
        if pilot and deployment:
            def sample():
                # One independent SSH session per site. Poll chrony during traffic.
                def stream(cmd):
                    remote_cmd = "for i in 1 2 3 4 5 6 7 8 9 10 11 12; do date +%s%N; chronyc -c tracking; sleep 3; done"
                    return subprocess.check_output(cmd + [remote_cmd], text=True, timeout=45).splitlines()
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
            "clocks_after": clocks(cmds, math.inf if diagnostic or pilot else limit),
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
    return at - sent + offsets[receiver % len(offsets)] - offsets[publisher % len(offsets)]


def summarize(path, cfg):
    m = json.loads((path / "manifest.json").read_text())
    row = m["trial"]
    plan = m["start"]["Schedule"]
    workers = len(m["specs"])
    offsets = m.get("epoch_offsets_ns", [0] * workers)
    if len(offsets) != workers or (any(offsets) and m["mode"] not in ("timing_pilot","loopback_rehearsal")):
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
    for slot, rec in records(path):
        i = rec["peer"]
        if i in peers or i % workers != slot:
            raise ValueError("duplicate or misplaced peer")
        peers.add(i)
        mesh[i] = rec["mesh"]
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
                if e["Rank"] != offered[key] or (kind == "reject") != bool(
                    row["val_cap"] and e["Rank"] > row["val_cap"]
                ):
                    raise ValueError("validator rank mismatch")
            elif kind == "delivery" and i != pub:
                delivered.setdefault((i, mid), (e["At"], e["Sent"]))
            else:
                raise ValueError("unexpected event")
    if (
        peers != set(range(n))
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
    phase = sorted(abs(attempts[j] - plan[j - 1][0]) / 1e6 for j in expected)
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
    if m["mode"] == "clock_diagnostic_only":
        post = json.loads((path / "post.json").read_text())
        return {
            "mode": m["mode"], "run": row["run_id"], "quality_ok": False,
            "eligible_for_calibration": False,
            "clock_bound_ms": [sum(sorted(map(check_clock, rs), reverse=True)[:2])
                               for rs in (m["clocks_before"], post["clocks_after"])],
            "peers": n, "workers": workers, "scheduled": len(plan),
            "unique": len(times), "eligible": total, "mesh_connected": ready,
            "phase_median_ms": med, "phase_p95_ms": p95, "max_drift_ns": drift,
            "counts": {k: counts[k] for k in ("attempt", "published", "failed", "drops", "delivery", "accept", "reject")},
            "cross_site": sum(i % workers != plan[mid - 1][1] % workers for i, mid in delivered),
        }
    extra = {}
    if m["mode"] == "timing_pilot":
        post = json.loads((path / "post.json").read_text())
        streams = post["samples"]
        if len(streams) != 2 or any(len(sample) != 24 for sample in streams):
            raise ValueError("incomplete clock monitoring")
        bounds = []
        for slot, stream in enumerate(streams):
            reports = [m["clocks_before"][slot], *stream[1::2], post["clocks_after"][slot]]
            bounds.append(max(map(check_clock, reports)))
        worst = sum(bounds) + sum(abs(d) for d in post["drift_ns"]) / 1e6
        extra = {"max_clock_ms": worst, "shift_ms": offsets[1] / 1e6,
                 "local_checks_ok": bool(good and drift <= 1e6),
                 "clock_ok": worst <= err / 1e6,
                 "eligible_for_strict_study": False}
        good = extra["local_checks_ok"] and extra["clock_ok"]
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
