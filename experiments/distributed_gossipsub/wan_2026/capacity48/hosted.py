"""GitHub-hosted controller. Only a manual, authorized run can allocate resources."""

import ipaddress
import itertools
import json
import os
import signal
import sys
import time
from pathlib import Path

from analysis import extract
from confirm import selected
from core.controller import check_clock, clocks, trial
from core.design import HOSTS, digest
from core.design import write as put
from fleet import (
    MAX_AGE,
    SITES,
    Fail,
    cleanup,
    identity,
    machine,
    overlay,
    parallel,
    preflight,
    provision,
    remote,
    require,
    run,
    ssh,
)
from pilot import BASE, BINARY, CFG, PHASES, fingerprint, read


def budget(seconds, tx, limits=(MAX_AGE, 1.85)):
    require(0 <= seconds < limits[0] and tx >= 0, "time or counter guard")
    cost = seconds * 8 * machine(None)[1] / 3600 + tx / (2**30) * 0.01
    require(cost < limits[1], "pre-tax reserve reached")
    return cost


def guard(state, root, record, limits=(MAX_AGE, 1.85)):
    start = read(state / "start.json")["start"]
    age = time.time() - start
    budget(age, 0, limits)

    def count(i):
        return int(
            remote(state, i, "cat /sys/class/net/eth0/statistics/tx_bytes", timeout=15)
        )

    sent = parallel(count, range(8))
    p = root / "budget.jsonl"
    if p.exists():
        prior = json.loads(p.read_text().splitlines()[-1])
        require(
            all(a >= b for a, b in zip(sent, prior["tx"])), "transfer counter reset"
        )
    cost = budget(time.time() - start, sum(sent), limits)
    with p.open("a") as f:
        f.write(
            json.dumps({"when": record, "tx": sent, "elapsed": age, "estimate": cost})
            + "\n"
        )
    return cost


PROBE = """python3 - <<'PY'
import json, multiprocessing, time
def counters():
    with open('/proc/stat') as s:
        return list(map(int, s.readline().split()[1:9]))
def load(start):
    delays=[]
    for i in range(128):
        target=start+i*.16
        time.sleep(max(0,target-time.monotonic()))
        delays.append(1000*(time.monotonic()-target))
        deadline=time.process_time()+.016
        while time.process_time()<deadline:
            pass
    return sorted(delays)[121]
if __name__=='__main__':
    with multiprocessing.Pool(4) as p:
        a=counters()
        lag=p.map(load,[time.monotonic()+.5]*4)
        b=counters()
    print(json.dumps(dict(steal=(b[7]-a[7])/(sum(b)-sum(a)),p95_ms=max(lag))))
PY"""


def screen_cpu(state, root):
    samples = []
    for _ in range(3):
        measurements = parallel(
            lambda i: json.loads(remote(state, i, PROBE, timeout=55)), range(8)
        )
        samples.append(measurements)
        print("Scheduling screen", samples[-1], flush=True)
        if all(0 <= s["steal"] <= 0.15 and 0 <= s["p95_ms"] <= 5 for s in measurements):
            put(root / "scheduling.json", samples)
            return
    put(root / "scheduling.json", samples)
    raise Fail("scheduling preflight")


def start(state, root, prefix):
    batch = os.environ["CAPACITY_BATCH"]
    locked = selected(batch)
    require(
        os.environ.get("PILOT_CONSENT") == batch
        and os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch"
        and os.environ.get("GITHUB_RUN_ID") == os.environ.get("PILOT_RUN")
        and os.environ.get("TNC_TOKEN"),
        "manual dispatch and temporary token required",
    )
    require(
        SITES == HOSTS["robust"] and BINARY.read_bytes()[:4] == b"\x7fELF",
        "incorrect build or sites",
    )
    preflight(prefix)
    addr = str(
        ipaddress.IPv4Address(
            run(
                ["curl", "-4fsS", "--max-time", "10", "https://checkip.amazonaws.com/"]
            ).decode()
        )
    )
    state.mkdir(mode=0o700)
    root.mkdir()
    put(state / "start.json", {"start": time.time()})
    put(
        root / "lock.json",
        {
            "prefix": prefix,
            "plan": fingerprint(locked),
            "binary": digest(BINARY.read_bytes()),
            "commit": os.environ["GITHUB_SHA"],
            "created": time.time(),
        },
    )
    provision(state, prefix, addr, BINARY)
    screen_cpu(state, root)
    stable = 0
    cmds = [ssh(state, i) for i in range(8)]
    for attempt in range(42):
        try:
            bounds = list(map(check_clock, clocks(cmds, float("inf"))))
            bound = sum(sorted(bounds)[-2:])
            print("Clock bounds (ms)", [round(b, 3) for b in bounds], flush=True)
            stable = stable + 1 if bound <= 6.5 else 0
            if not stable and attempt in (3, 15, 28):
                parallel(lambda i: remote(state, i, "chronyc reselect"), range(8))
        except ValueError as error:
            print("Waiting for synchronized clocks", str(error), flush=True)
            stable = 0
        if stable == 5:
            guard(state, root, "ready")
            return
        time.sleep(6)
    raise Fail("clock qualification failed")


def wait_for_clocks(cmds):
    """Wait before allocation of a trial ID. Never repeat an experiment."""
    for attempt in range(15):
        try:
            clocks(cmds, 6.5)
            return
        except ValueError:
            if attempt == 14:
                raise
            print("Waiting for clock stability before launch", flush=True)
            time.sleep(8)


def refresh_links(state):
    # Exercise each directed tunnel after the (possibly lengthy) clock screen.
    def probe(i):
        cmd = " && ".join(
            f"ping -I wg0 -c 2 -i 0.2 -W 2 {overlay(j)} >/dev/null"
            for j in range(8)
            if i != j
        )
        remote(state, i, cmd, timeout=45)

    parallel(probe, range(8))


def retryable_start(path):
    # The controller persists manifest.json before giving any worker a send order.
    if not path.is_dir() or (path / "manifest.json").exists():
        return False
    if {p.name for p in path.iterdir()} != {f"{i}.stderr" for i in range(8)}:
        return False
    return any(
        b"failed to dial" in err and b"i/o timeout" in err
        for err in (p.read_bytes() for p in path.iterdir())
    )


def group(state, root, prefix, index):
    require(0 <= index < 4, "checkpoint index")
    locked = selected(os.environ["CAPACITY_BATCH"])
    rows = locked["trials"]
    lock = read(root / "lock.json")
    require(
        lock["plan"] == fingerprint(locked)
        and lock["binary"] == digest(BINARY.read_bytes())
        and lock["prefix"] == prefix
        and lock["commit"] == os.environ["GITHUB_SHA"],
        "lock mismatch",
    )
    deploy = (
        [overlay(i) for i in range(8)],
        [ssh(state, i) for i in range(8)],
        "/root/pilot",
    )
    confirmation = "fleet" in locked
    if confirmation and index == 0:
        refresh_links(state)
    for pos in range(index * 12, (index + 1) * 12):
        r = rows[pos]
        if pos:
            require(
                (root / rows[pos - 1]["run_id"] / "metrics.json").is_file(),
                "prior assignment incomplete",
            )
        wait_for_clocks(deploy[1])
        guard(state, root, "before " + r["run_id"])
        logs = [json.loads(x) for x in (root / "budget.jsonl").read_text().splitlines()]
        recent = max(
            [sum(b["tx"]) - sum(a["tx"]) for a, b in itertools.pairwise(logs)] + [2**30]
        )
        budget(
            time.time() - read(state / "start.json")["start"] + 150,
            sum(logs[-1]["tx"]) + 2 * recent,
        )
        path = root / r["run_id"]
        print("Assignment", pos + 1, r["run_id"], flush=True)
        try:
            trial(path, CFG, r, BINARY, deployment=deploy, phases=PHASES[r["schedule"]])
        except RuntimeError:
            if not confirmation or not retryable_start(path):
                raise
            # At most one retry per assignment and three in total per fleet.
            require(len(list(root.glob("setup-only-*"))) < 3, "startup retry limit")
            path.rename(root / ("setup-only-" + r["run_id"]))
            print("Pre-publication dial timeout, preserving startup logs", flush=True)
            time.sleep(8)
            refresh_links(state)
            wait_for_clocks(deploy[1])
            guard(state, root, "retry startup " + r["run_id"])
            trial(path, CFG, r, BINARY, deployment=deploy, phases=PHASES[r["schedule"]])
        metrics = extract(path, r, lock["binary"])
        put(path / "metrics.json", metrics)
        guard(state, root, "after " + r["run_id"])
        print(
            "Quality",
            metrics["eligible"],
            "host timing",
            metrics["host_timing_ok"],
            flush=True,
        )


def main():
    prefix = identity()
    state = Path(os.environ["RUNNER_TEMP"]) / prefix
    root = BASE / "runs" / "live"
    action = sys.argv[1]
    if action == "cleanup":
        cleanup(prefix)
        if root.exists():
            put(
                root / "cleanup.json",
                {"verified_empty": True, "prefix": prefix, "utc_epoch": time.time()},
            )
        (state / "runkey").unlink(missing_ok=True)
    elif action == "start":
        signal.alarm(16 * 60)
        start(state, root, prefix)
    elif action == "group":
        left = MAX_AGE - (time.time() - read(state / "start.json")["start"])
        require(left > 0, "runtime exceeded")
        signal.alarm(int(left) + 1)
        group(state, root, prefix, int(sys.argv[2]))
    else:
        raise Fail("unknown action")


if __name__ == "__main__":
    main()
