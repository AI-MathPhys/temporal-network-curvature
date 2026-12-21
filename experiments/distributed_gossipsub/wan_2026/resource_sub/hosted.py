"""Manual GitHub-hosted execution. Template deliberately enables only the pilot."""

import ipaddress
import os
import sys
import time
from pathlib import Path

import fleet as cloud
from core.controller import clocks
from fleet import require
from freeze import fit_delay, read
from protocol import CFG, assignments, bind, digest, trial, write

WORKER = "f759426af2ff30e0c22ceb5350eb103458ce1145652b932a08427e5cca290aa7"
BINARY = Path("build/wan")
ROOT = Path("runs/live")


def prepare(f, h):
    if not f:
        require(h == "PILOT", "missing pilot lock")
        return CFG, assignments(0)
    p = Path("locked/plan.json")
    require(f in (1, 2, 3) and digest(p.read_bytes()) == h, "missing confirmation lock")
    plan = read(p)
    require(plan["source"]["binary"] == WORKER, "worker hash mismatch")
    grid = plan["grid"]
    require(not grid["warnings"], "pilot grid requires scientific review")
    expected = [bind(r, grid) for r in assignments(f)]
    require(
        [r for r in plan["rows"] if r["fleet"] == f] == expected, "unlocked assignments"
    )
    return grid["cfg"], expected


def setup(prefix, f, h):
    require(
        os.environ["GITHUB_EVENT_NAME"] == "workflow_dispatch"
        and os.environ["GITHUB_RUN_ID"] == os.environ["PILOT_RUN"]
        and os.environ["GITHUB_RUN_ATTEMPT"] == "1"
        and os.environ["CONSENT"] == f"RUN-F{f}",
        "no matching dispatch",
    )
    cfg, rows = prepare(f, h)
    require(digest(BINARY.read_bytes()) == WORKER, "unverified binary")
    cloud.preflight(prefix)
    addr = str(
        ipaddress.IPv4Address(
            cloud.run(
                ["curl", "-4fsS", "--max-time", "10", "https://checkip.amazonaws.com/"]
            )
            .decode()
            .strip()
        )
    )
    state = Path(os.environ["RUNNER_TEMP"]) / prefix
    state.mkdir(mode=0o700)
    ROOT.mkdir(parents=True, exist_ok=False)
    start = time.time()
    write(
        ROOT / "lock.json",
        {
            "prefix": prefix,
            "fleet": f,
            "regions": cloud.SITES,
            "machine": cloud.machine(prefix)[0],
            "created": start,
            "commit": os.environ["GITHUB_SHA"],
            "binary": WORKER,
            "plan": h,
        },
    )
    try:
        cloud.provision(state, prefix, addr, BINARY)
        cmds = [cloud.ssh(state, i) for i in range(4)]
        deploy = ([cloud.overlay(i) for i in range(4)], cmds, "/root/pilot")
        # Require three consecutive strict readiness checks before publishing.
        readings = []
        for _ in range(40):
            try:
                readings.append(clocks(cmds, 6.5))
            except ValueError:
                readings.clear()
            if len(readings) == 3:
                break
            time.sleep(6)
        require(len(readings) == 3, "6.5 ms pairwise readiness failed")
        write(ROOT / "readiness.json", readings)
        for ix, r in enumerate(rows):
            if not f and ix == 8:
                cfg = dict(CFG, phases=dict(CFG["phases"], delay=fit_delay(ROOT)))
                write(ROOT / "competitor.json", cfg["phases"]["delay"])
            tx = cloud.parallel(
                lambda i: int(
                    cloud.remote(
                        state, i, "cat /sys/class/net/eth0/statistics/tx_bytes"
                    )
                ),
                range(4),
            )
            age = time.time() - start
            forecast = (age + 180) * 0.5 / 3600 + (sum(tx) / 2**30 + 1) * 0.01
            write(
                ROOT / f"budget-{ix:03}.json",
                {"age": age, "tx": tx, "forecast": forecast},
            )
            require(
                age + 180 < (cloud.MAX_AGE if f else 3000)
                and forecast < (2.65 if f else 0.80),
                "stop at budget guard",
            )
            clocks(cmds, 6.5)
            print("Starting", r["run_id"], flush=True)
            s = trial(
                ROOT / r["run_id"],
                cfg,
                r,
                BINARY,
                deployment=deploy,
                phases=cfg["phases"][r["schedule"]],
            )
            if not f:
                require(s["quality_ok"], "invalid pilot, stop")
            print("Quality", s["quality_ok"], flush=True)
    finally:
        cleanup(prefix)


def cleanup(prefix):
    cloud.cleanup(prefix)
    if (ROOT / "lock.json").exists() and not (ROOT / "cleanup.json").exists():
        write(
            ROOT / "cleanup.json",
            {"prefix": prefix, "verified_empty": True, "finished": time.time()},
        )


if __name__ == "__main__":
    prefix = cloud.identity()
    if sys.argv[1:] == ["cleanup"]:
        cleanup(prefix)
    elif sys.argv[1:] == ["check"]:
        cloud.preflight(prefix)
    elif sys.argv[1:] == ["pilot"]:
        setup(prefix, 0, "PILOT")
    elif (
        len(sys.argv) == 4
        and sys.argv[1] == "confirm"
        and sys.argv[2] in ("1", "2", "3")
    ):
        setup(prefix, int(sys.argv[2]), sys.argv[3])
    else:
        raise ValueError("unknown action")
