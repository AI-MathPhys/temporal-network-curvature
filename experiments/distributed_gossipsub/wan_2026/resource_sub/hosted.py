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
    require(os.environ.get("CONFIRM_FLEET") == str(f), "wrong fleet")
    p = Path("confirmation/plan.json")
    require(f in (1, 2, 3) and digest(p.read_bytes()) == h, "missing confirmation lock")
    plan = read(p)
    require(plan["source"]["binary"] == WORKER, "worker hash mismatch")
    geo = read(Path("continuation/geography.json"))
    require(
        f in (2, 3)
        and geo["assignment_hash"] == h
        and geo["deployments"] == [2, 3]
        and geo["sites"] == cloud.SITES == ["sfo2", "nyc1", "lon1", "sgp1"]
        and geo["deadline_ms"] == plan["grid"]["cfg"]["deadline_ms"] == 140
        and geo["separate_analysis"] is True,
        "transfer scope",
    )
    grid = plan["grid"]
    require(
        h == read(Path("confirmation/review.json"))["sha256"]
        and grid["warnings"]
        == [
            "replay does not predict 25% against both baselines",
            "all static policies pass lowest rate on average in replay",
        ]
        and grid["rates"] == {"low": 40.0, "mid": 41.0, "high": 46.0}
        and grid["budgets"] == {"low": 35, "mid": 43, "high": 64}
        and plan["source"]["regions"] == geo["training_sites"],
        "unreviewed calibration",
    )
    require(plan["source"]["machine"] == "c-4", "machine class changed")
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
    if f:
        # Prior archive contains exactly 128 complete F3 manifests and no
        # other F3 starts. A new deployment may run only the untouched suffix.
        require(f == 3 and len(rows) == 192, "suffix only")
        rows = rows[128:]
        names = "".join(r["run_id"] + "\n" for r in rows)
        require(
            len(rows) == 64
            and rows[0]["run_id"] == "F3_b06_T4_delay_low"
            and digest(names.encode()) == "3dac6e7c613221b5c7b4b593d7b475ba25476b2c77a16214c2e7691d76be177b",
            "wrong suffix",
        )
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
            "analysis_group": "Singapore transfer" if f else "pilot",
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
        for ix, r in enumerate(rows, start=128 if f else 0):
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
                and forecast < (4.00 if f else 0.80),
                "stop at budget guard",
            )
            for attempt in range(20):
                try:
                    clocks(cmds, 6.5)
                    break
                except ValueError:
                    if attempt == 19:
                        raise
                    time.sleep(6)
            print("Starting", r["run_id"], flush=True)
            path = ROOT / r["run_id"]
            for attempt in range(3):
                try:
                    s = trial(
                        path,
                        cfg,
                        r,
                        BINARY,
                        deployment=deploy,
                        phases=cfg["phases"][r["schedule"]],
                    )
                    break
                except (RuntimeError, ValueError) as exc:
                    # Start orders are issued only after manifest.json is written.
                    if (
                        not f
                        or attempt == 2
                        or not path.is_dir()
                        or (path / "manifest.json").exists()
                    ):
                        raise
                    if any(p.suffix != ".stderr" for p in path.iterdir()):
                        raise
                    saved = ROOT.parent / "unmeasured"
                    saved.mkdir(exist_ok=True)
                    path.rename(saved / (r["run_id"] + f"-{attempt}"))
                    print(
                        "Setup failed before start barrier",
                        type(exc).__name__,
                        flush=True,
                    )
                    time.sleep(7)
                    clocks(cmds, 6.5)
            if not f:
                require(s["quality_ok"], "invalid pilot, stop")
            print("Quality", s["quality_ok"], flush=True)
            if f and (ix + 1) % 24 == 0:
                checkpoint = Path(os.environ["RUNNER_TEMP"]) / "milestone.der"
                import subprocess

                with subprocess.Popen(
                    ["tar", "-czf", "-", "-C", "runs", "live"],
                    stdout=subprocess.PIPE,
                    env=cloud.env_clean(),
                ) as src:
                    subprocess.run(
                        [
                            "openssl",
                            "cms",
                            "-encrypt",
                            "-binary",
                            "-aes256",
                            "-outform",
                            "DER",
                            "-out",
                            str(checkpoint),
                            str(checkpoint.parent / "receiver.pem"),
                        ],
                        stdin=src.stdout,
                        env=cloud.env_clean(),
                        check=True,
                    )
                    require(src.wait(timeout=60) == 0, "checkpoint")
                checkpoint.replace(checkpoint.with_name("snapshot.der"))
    finally:
        if not f:
            cleanup(prefix)  # confirmation has an independent always-run teardown job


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
