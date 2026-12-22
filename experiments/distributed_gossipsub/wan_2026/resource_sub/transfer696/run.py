"""Single, revision-pinned deployment. No entry point outside GitHub Actions."""
import ipaddress
import json
import os
import sys
import time
from pathlib import Path
import fleet as cloud
from fleet import require
from core.controller import clocks, trial, check_clock
from core.design import digest, write

def resample(state):
    # Request additional samples only between trials from the configured sources.
    cloud.parallel(lambda i: cloud.remote(state,i,"chronyc refresh && chronyc burst 2/4"),range(4))
    time.sleep(12)
    cloud.parallel(lambda i: cloud.remote(state,i,"chronyc reselect"),range(4))

def ready(cmds,start,limit,state):
    # Wait up to ten minutes before a start. The timing thresholds never change.
    deadline=min(start+limit-300,time.time()+600)
    refresh_at=time.time()+110
    while time.time()<deadline:
        try:
            return clocks(cmds,6.5)
        except ValueError:
            if time.time()>refresh_at:
                resample(state)
                refresh_at=time.time()+150
            time.sleep(8)
    raise RuntimeError("6.5 ms readiness wait exhausted or time guard")

def measure(prefix,f,h):
    from hosted import ROOT, BINARY, WORKER
    from transfer696.design import prepare,SITES
    cfg,rows=prepare(f,h)
    require(f in (2,3),"only unfinished deployments")
    # Run 50982018387 stopped before start 97. Preserve the original order.
    start_index=96 if f==2 else 0
    rows=rows[start_index:]
    if f==2:
        names="".join(r["run_id"]+"\n" for r in rows)
        require(len(rows)==128 and digest(names.encode())==
            "d283c0f0c4c12c5a9de3dce1098cdef09136a58dbf898d321e194cf77c8d9d77","wrong suffix")
    require(digest(BINARY.read_bytes())==WORKER and cloud.SITES==SITES,"build or regions")
    grant=json.loads(os.environ.pop("START_GRANT"))
    require(grant["expires"]>time.time()+720 and "refresh" not in grant,"startup lifetime")
    os.environ["TNC_TOKEN"]=grant["access"]
    require(cloud.request("/account")["account"]["team"]["name"]==os.environ["RS_TEAM"],"wrong team")
    require(not any(x["name"].startswith("tncrs-") for x in cloud.listing("droplets","droplets")),"another rental")
    limit=18000 if f else 3600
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
            "analysis_group": "SG696",
            "machine": cloud.machine(prefix)[0],
            "created": start,
            "commit": os.environ["GITHUB_SHA"],
            "binary": WORKER,
            "plan": h,
        },
    )
    try:
        cloud.provision(state, prefix, addr, BINARY)
        del os.environ["TNC_TOKEN"]
        cmds = [cloud.ssh(state, i) for i in range(4)]
        deploy = ([cloud.overlay(i) for i in range(4)], cmds, "/root/pilot")
        # Require three consecutive strict readiness checks before publishing.
        readings = []
        attempts=[]
        for index in range(85):
            if index in (16,37,58):
                resample(state)
                readings.clear()
            try:
                q=clocks(cmds, float("inf"))
                bound=sum(sorted(map(check_clock,q))[-2:])
                attempts.append(bound)
                if bound>6.5:
                    raise ValueError("preflight")
                readings.append(q)
            except ValueError:
                readings.clear()
            if len(readings) == 3:
                break
            time.sleep(6)
        write(ROOT/"startup-bounds.json",attempts)
        require(len(readings) == 3, "6.5 ms pairwise readiness failed")
        write(ROOT / "readiness.json", readings)
        for ix, r in enumerate(rows,start=start_index):
            tx = cloud.parallel(
                lambda i: int(
                    cloud.remote(
                        state, i, "cat /sys/class/net/eth0/statistics/tx_bytes"
                    )
                ),
                range(4),
            )
            age = time.time() - start
            forecast = (age + 480) * 0.5 / 3600 + (sum(tx) / 2**30 + 1) * 0.01
            write(
                ROOT / f"budget-{ix:03}.json",
                {"age": age, "tx": tx, "forecast": forecast},
            )
            require(
                age + 300 < limit
                and forecast < (3.25 if f else 1.00),
                "stop at budget guard",
            )
            ready(cmds,start,limit,state)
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
                        attempt == 2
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
                    ready(cmds,start,limit,state)
            if not f:
                require(s["quality_ok"], "invalid pilot, stop")
            print("Quality", s["quality_ok"], flush=True)
            if f and (ix + 1) % 28 == 0:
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
        os.environ.pop("TNC_TOKEN",None)

def main():
    e=os.environ
    f=int(e["NUMBER"])
    h=e["LOCK"]
    require(f in range(4) and e["GITHUB_EVENT_NAME"]=="workflow_dispatch"
        and e["GITHUB_RUN_ATTEMPT"]=="1" and e["PILOT_RUN"]==e["GITHUB_RUN_ID"]
        and e["APPROVED"]==e["GITHUB_SHA"]+":"+str(f)+":"+h,"unapproved job")
    prefix=cloud.identity()
    if sys.argv[1:]==["measure"]:
        measure(prefix,f,h)
    elif sys.argv[1:]==["remove"]:
        g=json.loads(e.pop("RS_CURRENT"))
        for attempt in range(5):
            try:
                if g["expires"]<time.time()+120:
                    import campaign
                    g=campaign.refresh(g)
                    print("Emergency renewal for cleanup",flush=True)
                e["TNC_TOKEN"]=g["access"]
                require(cloud.request("/account")["account"]["team"]["name"]==e["RS_TEAM"],"wrong team")
                cloud.cleanup(prefix)
                break
            except (OSError,cloud.Fail):
                if attempt==4: raise
                time.sleep(8)
        write(Path("cleanup.json"),dict(verified_empty=True,finished=time.time(),prefix=prefix,
              fleet=f,commit=e["GITHUB_SHA"],revocation_requested=False))
    else:
        raise RuntimeError("unknown action")

if __name__=="__main__":
    main()
