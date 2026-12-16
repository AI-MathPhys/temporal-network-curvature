"""One-shot launcher. No resources unless the Singapore four-region gate passes."""

import sys, subprocess, os, time, json, ipaddress, shutil, urllib.request
from pathlib import Path
import capacity as cap
from capacity import prefix, private, config, base
import budget60 as budget
import workers
import startup
import study

if not __debug__:
    raise RuntimeError("Do not run optimized Python")
sites = cap.original * 2
names = [f"{prefix}-{i}-{s}" for i, s in enumerate(sites)]
marker = base / "started.json"
finish = private / "finish"
cleared = base / "teardown.json"
armed = private / "armed"
pubkey = private / "worker.pub"
root = base / "measurements"
env = {
    k: v
    for k, v in os.environ.items()
    if not k.upper().startswith(("DIGITALOCEAN_", "DOCTL_"))
}


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def api(*args, change=False):
    cmd = [
        str(cap.cli),
        "--config",
        str(config),
        "--context",
        prefix,
        "--http-retry-max",
        "0",
        "--output",
        "json",
        "compute",
        *map(str, args),
    ]
    p = subprocess.run(cmd, capture_output=True, env=env, timeout=45)
    if p.returncode:
        import re
        details=re.sub(r"[^a-zA-Z0-9 .:()_-]", " ", p.stderr.decode(errors="replace"))[-280:]
        details=re.sub(r"[A-Za-z0-9_-]{28,}", "[redacted]",details)
        raise RuntimeError("doctl failed: "+" ".join(args[:2])+" "+details)
    return None if change else json.loads(p.stdout)


def owned():
    rows = api("droplet", "list")
    check(isinstance(rows, list), "missing Droplet list")
    live = {}
    for h in rows:
        if h["name"] not in names:
            continue
        i = names.index(h["name"])
        stamp = private / f"slot-{i}.id"
        check(
            marker.is_file()
            and (private / f"create-{i}").is_file()
            and h["region"]["slug"] == sites[i]
            and h["size_slug"] == "c-4"
            and i not in live,
            "Ownership mismatch",
        )
        if not stamp.exists():
            with stamp.open("x") as f:
                f.write(str(h["id"]))
        check(stamp.read_text() == str(h["id"]), "Different matching resource")
        live[i] = h
    return live


def study_key():
    keys = api("ssh-key", "list")
    check(isinstance(keys, list), "missing SSH key list")
    matches = [x for x in keys if x["name"] == prefix]
    if not matches:
        return None
    (row,) = matches
    check(
        marker.is_file()
        and pubkey.read_text().split()[:2] == row["public_key"].split()[:2],
        "unrecognized SSH key",
    )
    return str(row["id"])


def clean():
    check(marker.is_file(), "no campaign")
    finish.touch(exist_ok=True)
    for i, h in owned().items():
        if h["status"] not in ("new", "archive"):
            try:
                api("droplet", "delete", str(h["id"]), "--force", change=True)
            except (RuntimeError, subprocess.TimeoutExpired):
                continue
    kid = study_key()
    if kid:
        api("ssh-key", "delete", kid, "--force", change=True)
    return not owned() and study_key() is None


def cleanup_loop():
    empty = 0
    for _ in range(48):
        try:
            empty = empty + 1 if clean() else 0
            latest = max(
                [p.stat().st_mtime for p in private.glob("create-*")]
                + [marker.stat().st_mtime]
            )
            if empty >= 2 and time.time() - latest > 75:
                info = dict(verified_empty=True, epoch=time.time(), **budget.status())
                tmp = cleared.with_suffix(".tmp")
                tmp.write_text(json.dumps(info))
                tmp.replace(cleared)
                print("Cleanup confirmed", info, flush=True)
                return
        except Exception as e:
            empty = 0
            print("Check cleanup:", type(e).__name__, flush=True)
        time.sleep(12)
    raise RuntimeError("Verify cleanup manually now")


def power():
    import ctypes
    data=(ctypes.c_ubyte*12)()
    check(ctypes.windll.kernel32.GetSystemPowerStatus(ctypes.byref(data)), "Windows power reading unavailable")
    return data[0],data[2]


def watch():
    check(
        marker.is_file() and budget.start_file.is_file() and not finish.exists(),
        "no active run",
    )
    if sys.platform == "win32":
        # Ask Windows to avoid automatic idle sleep only while cleanup is armed.
        import ctypes

        check(
            ctypes.windll.kernel32.SetThreadExecutionState(0x80000001),
            "idle sleep guard unavailable",
        )
    armed.touch(exist_ok=False)
    while not finish.exists():
        try:
            stamp = max(
                [
                    p.stat().st_mtime
                    for p in [marker, base / "progress.jsonl", private / "heartbeat"]
                    if p.is_file()
                ]
            )
            ac,percent=power()
            if ac!=1 and (percent<=27 or percent==255):
                print("Battery low, triggering cleanup", flush=True)
                break
            if budget.status()["stop"] or time.time() - stamp > 900:
                break
        except Exception:
            break
        time.sleep(8)
    cleanup_loop()


def validate():
    from continuation import previous
    previous()
    priorB=base.parent/"continuation"
    receipt=study.read(priorB/"teardown.json")
    check(receipt["verified_empty"] and receipt["pre_tax_estimate"]<2.1 and not (priorB/"measurements").exists(),"replacement preflight not cleared")
    check(
        study.metadata(*study.design()) == study.read(study.BASE / "plan/design.json"),
        "modified plan",
    )
    check(
        all(
            study.sha(study.BASE / "plan" / k) == v
            for k, v in study.read(study.BASE / "plan/SHA256.json").items()
        ),
        "modified artifact",
    )
    check(
        study.design()[0]["sites"] == cap.original
        and workers.REGIONS == sites
        and len(study.design()[1]) == 252,
        "plan mismatch",
    )
    check(
        all(shutil.which(tool) for tool in ["ssh", "scp", "ssh-keygen"]),
        "SSH tools missing",
    )
    check(
        not any(
            p.exists()
            for p in [
                marker,
                cleared,
                finish,
                armed,
                root,
                workers.key,
                pubkey,
                budget.start_file,
                base / "phase-lock.sha256",
                base / "progress.jsonl",
            ]
        ),
        "already launched or stale artifacts",
    )


def alive():
    check(
        armed.is_file()
        and not finish.exists()
        and not budget.status()["stop"]
        and watchdog.poll() is None,
        "watchdog or cost stop",
    )


def local(*args, timeout=180):
    alive()
    subprocess.run(
        [sys.executable, "-u", *map(str, args)],
        cwd=base,
        check=True,
        timeout=timeout,
        env=env,
    )
    alive()
    (private / "heartbeat").touch()


def provision():
    alive()
    api("ssh-key", "import", prefix, "--public-key-file", pubkey, change=True)
    for attempt in range(12):
        alive()
        kid=study_key()
        if kid:break
        time.sleep(3)
    check(kid, "key registration")
    for i in (2, 6, 0, 4, 1, 5, 3, 7):
        alive()
        check(budget.status()["hours"] < 0.15, "fleet took too long")
        (private / f"create-{i}").touch(exist_ok=False)
        api(
            "droplet",
            "create",
            names[i],
            "--image",
            "ubuntu-24-04-x64",
            "--region",
            sites[i],
            "--size",
            "c-4",
            "--ssh-keys",
            kid,
            "--user-data-file",
            private / (names[i] + ".sh"),
            change=True,
        )
        print("Submitted slot", i, flush=True)
    for _ in range(36):
        alive()
        fleet = owned()
        if len(fleet) == 8 and all(h["status"] == "active" for h in fleet.values()):
            break
        time.sleep(6)
    else:
        raise RuntimeError("Incomplete fleet")
    rows = []
    for i, h in sorted(fleet.items()):
        ips = {x["type"]: x["ip_address"] for x in h["networks"]["v4"]}
        check(
            h["vcpus"] == 4
            and h["memory"] == 8192
            and not h.get("backup_ids")
            and "backups" not in h["features"],
            "unexpected plan",
        )
        rows.append(
            dict(
                slot=i,
                public=ips["public"],
                private=ips["private"],
                region=sites[i],
                size="c-4",
            )
        )
    workers.write(workers.inventory, rows)
    (private / "heartbeat").touch()
    for _ in range(35):
        alive()
        try:
            data = workers.parallel(workers.proof, rows)
            check(len({line.split()[2] for line in data}) == 8, "duplicate host keys")
            workers.hosts.write_bytes(b"".join(data))
            break
        except (subprocess.SubprocessError, ValueError):
            time.sleep(6)
    else:
        raise RuntimeError("Host proof failed")

    def cloud(h):
        subprocess.run(
            workers.command(h["public"], workers.hosts)
            + ['cloud-init status --wait && ufw status | grep -q "Status: active"'],
            check=True,
            timeout=240,
        )

    workers.parallel(cloud, rows)
    local("overlay.py", "enable", timeout=300)
    stable=0
    for _ in range(36):
        alive()
        try:
            bound=sum(sorted(workers.parallel(workers.checkhost, rows))[-2:])
            stable=stable+1 if bound<=7 else 0
            print("Preflight worst pair ms",round(bound,3),"stable samples",stable,flush=True)
            if stable>=3 or (bound<=8 and _>=33):
                break
        except (ValueError, subprocess.SubprocessError):
            stable=0
        time.sleep(10)
    else:
        raise RuntimeError("Clock preflight failed")


def execute():
    from continuation import LOCK
    with (base / "phase-lock.sha256").open("x") as f:
        f.write(LOCK + "\n")
    local("guarded60.py","F4","69",timeout=9000)
    log = [json.loads(x) for x in (base / "progress.jsonl").read_text().splitlines()]
    check([r["order"] for r in log]==list(range(184,253)), "incomplete")
    (base / "collected").touch(exist_ok=False)


def launch():
    global watchdog
    validate()
    prior=base.parent/"ops"
    check(json.loads((prior/"teardown.json").read_text())["verified_empty"] and not (prior/"measurements").exists(),"startup recovery requires verified cleanup and zero measurements")
    prior2=base.parent/"run"
    check(json.loads((prior2/"teardown.json").read_text())["verified_empty"] and not (prior2/"measurements").exists(),"second prestart not cleared")
    state = cap.status()
    print(state, flush=True)
    if not state["candidate"]:
        return
    check(
        not any(x["name"] == prefix for x in api("ssh-key", "list")),
        "key name conflict",
    )
    operator = subprocess.check_output(
        [
            "curl.exe",
            "-4",
            "-fsS",
            "--max-time",
            "10",
            "https://checkip.amazonaws.com/",
        ],
        text=True,
        timeout=15,
    ).strip()
    check(ipaddress.IPv4Address(operator).is_global, "invalid operator address")
    private.mkdir(exist_ok=True)
    startup.prepare(operator)
    state = cap.status()
    if not state["candidate"]:
        print(state, flush=True)
        return
    ac,percent=power()
    check(ac==1 or (ac==0 and 70<=percent<=100),"Need AC or substantial remaining charge for this short run")
    workers.write(marker, state)
    budget.start_file.write_text(str(time.time()))
    with (base / "watchdog.log").open("x") as log:
        watchdog = subprocess.Popen(
            [sys.executable, "-u", str(Path(__file__).resolve()), "watch"],
            cwd=base,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=log,
            stderr=subprocess.STDOUT,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        )
    try:
        for _ in range(45):
            if armed.exists():
                break
            time.sleep(1)
        alive()
        subprocess.run(
            [
                "ssh-keygen",
                "-q",
                "-t",
                "ed25519",
                "-N",
                "",
                "-C",
                prefix,
                "-f",
                str(workers.key),
            ],
            timeout=20,
            check=True,
        )
        provision()
        execute()
    finally:
        finish.touch(exist_ok=True)
        watchdog.wait(timeout=1200)
        if not cleared.exists():
            cleanup_loop()


if __name__ == "__main__":
    check(len(sys.argv) == 2, "expected explicit action")
    {"launch": launch, "watch": watch, "cleanup": cleanup_loop, "validate": validate}[
        sys.argv[1]
    ]()

