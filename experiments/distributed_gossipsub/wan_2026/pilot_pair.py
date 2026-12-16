"""Two-node feasibility and calibration only. Never provision or modify the main design."""
import argparse
import json
import sys
from datetime import datetime, timezone
from pathlib import Path
import subprocess
import time

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base / "source"))
from experiments.distributed_gossipsub.digitalocean import controller as ctl
from experiments.distributed_gossipsub.digitalocean.design import design, digest, write
from experiments.distributed_gossipsub.digitalocean.model import load_result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", choices=["prepare", "timing", "first", "F0", "F1", "audit"])
    args = parser.parse_args()
    root = base / "do-pilot-261212"
    binary = base / "wan-linux"
    sha = digest(binary.read_bytes())
    cfg, rows = design("primary")
    rows = [r for r in rows if r["stage"] in ("F0", "F1")]
    assert len(rows) == 39 and all(r["layout"] == "primary" for r in rows)
    cfg["infrastructure"].update(size="s-4vcpu-8gb-240gb-intel",
                                  disk_gb_per_vm=240, cpu="shared")
    cfg["programme"] = "pilot_only_shared_sfo3_nyc3"
    cfg["stages"] = {k: cfg["stages"][k] for k in ("F0", "F1")}
    cfg["status"] = "pilot_design"
    spec = {"config": cfg, "rows": rows, "worker": sha}
    if args.stage == "prepare":
        root.mkdir(exist_ok=False)
        write(root / "pilot.json", spec)
        print(sha, len(rows), cfg["clock_targets"])
        return
    if spec != json.loads((root / "pilot.json").read_text()):
        raise ValueError("pilot design or worker changed")
    pending = []
    for r in rows:
        dest = root / r["run_id"]
        if dest.exists():
            if pending:
                raise ValueError("results out of order")
            load_result(dest, r, sha)
        else:
            pending.append(r)
    print("Verified", len(rows) - len(pending), "of", len(rows))
    if args.stage == "audit":
        return
    inventory = root / "inventory.json"
    key = Path.home() / ".ssh" / "tnc-pilot-261212"
    if args.stage == "timing":
        hosts = json.loads(inventory.read_text(encoding="utf-8-sig"))
        def sample(h):
            cmd = ["ssh", "-i", str(key), "-o", "BatchMode=yes", "-o", "IdentitiesOnly=yes",
                   "-o", "StrictHostKeyChecking=yes", "-o", "ConnectTimeout=10",
                   "-o", "UserKnownHostsFile=" + str(root / "hosts"),
                   "root@" + h["public"], "chronyc -c tracking && chronyc -n sources"]
            out = subprocess.check_output(cmd, text=True, timeout=20)
            try:
                bound = ctl.check_clock(out.splitlines()[0])
            except ValueError:
                bound = None
            return {"region": h["region"], "bound_ms": bound, "output": out}
        data = ctl.parallel(sample, hosts)
        stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
        write(root / ("clock_" + stamp + ".json"), data)
        print(data)
        return
    if not pending:
        return
    if args.stage == "first" and len(pending) != len(rows):
        raise ValueError("first trial already attempted")
    if args.stage == "F1" and pending[0]["stage"] != "F1":
        raise ValueError("F0 incomplete")
    todo = pending[:1] if args.stage == "first" else [r for r in pending if r["stage"] == args.stage]
    if not todo:
        return
    deadline = time.monotonic() + 3600
    dep = ctl.remote("primary", inventory, key, binary, known_hosts=root / "hosts")
    for r in todo:
        if time.monotonic() > deadline:
            raise TimeoutError("pilot session time exceeded")
        result = ctl.trial(root / r["run_id"], cfg, r, binary, dep)
        print({k: result[k] for k in ("run","quality_ok","phase_median_ms","phase_p95_ms","deadline_reach")}, flush=True)
        load_result(root / r["run_id"], r, sha)


if __name__ == "__main__":
    main()
