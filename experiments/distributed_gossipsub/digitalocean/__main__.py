"""Offline planning, rehearsal, and explicitly targeted live commands."""

import argparse
import json
from pathlib import Path

from .controller import remote, trial
from .design import design, digest, plan, write
from .model import freeze, load_result, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "action", choices=["plan", "rehearse", "live", "freeze", "report"]
    )
    parser.add_argument("root", type=Path, help="workspace for one campaign")
    parser.add_argument("--campaign", choices=["primary", "robust"], default="primary")
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--inventory", type=Path)
    parser.add_argument("--key", type=Path)
    parser.add_argument("--stage", choices=["F0", "F1", "F2", "F3", "F4", "F5"])
    parser.add_argument("--limit", type=int)
    parser.add_argument("--lock-sha256")
    parser.add_argument("--short", action="store_true")
    a = parser.parse_args()
    root = a.root
    if a.action == "plan":
        return plan(root)
    if not a.binary or not a.binary.is_file():
        parser.error("provide --binary pointing to the compiled worker")
    cfg, rows = design(a.campaign)
    sha = digest(a.binary.read_bytes())
    design_sha = digest(json.dumps([cfg, rows], sort_keys=True).encode())
    if a.action == "rehearse":
        if a.inventory or a.key:
            parser.error("rehearsals are loopback only")
        root.mkdir(parents=True, exist_ok=False)
        for layout in ("primary", "robust"):
            c, order = design(layout)
            for stage, k, policy in [
                ("F0", 0, "regular"),
                ("F1", 2, "bursty"),
                ("F4", 2, "staggered"),
                ("F4", 2, "synchronized"),
            ]:
                row = next(
                    r
                    for r in order
                    if r["stage"] == stage
                    and r["val_cap"] == k
                    and r["schedule"] == policy
                )
                print(
                    trial(root / row["run_id"], c, row, a.binary, short=a.short),
                    flush=True,
                )
        return
    if a.action == "freeze":
        return freeze(root, cfg, rows, sha, design_sha)
    if a.action == "report":
        return report(root, rows, sha)
    if (
        not (a.inventory and a.key and a.stage)
        or a.short
        or (a.limit is not None and a.limit < 1)
    ):
        parser.error(
            "live needs --inventory, --key and --stage; short mode is local only"
        )
    if a.stage not in cfg["stages"]:
        parser.error("unknown stage for this campaign")
    root.mkdir(parents=True, exist_ok=True)
    meta = {
        "mode": "digitalocean_live",
        "campaign": a.campaign,
        "design": design_sha,
        "worker": sha,
    }
    marker = root / "campaign.json"
    if not marker.exists():
        if any(root.iterdir()):
            raise ValueError("start in an empty directory")
        write(marker, meta)
    if json.loads(marker.read_text()) != meta:
        raise ValueError("design, executable, or mode mismatch")
    phases = None
    lock_path = root / "predictions.json"
    if a.stage not in ("F0", "F1"):
        raw = lock_path.read_bytes()
        lock = json.loads(raw)
        if (
            digest(raw) != a.lock_sha256
            or lock["worker"] != sha
            or lock["design"] != design_sha
            or lock["calibration"]
            != {
                r["run_id"]: digest(
                    (root / r["run_id"] / "checksums.json").read_bytes()
                )
                for r in rows
                if not r["requires_prediction_lock"]
            }
        ):
            raise ValueError("wrong prediction hash, calibration, design or worker")
        phases = lock["phases_ms"]
    elif lock_path.exists():
        raise ValueError("calibration already closed")
    pending = []
    for row in rows:
        if row["stage"] > a.stage:
            break
        path = root / row["run_id"]
        if row["stage"] < a.stage or path.exists():
            load_result(path, row, sha)
        else:
            pending.append(row)
    if not pending:
        print("Stage already complete")
        return
    deployment = remote(pending[0]["layout"], a.inventory, a.key, a.binary)
    for row in pending[: a.limit]:
        result = trial(root / row["run_id"], cfg, row, a.binary, deployment, phases)
        print(result, flush=True)
        if not result["quality_ok"]:
            raise RuntimeError("quality check failed; preserve trial for review")


if __name__ == "__main__":
    main()
