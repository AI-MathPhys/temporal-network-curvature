"""Budget and telemetry wrapper for the Singapore study. Does not allocate machines."""

from capacity import base, private
from budget60 import status, usage_update
import sys, json, time, subprocess
from pathlib import Path

plan = base.parent / "study"
sys.path.insert(0, str(plan))
import study

root = base / "measurements"


def ensure_open():
    if not (private / "armed").is_file() or (private / "finish").exists():
        raise RuntimeError("Must have independent teardown armed")
    if status()["stop"]:
        raise RuntimeError("Budget reserve reached")
    if not (base / "started.json").is_file():
        raise RuntimeError("Missing launch receipt")


def run(stage, limit):
    ensure_open()
    cfg, rows = study.design()
    if study.metadata(cfg, rows) != study.read(plan / "plan/design.json"):
        raise RuntimeError("Study design mismatch")
    args = [
        "study.py",
        "live",
        str(root),
        "--stage",
        stage,
        "--limit",
        str(limit),
        "--inventory",
        str(private / "wg.json"),
        "--key",
        str(private / "worker"),
        "--known-hosts",
        str(private / "hosts"),
    ]
    if stage == "F4":
        args += ["--lock-sha256", (base / "phase-lock.sha256").read_text().strip()]
    original = study.controller.trial

    def guarded(path, cfg, r, binary, dep, phases=None):
        ensure_open()
        for attempt in range(3):
            try:
                summary = original(path, cfg, r, binary, dep, phases=phases)
                break
            except (RuntimeError, ValueError, subprocess.SubprocessError):
                # A manifest is written before the start command. Never retry measured trials.
                if attempt == 2 or (path / "manifest.json").exists():
                    raise
                if path.exists():
                    if any(f.suffix != ".stderr" for f in path.iterdir()):
                        raise
                    dest = base / "prestart" / (path.name + "_" + str(time.time_ns()))
                    dest.parent.mkdir(exist_ok=True)
                    path.rename(dest)
                time.sleep(15)
                ensure_open()
        cost = usage_update(path)
        rec = dict(
            order=r["order"],
            trial=r["run_id"],
            pass_qc=summary["quality_ok"],
            clock_ms=summary["max_clock_ms"],
            worst_p95_ms=max(h["p95_ms"] for h in summary["host_stats"]),
            **cost,
        )
        with (base / "progress.jsonl").open("a") as f:
            f.write(json.dumps(rec) + "\n")
        if cost["stop"]:
            raise RuntimeError("Time or cost limit")
        if (
            not summary["mesh_connected"]
            or summary["counts"].get("published") != 800
            or any(
                summary["counts"].get(x, 0)
                for x in ["drops", "clock_violation", "failed"]
            )
        ):
            raise RuntimeError("Integrity failure")
        return summary

    study.controller.trial = guarded
    sys.argv = args
    study.main()


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("F0", "F1", "F4"):
        raise ValueError("expected stage and limit")
    run(sys.argv[1], int(sys.argv[2]))
