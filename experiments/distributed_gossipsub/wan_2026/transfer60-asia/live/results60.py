"""Recompute the frozen report only after verified infrastructure cleanup."""

import json, subprocess, sys
from launch import base, cleared, root, study, check

check(cleared.exists() and (base / "collected").exists(), "campaign has not completed")
lock = (base / "phase-lock.sha256").read_text().strip()
command = [
    sys.executable,
    str(study.BASE / "study.py"),
    "report",
    str(root),
    "--lock-sha256",
    lock,
]
report = json.loads(subprocess.check_output(command, text=True))
progress = [json.loads(l) for l in (base / "progress.jsonl").read_text().splitlines()]
check([r["order"] for r in progress] == list(range(1, 253)), "unexpected trial order")
report.update(
    plan=study.read(study.BASE / "plan/design.json"),
    phase_sha256=lock,
    trials=len(progress),
    passed=sum(x["pass_qc"] for x in progress),
    cleanup=study.read(cleared),
)
(base / "results.json").write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
for x in report["comparisons"]:
    print({k: v for k, v in x.items() if k != "paired_counts"})
