"""Offline checks from Git. No cloud access, third-party packages or raw logs required."""

from pathlib import Path
import csv
import hashlib
import json
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without -O so all checks are enabled.")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rows(name, n):
    with (ROOT / name).open(encoding="utf-8-sig", newline="") as f:
        a = list(csv.DictReader(f))
    assert len(a) == n, name
    return a


def check_manifest(folder, filename):
    for name, digest in json.loads(
        (folder / filename).read_text(encoding="utf8")
    ).items():
        assert sha(folder / name) == digest, name


def main():
    diagnostics = rows("do-diagnostic-261212/diagnostics.csv", 7)
    assert all(r["calibration_eligible"] == "False" for r in diagnostics)
    pilot = rows("do-pilot-261213/results.csv", 57)
    assert sum(int(r["published"]) for r in pilot) == 45600
    for filename, group, target in [
        ("results.csv", "compare", 24.853),
        ("grouped_results.csv", "grouped", 1.474),
    ]:
        data = rows("do-cal2-261213/" + filename, 32 if group == "compare" else 20)
        diffs = []
        for i in range(10):
            pair = [r for r in data if r["group"] == group and int(r["rep"]) == i]
            assert len(pair) == 2
            (g,) = [r for r in pair if r["arm"] == "curvature_guided"]
            (b,) = [r for r in pair if r["arm"] != "curvature_guided"]
            diffs.append(float(g["reach"]) - float(b["reach"]))
        assert min(diffs) > 0 and abs(statistics.mean(diffs) - target) < 0.001
    print("Two-site diagnostics, pilot and both calibration comparisons verified")
    shared = ROOT / "r8work-261213"
    check_manifest(shared / "results", "SHA256.json")
    assert (
        sha(shared / "results/predictions.json")
        == (shared / "phase-lock.sha256").read_text().strip()
    )
    data = rows("r8work-261213/results/trials.csv", 809)
    assert sum(r["eligible"] == "True" for r in data) == 797
    for label, n in [("complete_shared", 103), ("complete_strict", 68)]:
        blocks = [r["block_id"] for r in data if r[label] == "True"]
        assert len(set(blocks)) == n and all(blocks.count(k) == 7 for k in set(blocks))
    subprocess.run([sys.executable, "validate_pairs.py"], cwd=shared, check=True)
    dedicated = ROOT / "transfer60-asia/verified"
    subprocess.run([sys.executable, "verify.py"], cwd=dedicated, check=True)
    for folder, plan in [
        (shared, "proposed"),
        (ROOT / "transfer60-asia/study", "plan"),
    ]:
        design = json.loads((folder / plan / "design.json").read_text())
        for name, digest in design["scripts"].items():
            path = folder / name if name == "study.py" else folder / "core" / name
            assert sha(path) == digest, str(path)
    robot = (
        ROOT.parents[1] / "physical_robotarium/physical_runs/2026-12-10_protocol_1_3"
    )
    manifest = json.loads(
        (robot / "submission_manifest.json").read_text(encoding="utf8")
    )
    assert len({row["run_id"] for row in manifest}) == 40
    for row in manifest:
        assert sha(robot / row["script"]) == row["script_sha256"]
        report = f"{row['organization']}_{row['mechanism']}_{row['seed']}.json"
        assert (
            sha(robot / "simulation_validation/reports" / report)
            == row["validated_simulator_report_sha256"]
        )
    for trial in json.loads(
        (robot / "hardware_910001.json").read_text(encoding="utf8")
    ):
        for item in trial["returned_files"]:
            assert sha(robot / item["path"]) == item["sha256"], item["path"]
    print(
        "Verified frozen source lists, 40 Robotarium scripts and reports, and seed 910001 hardware returns"
    )
    if len(sys.argv) > 1:
        archive_dir = Path(sys.argv[1])
        for name, meta in json.loads((ROOT / "archives.json").read_text()).items():
            archive = archive_dir / name
            assert archive.stat().st_size == meta["bytes"], name
            with archive.open("rb") as f:
                assert hashlib.file_digest(f, "sha256").hexdigest() == meta["sha256"], (
                    name
                )
            print("Verified", name)


if __name__ == "__main__":
    main()
