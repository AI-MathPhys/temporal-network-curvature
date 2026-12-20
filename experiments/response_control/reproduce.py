"""Rebuild from published aggregates, keeping the deposited observations intact."""

import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT.parents[1]
FROZEN = PROJECT / "data/response_control"
OBSERVED = [
    "sources.csv",
    "block_audit.csv",
    "candidate_spectra.parquet",
    "local_response_results.parquet",
    "intervention_constraints.csv",
    "eligibility.csv",
    "receiver_marginals.parquet",
    "cascade_results.parquet",
    "cascade_screen.csv",
    "loopback_lock.json",
    "loopback_pilot.csv",
    "batch_lock.json",
    "prospective_validation.csv",
    "switching.csv",
]


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    dst = args.directory.resolve()
    if dst.exists() and any(dst.iterdir()):
        raise ValueError("Supply an empty output directory")
    dst.mkdir(parents=True, exist_ok=True)
    env = dict(
        os.environ,
        RC_OUTPUT=str(dst),
        PYTHONPATH=os.pathsep.join(map(str, [ROOT, PROJECT / "src"])),
        NUMBA_NUM_THREADS="1",
        OMP_NUM_THREADS="1",
        OPENBLAS_NUM_THREADS="1",
        MKL_NUM_THREADS="1",
    )
    for name in OBSERVED:
        shutil.copyfile(FROZEN / name, dst / name)
    for command in [
        "benchmarks/synthetic",
        "benchmarks/communication",
        "benchmarks/stability",
        "benchmarks/radio",
        "benchmarks/decisions",
        "benchmarks/response_identification",
        "simulation/queueing",
        "benchmarks/extensions",
        "benchmarks/scenarios",
        "benchmarks/evaluation",
        "figures/generate_main_figure",
        "figures/generate_supplementary_figures",
    ]:
        print(command, flush=True)
        subprocess.run(
            [sys.executable, str(ROOT / (command + ".py"))], env=env, check=True
        )
    subprocess.run(
        [sys.executable, "-m", "pytest", "-q", str(ROOT / "validation")],
        env=env,
        check=True,
    )


if __name__ == "__main__":
    run()
