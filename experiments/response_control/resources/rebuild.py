"""Rebuild extension from the deposited aggregates without opening sockets."""

from pathlib import Path
import argparse, sys, os, subprocess, shutil

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
DEPOSIT = PROJECT / "data/response_control/resources"
INPUTS = [
    "trace_audit.csv",
    "service_offsets.parquet",
    "service_quantiles.csv",
    "service_curves.parquet",
    "speed_grid.json",
    "matched_replay.csv",
    "matched_exact.parquet",
    "prediction.csv",
    "live_lock.json",
    "live_pilot.csv",
    "jobs_pilot.parquet",
    "live_holdout.csv",
    "jobs_holdout.parquet",
    "live_repeat.csv",
    "jobs_repeat.parquet",
    "navigation.csv",
    "heterogeneity.csv",
    "partner_masks.csv",
]


def run():
    p = argparse.ArgumentParser()
    p.add_argument("destination", type=Path)
    dst = p.parse_args().destination.resolve()
    dst.mkdir(exist_ok=True, parents=True)
    if any(dst.iterdir()):
        raise ValueError("Use a fresh output directory")
    for name in INPUTS:
        shutil.copyfile(DEPOSIT / name, dst / name)
    env = dict(
        os.environ,
        SERVICE_OUTPUT=str(dst),
        RC_OUTPUT=str(DEPOSIT.parent),
        OMP_NUM_THREADS="1",
        OPENBLAS_NUM_THREADS="1",
        MKL_NUM_THREADS="1",
        NUMBA_NUM_THREADS="1",
        PYTHONPATH=os.pathsep.join(map(str, [HERE, HERE.parent, PROJECT / "src"])),
    )
    for cmd in ["certificates", "queues", "allocation", "diagnostics", "figures"]:
        subprocess.run([sys.executable, str(HERE / (cmd + ".py"))], env=env, check=True)
    subprocess.run(
        [sys.executable, "-m", "pytest", "-q", str(HERE / "test_resources.py")],
        env=env,
        check=True,
    )


if __name__ == "__main__":
    run()
