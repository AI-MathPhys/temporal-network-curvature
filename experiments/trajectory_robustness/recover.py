"""Restore the original Atlas inputs without replacing existing files."""

import argparse
import csv
import hashlib
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent


def digest(path):
    sha = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(4 << 20), b""):
            sha.update(block)
    return sha.hexdigest()


def restore(row):
    path = args.root / row["local_path"]
    size = int(row["downloaded_bytes"])
    temp = path.with_suffix(path.suffix + ".part")
    if not path.exists() and not args.check:
        path.parent.mkdir(parents=True, exist_ok=True)
        if not temp.exists() or temp.stat().st_size < size:
            subprocess.run(
                [
                    "curl",
                    "-fsSL",
                    "-C",
                    "-",
                    "--retry",
                    "3",
                    "--connect-timeout",
                    "30",
                    "--speed-limit",
                    "1000",
                    "--speed-time",
                    "90",
                    "-o",
                    str(temp),
                    row["url"],
                ],
                check=True,
            )
        if temp.stat().st_size != size or digest(temp) != row["sha256"]:
            raise ValueError(temp)
        temp.rename(path)
    elif path.stat().st_size != size or digest(path) != row["sha256"]:
        raise ValueError(path)
    print("verified", path, size, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument(
        "--include",
        nargs="+",
        choices=["fish", "cells", "flights", "particles", "states", "chemistry", "prc"],
        default=["fish", "cells", "flights", "chemistry"],
    )
    parser.add_argument("--jobs", type=int, default=5)
    args = parser.parse_args()
    with (HERE / "sources.csv").open() as f:
        files = [r for r in csv.DictReader(f) if r["source"] in args.include]
    files.sort(
        key=lambda r: (
            "opensky" in r["listing_id"],
            "transition1x" in r["listing_id"],
            "simulation" in r["url"] + r["local_path"],
            -int(r["downloaded_bytes"]),
        )
    )
    with ThreadPoolExecutor(args.jobs) as pool:
        jobs = [pool.submit(restore, r) for r in files]
        for job in jobs:
            job.result()
