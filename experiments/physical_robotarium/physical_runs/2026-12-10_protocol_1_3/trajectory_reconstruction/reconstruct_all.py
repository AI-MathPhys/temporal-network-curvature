"""Validate the source inventory, extract tracks and report the full study."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import cv2 as cv
import numpy as np

from cohort import ROOT, bundle, collect, read_table
import detect
import markers


def extract(args):
    folder, cache, source = args
    cv.setNumThreads(1)
    if detect.sha(folder / "log.txt") != source["log_sha256"]:
        raise ValueError("Wrong log: "+folder.name)
    if detect.sha(folder / "robotarium_video.mp4") != source["video_sha256"]:
        raise ValueError("Wrong video: "+folder.name)
    detect.extract(folder, cache)
    path = cache / (folder.name + "_markers.npz")
    if path.exists():
        with np.load(path) as z:
            if (str(z["video_hash"]) == source["video_sha256"] and
                    str(z["center_hash"]) == detect.sha(cache / (folder.name + ".npz"))):
                return
    markers.extract(folder, cache)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch", type=Path, default=ROOT.parent)
    parser.add_argument("--cache", type=Path, default=Path("cache"))
    parser.add_argument("--out", type=Path, default=ROOT / "cohort")
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    args.cache.mkdir(exist_ok=True, parents=True)
    tasks = [(args.batch / "returned" / r["run"], args.cache, r)
             for r in read_table(ROOT/"cohort/sources.csv") if not r["run"].endswith("910001")]
    missing = [str(p / "robotarium_video.mp4") for p, _, _ in tasks
               if not (p / "robotarium_video.mp4").is_file()]
    if missing:
        raise FileNotFoundError("Supply the recordings listed in sources.csv:\n"+"\n".join(missing))
    with ProcessPoolExecutor(args.workers) as pool:
        list(pool.map(extract, tasks))
    bundle(args.batch, args.cache, args.out, range(910002, 910011))
    collect(args.cache, args.out)
