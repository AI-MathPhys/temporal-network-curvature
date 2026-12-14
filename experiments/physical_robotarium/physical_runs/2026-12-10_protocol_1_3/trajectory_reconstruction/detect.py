"""Extract unlabeled chassis centers at native frame rate. No outcome data used."""

import argparse
import hashlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import cv2 as cv
import numpy as np


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def get_frames(video):
    cap = cv.VideoCapture(str(video))
    if not cap.isOpened() or tuple(cap.get(i) for i in (3, 4, 5)) != (1920, 1080, 25):
        raise ValueError(f"Unexpected video format: {video}")
    n = int(cap.get(cv.CAP_PROP_FRAME_COUNT))
    kernel = np.ones((7, 7), np.uint8)
    centers = []
    times = []
    offsets = [0]
    while True:
        ok, f = cap.read()
        if not ok:
            break
        times.append(cap.get(cv.CAP_PROP_POS_MSEC) / 1000)
        mask = cv.threshold(
            cv.cvtColor(f, cv.COLOR_BGR2GRAY), 75, 255, cv.THRESH_BINARY_INV
        )[1]
        m = cv.morphologyEx(mask, cv.MORPH_CLOSE, kernel)
        for c in cv.findContours(m, cv.RETR_EXTERNAL, cv.CHAIN_APPROX_SIMPLE)[0]:
            a = cv.contourArea(c)
            if not 1150 < a < 5700:
                continue
            (x, y), (w, h), _theta = cv.minAreaRect(c)
            if 32 < min(w, h) and max(w, h) < 100 and a / (w * h) > 0.45:
                mm = cv.moments(c)
                centers.append((x, y, mm["m10"] / a, mm["m01"] / a, a, w, h))
        offsets.append(len(centers))
    cap.release()
    if len(times) != n or not np.allclose(np.diff(times), 0.04, atol=0.001):
        raise ValueError(f"Check PTS or frame count: {len(times)}/{n}, {times[:5]}")
    return {"t": times, "offsets": offsets, "observations": np.asarray(centers)}


def extract(folder, output):
    video = folder / "robotarium_video.mp4"
    target = output / (folder.name + ".npz")
    h = sha(video)
    if target.exists() and str(np.load(target)["video_hash"]) == h:
        return
    data = get_frames(video)
    np.savez_compressed(target, video_hash=h, **data)
    print(
        folder.name,
        len(data["t"]),
        "frames, counts",
        np.unique(np.diff(data["offsets"]), return_counts=True),
        flush=True,
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("batch", type=Path)
    ap.add_argument("--seed", type=int, default=910001)
    ap.add_argument("--cache", type=Path, default=Path("cache"))
    args = ap.parse_args()
    args.cache.mkdir(exist_ok=True, parents=True)
    cv.setNumThreads(1)
    folders = sorted((args.batch / "returned").glob(f"tnc_v13_*_{args.seed}"))
    if len(folders) != 4:
        raise ValueError("Need four returned conditions")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda p: extract(p, args.cache), folders))
