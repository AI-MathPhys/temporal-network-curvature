"""Measure LED directions and body axes around the tracked centers."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import cv2 as cv
import numpy as np

from detect import sha
from track import track


def extract(p, cache):
    t, a, _g, k, _r = track(p, cache)
    path = cache / (p.name + "_markers.npz")
    if not np.isfinite(a[k:]).all():
        raise ValueError("Missing centers")
    cap = cv.VideoCapture(str(p / "robotarium_video.mp4"))
    cap.set(1, k)
    n = 44
    coords = np.arange(-n, n + 1)
    output = np.full((len(t), 8, 8), np.nan)
    ker = np.ones((7, 7), np.uint8)
    for i in range(k, len(t)):
        ok, f = cap.read()
        if not ok or abs(cap.get(0) / 1000 - t[i]) > 0.002:
            raise ValueError("frame sync")
        centers = np.rint(a[i]).astype(int)
        patches = np.stack(
            [f[y - n : y + n + 1, x - n : x + n + 1] for x, y in centers]
        )
        b, m, l = patches.astype(np.int16).transpose(3, 0, 1, 2)
        for j, col in enumerate((2 * m - l - b, 2 * b - l - m)):
            w = np.maximum(col - 110, 0)
            mass = w.sum(axis=(1, 2))
            output[i, :, 3 * j] = w.sum(axis=1) @ coords / (mass + 0.01)
            output[i, :, 3 * j + 1] = -w.sum(axis=2) @ coords / (mass + 0.01)
            output[i, :, 3 * j + 2] = mass / 200
        for j, patch in enumerate(patches):
            mask = cv.threshold(
                cv.cvtColor(patch, cv.COLOR_BGR2GRAY), 75, 255, cv.THRESH_BINARY_INV
            )[1]
            c = max(
                cv.findContours(
                    cv.morphologyEx(mask, cv.MORPH_CLOSE, ker),
                    cv.RETR_EXTERNAL,
                    cv.CHAIN_APPROX_SIMPLE,
                )[0],
                key=cv.contourArea,
                default=None,
            )
            if c is not None:
                (_, size, deg) = cv.minAreaRect(c)
                output[i, j, 6:] = [
                    -np.deg2rad(deg),
                    cv.contourArea(c) / max(1, size[0] * size[1]),
                ]
    cap.release()
    np.savez_compressed(
        path,
        markers=output,
        video_hash=sha(p / "robotarium_video.mp4"),
        center_hash=sha(cache / (p.name + ".npz")),
    )
    print("markers", p.name, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("batch", type=Path)
    ap.add_argument("--seed", type=int, default=910001)
    ap.add_argument("--cache", type=Path, default=Path("cache"))
    args = ap.parse_args()
    cv.setNumThreads(1)
    folders = sorted((args.batch / "returned").glob(f"tnc_v13_*_{args.seed}"))
    if len(folders) != 4:
        raise ValueError("Need four conditions")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda p: extract(p, args.cache), folders))
