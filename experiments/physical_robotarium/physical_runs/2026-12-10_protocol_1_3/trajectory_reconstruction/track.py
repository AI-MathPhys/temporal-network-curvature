"""Identity tracking from the prescribed layout only, without endpoint matching."""

from pathlib import Path

import cv2 as cv
import numpy as np
from scipy.ndimage import median_filter
from scipy.optimize import linear_sum_assignment
from scipy.spatial.distance import cdist


def glare(frame):
    g = cv.cvtColor(frame, cv.COLOR_BGR2GRAY)
    m = cv.morphologyEx(
        ((g <= 85) | (g >= 235)).astype("uint8"),
        cv.MORPH_CLOSE,
        np.ones((11, 11), np.uint8),
    )
    cs = cv.findContours(m, cv.RETR_EXTERNAL, cv.CHAIN_APPROX_SIMPLE)[0]
    return np.array(
        [
            cv.minAreaRect(c)[0]
            for c in cs
            if 1500 < cv.contourArea(c) < 5000 and max(cv.minAreaRect(c)[1]) < 95
        ]
    ).reshape(-1, 2)


def darker(frame, remove_spurs=False):
    """Separate a chassis from the dark arena border when glare recovery fails."""
    g = cv.cvtColor(frame, cv.COLOR_BGR2GRAY)
    m = cv.morphologyEx((g <= 65).astype("uint8"), cv.MORPH_CLOSE, np.ones((7, 7), np.uint8))
    if remove_spurs:
        m = cv.morphologyEx(m, cv.MORPH_OPEN, cv.getStructuringElement(cv.MORPH_ELLIPSE, (7, 7)))
    candidates = []
    for contour in cv.findContours(m, cv.RETR_EXTERNAL, cv.CHAIN_APPROX_SIMPLE)[0]:
        area = cv.contourArea(contour)
        if 1500 < area < 5000:
            center, (w, h), _ = cv.minAreaRect(contour)
            if 35 < min(w, h) and max(w, h) < 85 and area > 0.5*w*h:
                candidates.append(center)
    return np.array(candidates).reshape(-1, 2)


def layout(seed):
    ids = np.random.default_rng(seed).permutation(np.arange(2, 8))
    a = np.zeros((8, 2))
    for i, s in enumerate([-1, 1]):
        a[i] = [s * 0.7, -0.6]
        a[ids[i * 3 : i * 3 + 3]] = [[s * 1.1, y] for y in (-0.6, 0, 0.6)]
    return a


def track(folder, cache=Path("cache"), kind=0):
    z = np.load(cache / (folder.name + ".npz"))
    t = z["t"]
    start = z["offsets"]
    pts = z["observations"][:, kind : kind + 2]
    seed = int(folder.name.split("_")[-1])
    home = layout(seed) * [540, -540] + [910, 535]

    def get(i):
        return pts[start[i] : start[i + 1]]

    def init(i):
        d = cdist(home, get(i))
        if d.shape[1] != 8:
            return np.inf
        return d[linear_sum_assignment(d)].max()

    # Long middleware retries can place the first valid layout after 80 s.
    # Keep the original spatial gate and accept only the first qualifying frame.
    anchor = next((i for i in np.flatnonzero(t > 8) if init(i) < 50), None)
    if anchor is None:
        raise ValueError(f"No eight-robot starting layout in {folder.name}")
    a = np.full((len(t), 8, 2), np.nan)
    recovered = np.zeros(a.shape[:2], bool)
    cap = None
    gap = np.full((len(t), 8), np.nan)
    a[anchor] = get(anchor)[linear_sum_assignment(cdist(home, get(anchor)))[1]]
    for sign in [1, -1]:
        prev = a[anchor]
        for k in range(
            anchor + sign, len(t) if sign > 0 else max(0, anchor - 375), sign
        ):
            p = get(k)
            if len(p) < 1:
                continue
            d = cdist(prev, p)
            rows, cols = linear_sum_assignment(d)
            ok = d[rows, cols] < 30
            r = rows[ok]
            c = cols[ok]
            a[k, r] = p[c]
            if sign == 1 and len(r) < 8:
                if cap is None:
                    cap = cv.VideoCapture(str(folder / "robotarium_video.mp4"))
                # Decode small gaps in sequence rather than seeking a keyframe
                # repeatedly for intermittent glare on adjacent frames.
                pos = int(cap.get(1))
                if 0 < k - pos <= 120:
                    for _ in range(k - pos):
                        if not cap.grab():
                            raise ValueError("Frame advance failed")
                elif pos != k:
                    cap.set(1, k)
                ok_frame, f = cap.read()
                if not ok_frame or abs(cap.get(0) / 1000 - t[k]) > 0.002:
                    raise ValueError("Frame seek failed")
                bright = glare(f)
                for u in sorted(set(range(8)) - set(r)):
                    extra = bright
                    dist = np.linalg.norm(extra - prev[u], axis=1)
                    if (dist < 30).sum() != 1:
                        extra = darker(f)
                        dist = np.linalg.norm(extra - prev[u], axis=1)
                    if (dist < 30).sum() != 1:
                        extra = darker(f, remove_spurs=True)
                        dist = np.linalg.norm(extra - prev[u], axis=1)
                    if (dist < 30).sum() == 1:
                        a[k, u] = extra[dist.argmin()]
                        recovered[k, u] = True
                        gap[k, u] = (
                            np.partition(dist, 1)[1] - dist.min()
                            if len(dist) > 1
                            else 0
                        )
            if len(p) > 1:
                gap[k, r] = np.partition(d[r], 1, axis=1)[:, 1] - d[r, c]
            else:
                gap[k, r] = 0
            prev = np.where(np.isfinite(a[k]), a[k], prev)
    if cap is not None:
        cap.release()
    return t, a, gap, anchor, recovered


def smooth(a):
    return median_filter(a, (5, 1, 1), mode="nearest")
