"""Detect entries with hysteresis. Only the information phase is logged."""

import itertools

import numpy as np
from scipy.optimize import linear_sum_assignment


def episodes(t, xy, radius=0.46, sep=0.54, dwell=0.30):
    result = []
    for i, j in itertools.combinations(range(8), 2):
        d = np.linalg.norm(xy[:, i] - xy[:, j], axis=1)
        starts = np.flatnonzero((d <= radius) & np.r_[True, d[:-1] > radius])
        ends = np.flatnonzero((d <= radius) & np.r_[d[1:] > radius, True])
        resets = np.flatnonzero(d >= sep)
        ready = 0
        for a, b in zip(starts, ends, strict=True):
            if a < ready or t[b] - t[a] < dwell - 1e-9:
                continue
            hit = np.searchsorted(t, t[a] + dwell - 1e-9)
            h = np.searchsorted(resets, hit)
            ready = resets[h] if h < len(resets) else len(t)
            result.append(
                {
                    "i": i,
                    "j": j,
                    "start_s": t[a],
                    "time_s": t[hit],
                    "distance_m": d[hit],
                    "rearm_s": t[ready] if ready < len(t) else None,
                    "min_m": d[a:ready].min(),
                }
            )
    return sorted(result, key=lambda x: x["time_s"])


def match(pred, ref, tol=1.0):
    # Maximum one-to-one matching within each pair and time tolerance.
    cost = np.array(
        [
            [
                abs(x["time_s"] - y["time_s"])
                if (x["i"], x["j"]) == (y["i"], y["j"])
                else np.inf
                for y in ref
            ]
            for x in pred
        ]
    ).reshape(len(pred), len(ref))
    ii, jj = linear_sum_assignment(np.where(cost <= tol, cost, 1e6))
    return {int(j): int(i) for i, j in zip(ii, jj) if cost[i, j] <= tol}
