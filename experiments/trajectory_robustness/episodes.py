"""Convert calibrated tracks to one row per episode. All indices are native frames."""

from itertools import combinations

import numpy as np
import pandas as pd
from numba import njit


def definitions(fish):
    # (entry radius, consecutive near frames, consecutive far frames, stride, exit ratio, cone)
    r, dwell, gap = (5.0, 70, 28) if fish else (25.0, 2, 2)
    default = (r, dwell, gap, 1, 1.2, False)
    grid = {"primary": default}
    for name, col, vals in [
        ("radius", 0, [2.5, 7.5] if fish else [15, 35]),
        ("dwell", 1, [14, 140] if fish else [1, 3]),
        ("gap", 2, [1, 70] if fish else [1, 3]),
        ("stride", 3, [7] if fish else [2]),
        ("exit", 4, [1.0]),
        ("cone", 5, [True] if fish else []),
    ]:
        for v in vals:
            grid[f"{name}_{v}"] = default[:col] + (v,) + default[col + 1 :]
    return grid


@njit(cache=True)
def episodes(distance, facing, radius, dwell, gap, stride, ratio, cone):
    # Durations are sampled-bin widths. An entry at a boundary has unknown onset.
    found = []
    start = confirmed = -1
    left = False
    far = 0
    boundary = True
    for t in range(len(distance)):
        d = distance[t]
        if not np.isfinite(d):
            if confirmed >= 0:
                found.append((start, confirmed, t, left, True))
            start = confirmed = -1
            far = 0
            boundary = True
            continue
        if t % stride:
            continue
        if confirmed >= 0:
            far = far + stride if d > ratio * radius else 0
            if far >= gap:
                found.append((start, confirmed, t + stride - far, left, False))
                start = confirmed = -1
                far = 0
        elif d <= radius:
            if start < 0 and (not cone or facing[t]):
                start = t
                left = boundary
            if start >= 0 and t - start + stride >= dwell:
                confirmed = t
        else:
            start = -1
        boundary = False
    if confirmed >= 0:
        found.append((start, confirmed, len(distance), left, True))
    return found


def norm(x):
    return np.sqrt(np.einsum("...i,...i->...", x, x))


def cosine(x, y):
    with np.errstate(invalid="ignore", divide="ignore"):
        dot = np.einsum("...i,...i->...", x, y)
        return np.clip(dot / (norm(x) * norm(y)), -1, 1)


def reconstruct(pos, heading):
    fish = heading is not None
    parts = []
    for a, b in combinations(range(pos.shape[1]), 2):
        diff = pos[:, b] - pos[:, a]
        d = norm(diff)
        facing = np.zeros(len(d), dtype=bool)
        if fish:
            cutoff = np.cos(np.deg2rad(20))
            facing = (cosine(heading[:, a], diff) >= cutoff) | (
                cosine(heading[:, b], -diff) >= cutoff
            )
        for view, args in definitions(fish).items():
            rows = episodes(d, facing, *args)
            if rows:
                df = pd.DataFrame(
                    rows, columns=["start", "confirmed", "stop", "left", "right"]
                )
                assert (df.start <= df.confirmed).all() and (
                    df.confirmed < df.stop
                ).all()
                assert np.all(df.start.to_numpy()[1:] >= df.stop.to_numpy()[:-1])
                parts.append(df.assign(a=a, b=b, view=view))
    if not parts:
        return pd.DataFrame(
            columns=["start", "confirmed", "stop", "left", "right", "a", "b", "view"]
        )
    return pd.concat(parts, ignore_index=True)


def examples(pos, heading, events):
    """Forecast on a fixed grid using only information through t in the published data."""
    fish = heading is not None
    lag, step, lookback = (140, 1400, 8400) if fish else (2, 2, 6)
    t = np.arange(lookback, len(pos) - lag, step)
    rows = []
    for i in range(pos.shape[1]):
        loc = pos[t, i]
        prior = loc - pos[t - lag, i]
        older = pos[t - lag, i] - pos[t - 2 * lag, i]
        dist = np.sort(norm(pos[t] - loc[:, None, :]), axis=1)[:, 1:]
        previous = np.sort(norm(pos[t - lag] - pos[t - lag, i, None, :]), axis=1)[:, 1:]
        if fish:
            outcome = 1 - cosine(heading[t, i], heading[t + lag, i])
            turn = 1 - cosine(heading[t - lag, i], heading[t, i])
        else:
            following = pos[t + lag, i, 0] - loc[:, 0]
            outcome = (following * prior[:, 0] < 0).astype(float)
            outcome[(abs(prior[:, 0]) < 1.32) | ~np.isfinite(following)] = np.nan
            turn = (prior[:, 0] * older[:, 0] < 0).astype(float)
        frame = pd.DataFrame(
            {
                "t": t,
                "focal": i,
                "y": outcome,
                "time": t / len(pos),
                "x": loc[:, 0],
                "transverse": loc[:, 1],
                "x2": loc[:, 0] ** 2,
                "y2": loc[:, 1] ** 2,
                "dx": prior[:, 0],
                "speed": norm(prior),
                "prior_speed": norm(older),
                "turn": turn,
                "distance": dist[:, 0],
                "farthest": dist[:, -1],
                "lag_distance": previous[:, 0],
                "log_distance": np.log1p(dist[:, 0]),
            }
        )
        if fish:
            frame["depth"] = loc[:, 2]
            frame["depth2"] = loc[:, 2] ** 2
            frame["bearing"] = cosine(heading[t, i], pos[t, 1 - i] - loc)
        else:
            frame["well_offset"] = np.abs(loc[:, 0] - 75 * np.round(loc[:, 0] / 75))
        focal = events[((events.a == i) | (events.b == i)) & (events.left == False)]
        for name in definitions(fish):
            times = np.sort(
                focal.loc[focal.view == name, "confirmed"].to_numpy(dtype=int)
            )
            frame["count_" + name] = np.searchsorted(
                times, t, side="right"
            ) - np.searchsorted(times, t - lookback, side="right")
        rows.append(frame.dropna())
    return pd.concat(rows, ignore_index=True)
