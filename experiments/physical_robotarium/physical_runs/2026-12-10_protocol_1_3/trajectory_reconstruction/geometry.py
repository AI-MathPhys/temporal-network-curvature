"""Camera model and time registration. Fit positions using other runs' prescribed stations."""

import json
from pathlib import Path

import numpy as np
from scipy.ndimage import gaussian_filter1d
from scipy.optimize import least_squares

from detect import sha
from track import layout, smooth, track


def angles(obs):
    # Cartesian y-up. LEDs choose the quadrant of the nearly square chassis.
    gx, gy, gm, bx, by, bm, rect, fill = np.nan_to_num(obs).transpose(2, 0, 1)
    g = -(gx + 1j * gy)
    b = (bx + 1j * by) * np.exp(-0.76j)

    def unit(z):
        return z / np.maximum(np.abs(z), 1e-8)

    def filt(z, s):
        return gaussian_filter1d(z, s, axis=0, mode="nearest")

    gw = np.clip(gm / 120, 0, 1) * np.clip((abs(g) - 10) / 14, 0, 1)
    bw = np.clip(bm / 70, 0, 1) * np.clip((abs(b) - 5) / 12, 0, 1)
    led = filt(gw * unit(g) + 0.65 * bw * unit(b), 2)
    body = filt(np.exp(4j * rect) * np.clip((fill - 0.52) / 0.2, 0, 1), 1.25)
    # Unwrap the chassis angle over short intervals to borrow LED evidence.
    phase = np.unwrap(np.angle(body), axis=0) / 4
    base = np.exp(1j * phase)
    ref = filt(led / base, 6) * base
    # Resolve quadrant over the entire track. Glare and oblique LEDs can
    # contradict the body for many frames. Bound their influence.
    q = np.exp(0.5j * np.pi * np.arange(4))
    cand = base[:, :, None] * q
    strength = np.clip((abs(ref) - 0.15) / 0.45, 0, 1)
    evidence = (np.conj(cand) * unit(ref)[:, :, None]).real * strength[:, :, None]
    cost = 12 * (1 - cand[0].imag)
    parent = np.empty(cand.shape, dtype=np.int8)
    for k in range(1, len(cand)):
        change = 1 - (cand[k - 1, :, :, None].conj() * cand[k, :, None, :]).real
        mat = cost[:, :, None] + 80 * change
        parent[k] = mat.argmin(axis=1)
        cost = mat.min(axis=1) - evidence[k]
    u = base.copy()
    state = cost.argmin(axis=1)
    for k in range(len(cand) - 1, -1, -1):
        u[k] = cand[k, np.arange(8), state]
        if k:
            state = parent[k, np.arange(8), state]
    return np.angle(filt(u, 1.25)), np.minimum(abs(ref), abs(body))


def registration(t, a, anchor_s=0.0):
    # Detect departure from the long pre-navigation stationary period.
    # For extended startup, shift the search with the layout, never log times.
    shift = max(0.0, anchor_s - 40.0)
    relative = t - shift
    base = np.median(a[(relative > 250) & (relative < 290)], axis=0)
    displacement = np.linalg.norm(a - base, axis=2)
    ii = np.flatnonzero((relative > 300) & (displacement.max(axis=1) > 12))
    if not len(ii):
        raise ValueError("Navigation onset not found")
    nav = t[ii[0]] - 0.22
    rate = 0.033 * 30
    start = nav - 300.003 / rate
    if not 8 < start - shift < 80 or not 0 < t[-1] - nav - 59.994 / rate < 10:
        raise ValueError("Check timing")
    return start, rate


def dataset(p, cache=Path("cache"), *, partial_lag=None):
    log = json.loads((p / "log.txt").read_text().strip().splitlines()[-1])
    name = (
        "tnc_v13_"
        + log["organization"][0]
        + log["mechanism"][0]
        + "_"
        + str(log["seed"])
    )
    if p.name != name or log["protocol_version"] != "1.3-pilot":
        raise ValueError("Protocol mismatch")
    h = sha(p / "robotarium_video.mp4")
    raw = cache / (p.name + ".npz")
    markers = np.load(cache / (p.name + "_markers.npz"))
    if (
        h != str(np.load(raw)["video_hash"])
        or h != str(markers["video_hash"])
        or sha(raw) != str(markers["center_hash"])
    ):
        raise ValueError("Cache mismatch")
    t, a, gap, k, recovered = track(p, cache)
    if not np.isfinite(a[k:]).all():
        raise ValueError("Missing track, review before inference")
    px = smooth(a)
    if partial_lag is not None:
        if p.name != "tnc_v13_ps_910010" or not np.isclose(t[-1], 217.28):
            raise ValueError("Partial timing is reserved for the verified short recording")
        start, rate = t[k] + partial_lag, 0.033 * 30
    else:
        start, rate = registration(t, px, t[k])
    tc = (t - start) * rate
    valid = (tc >= 0) & (
        tc < log["information_duration_s"] + log["navigation_duration_s"]
    )
    if np.where(valid)[0][0] <= k:
        raise ValueError("Late initialization")
    ang, quality = angles(markers["markers"][k:])
    sl = valid[k:]
    return {
        "run": p.name,
        "layout_s": t[k],
        "recording_s": t[-1] + 0.04,
        "partial": partial_lag is not None,
        "log": log,
        "t": tc[valid],
        "video": t[valid],
        "index": np.where(valid)[0],
        "p": px[valid],
        "raw": a[valid],
        "angle": ang[sl],
        "quality": quality[sl],
        "gap": gap[valid],
        "recovered": recovered[valid],
        "start": start,
        "rate": rate,
        "video_sha256": h,
        "log_sha256": sha(p / "log.txt"),
    }


def basis(p):
    x, y = np.moveaxis((p - [905.0, 535.0]) / [550.0, -550.0], -1, 0)
    r2 = x * x + y * y
    return np.stack(
        [np.ones_like(x), x, y, x * x, x * y, y * y, x * r2, y * r2], axis=-1
    )


def samples(d):
    home = layout(d["log"]["seed"])
    # Sparse anchors to avoid overweighting long pauses.
    records = []
    for i in range(8):
        slots = (
            [(0.7, -0.6), (0.7, 0.0), (0.7, 0.6), (0.4, 0.6), (0.4, -0.6)]
            if i < 2
            else []
        )
        for j, (x, y) in enumerate(slots):
            times = [
                e["time_s"]
                for e in d["log"]["tour_waypoint_completions"]
                if e["stage"] % 6 == j and e["stage"] > 0
            ]
            for ti in times:
                k = np.argmin(abs(d["t"] - ti))
                records.append(
                    (
                        d["p"][k, i],
                        d["angle"][k, i],
                        np.array([x * (-1 if i == 0 else 1), y]),
                    )
                )
        for ti in np.linspace(165, 275, 6):
            k = np.argmin(abs(d["t"] - ti))
            records.append(
                (
                    d["p"][k, i],
                    d["angle"][k, i],
                    home[i] if i >= 2 else np.array([-0.4 if i == 0 else 0.4, -0.6]),
                )
            )
    return [np.stack(v) for v in zip(*records)]


def fit(data, correct=True):
    p, angle, target = [np.concatenate(v) for v in zip(*(samples(d) for d in data))]
    X = basis(p)
    # Complex multiplication constrains marker offset to rotate with heading.
    z = np.exp(1j * angle) if correct else np.zeros_like(angle)
    B = np.block(
        [
            [X, np.zeros_like(X), z.real[:, None], -z.imag[:, None]],
            [np.zeros_like(X), X, z.imag[:, None], z.real[:, None]],
        ]
    )
    y = target.T.ravel()
    w = np.linalg.lstsq(B, y, rcond=None)[0]
    w = least_squares(
        lambda v: B @ v - y, w, jac=lambda v: B.copy(), loss="soft_l1", f_scale=0.01
    ).x
    return w


def map_xy(d, w):
    z = np.exp(1j * d["angle"]) * (w[-2] + 1j * w[-1])
    return basis(d["p"]) @ w[:16].reshape(2, -1).T + np.stack([z.real, z.imag], axis=-1)
