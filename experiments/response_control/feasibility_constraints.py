"""Strict temporal and within-bin switches between two focal sources."""

from collections import Counter, defaultdict

import numpy as np


def switch(t, u, v, idx, limit, rng, span, strict):
    # Pair two oriented probe-alter events. Both new pairs must already exist.
    groups = defaultdict(list)
    seen = set(zip(u.tolist(), v.tolist()))
    keys = t if strict else np.floor(8 * t / max(span, 1e-15)).clip(0, 7)
    used = Counter(zip(t.tolist(), u.tolist(), v.tolist()))
    out = v.copy()
    c = 0
    for i in idx:
        groups[keys[i]].append(i)
    for bucket in groups.values():
        if c + 2 > limit:
            break
        for i, j in zip(bucket[::2], bucket[1::2]):
            if c + 2 > limit:
                break
            if u[i] == u[j] or v[i] == v[j]:
                continue
            if (u[i], v[j]) not in seen or (u[j], v[i]) not in seen:
                continue
            if used[t[i], u[i], v[j]] or used[t[j], u[j], v[i]]:
                continue
            out[i], out[j] = v[j], v[i]
            c += 2
            used[t[i], u[i], v[j]] += 1
            used[t[j], u[j], v[i]] += 1
    assert np.array_equal(np.sort(out), np.sort(v))
    if strict and c:
        assert Counter(zip(t, out)) == Counter(zip(t, v))
    return out


def phase(t, u, span, limit):
    out = t.copy()
    left = limit
    for k in np.unique(u):
        ids = np.where(u == k)[0]
        if not 3 <= len(ids) <= left:
            continue
        times = t[ids]
        gaps = np.diff(times)
        if gaps[0] <= 0 or not np.allclose(gaps, gaps[0], atol=1e-10, rtol=1e-9):
            continue
        shift = min(gaps[0] * 0.5, span - times[-1])
        if shift <= 1e-10:
            shift = -min(gaps[0] * 0.5, times[0])
        if abs(shift) > 1e-10:
            out[ids] += shift
            left -= len(ids)
    return out
