"""Strict batches. Source infections precede t=0. No same-time descendants."""

import numpy as np
from numba import njit


@njit(cache=True)
def spread(t, u, v, edge, n, seeds, live, mode, r, memory, D):
    # mode 0 SI, 1 same-dyad threshold, 2 distinct, 3 SIR, 4 same with memory r=2
    start = np.full(n, np.inf)
    start[seeds] = -1.0e-12
    act = len(seeds)
    counters = np.zeros(edge.max() + 1 if mode != 0 and mode != 3 else 0, np.int32)
    last = np.full(len(counters) if mode == 4 else 0, -np.inf)
    distinct = np.zeros(n if mode == 2 else 0, np.int32)
    for j in range(len(t)):
        if not live[j]:
            continue
        a, b = u[j], v[j]
        time = t[j]
        if start[a] > start[b]:
            a, b = b, a
        if start[a] >= time or start[b] < np.inf:
            continue
        if mode == 3 and time - max(start[a], 0.0) > D * memory:
            continue
        e = edge[j]
        if mode == 1:
            counters[e] += 1
            if counters[e] < r:
                continue
        elif mode == 2:
            if counters[e]:
                continue
            counters[e] = 1
            distinct[b] += 1
            if distinct[b] < r:
                continue
        elif mode == 4:
            prev = last[e]
            last[e] = time
            if time - prev > D * memory:
                continue
        start[b] = time
        act += 1
    return act


@njit(cache=True)
def mc(t, u, v, edge, n, seeds, draws, order, P, D, extended):
    out = np.zeros((len(seeds), 12))
    for j in range(len(seeds)):
        live = draws[j, order] < P
        for k in range(12):
            if not extended and k in (3, 4, 6, 7, 9):
                continue
            mode = (0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 0)[k]
            r = (1, 2, 3, 4, 5, 2, 3, 4, 1, 1, 2, 1)[k]
            length = (1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.25, 0.5, 0.25, 1.0)[k]
            m = seeds.shape[1] if mode == 2 or k == 11 else 1
            out[j, k] = spread(t, u, v, edge, n, seeds[j, :m], live, mode, r, length, D)
    return out


def unpack(u, v, n):
    return np.unique(np.minimum(u, v) * n + np.maximum(u, v), return_inverse=True)[
        1
    ].ravel()


MODELS = [
    "si",
    "same2",
    "same3",
    "same4",
    "same5",
    "distinct2",
    "distinct3",
    "distinct4",
    "sir25",
    "sir50",
    "memory2",
    "si_multi",
]
