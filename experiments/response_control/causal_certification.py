"""Strict-time pair adaptation of the Atlas two-hop and temporal cavity recurrences."""

import numpy as np
from numba import njit


@njit(cache=True)
def batch(t, u, v, n, s, p, edge, origin, target):
    m = len(origin)
    one = np.zeros(n)
    upper = np.zeros(n)
    upper[s] = 1.0
    path = np.zeros(m)
    msg = np.zeros(m)
    surv = np.ones(n)
    surv[s] = 0.0
    # Inbound survival products are recomputed for modified vertices after each batch.
    adj = np.argsort(target)
    offsets = np.zeros(n + 1, np.int64)
    for l in target:
        offsets[l + 1] += 1
    offsets = np.cumsum(offsets)
    lo = 0
    while lo < len(t):
        hi = lo + 1
        while hi < len(t) and t[hi] == t[lo]:
            hi += 1
        # Focal infections at this time become available only to later batches.
        saved = upper.copy()
        old = msg.copy()
        for j in range(lo, hi):
            for k in (2 * edge[j], 2 * edge[j] + 1):
                a, b = origin[k], target[k]
                if b == s:
                    continue
                upper[b] += p[j] * min(saved[a], 1.0 - upper[b])
                if a != s:
                    path[k] += p[j] * (one[a] - path[k])
                denom = 1.0 - old[k ^ 1]
                if denom > 1e-9:
                    q = surv[a] / denom
                else:
                    q = 0.0 if a == s else 1.0
                    for l in range(offsets[a], offsets[a + 1]):
                        if adj[l] != (k ^ 1):
                            q *= 1.0 - old[adj[l]]
                msg[k] += p[j] * (1.0 - min(1.0, q) - msg[k])
        for j in range(lo, hi):
            if u[j] == s:
                one[v[j]] += p[j] * (1 - one[v[j]])
            if v[j] == s:
                one[u[j]] += p[j] * (1 - one[u[j]])
            for a in (u[j], v[j]):
                if a == s:
                    continue
                q = 1.0
                for l in range(offsets[a], offsets[a + 1]):
                    q *= 1.0 - msg[adj[l]]
                surv[a] = q
        lo = hi
    miss = 1.0 - one
    miss[s] = 0.0
    for k in range(m):
        miss[target[k]] *= 1.0 - path[k]
    return n - miss.sum(), upper.sum(), n - surv.sum()


def bounds(t, u, v, n, D, sources, p):
    assert np.all(np.diff(t) >= 0) and t[-1] <= D + 1e-5 * max(1, D)
    code, edge = np.unique(np.minimum(u, v) * n + np.maximum(u, v), return_inverse=True)
    origin = np.column_stack((code // n, code % n)).ravel()
    dest = np.column_stack((code % n, code // n)).ravel()
    prob = np.broadcast_to(p, len(t)).copy()
    result = np.array(
        [batch(t, u, v, n, int(s), prob, edge, origin, dest) for s in sources]
    )
    assert np.all(result[:, 0] <= result[:, 1] + 1e-8)
    return result.mean(0)


def bracket(lo, hi):
    if len(lo) == 1:
        return np.zeros((2, 1))
    return np.maximum(
        0.0,
        np.array(
            [max(lo) - hi, [np.delete(hi, i).max() - x for i, x in enumerate(lo)]]
        ),
    )


def uncertain(lo, hi):
    # Columns index matched environments, not independent per-action uncertainties.
    return np.max([bracket(a, b) for a, b in zip(lo.T, hi.T)], axis=0)
