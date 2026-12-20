"""Exact receiver allocation at a unit price per provisioned slot."""

import numpy as np


def allocate(matrix, eta):
    R = np.asarray(matrix)
    assert np.all(np.diff(R, axis=1) <= 0)
    needed = int(np.ceil(eta * R.sum() - 1e-8))
    k = int(np.searchsorted(R.sum(0).cumsum(), needed)) + 1
    caps = np.ones(len(R), int)
    total = R[:, 0].sum()
    for neg, j, i in sorted(
        (-int(R[i, j]), j, i) for j in range(1, R.shape[1]) for i in range(len(R))
    ):
        if total >= needed:
            break
        assert caps[i] == j
        caps[i] += 1
        total -= neg
    assert needed <= total and caps.sum() <= k * len(R)
    return k, caps, total / R.sum()


def pooled(frame):
    n = max(map(len, frame.marginal))
    groups = sorted(frame.receiver.unique())
    idx = {k: j for j, k in enumerate(groups)}
    M = np.zeros((len(groups), n), np.int64)
    for row in frame.itertuples():
        M[idx[row.receiver], : len(row.marginal)] += row.marginal
    return M, groups
