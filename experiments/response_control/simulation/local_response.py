import numpy as np
from numba import njit
from scipy.special import bdtrc

P = np.array([0.02, 0.05, 0.1, 0.2, 0.5, 0.7])


@njit(cache=True)
def distinct(c):
    # Cumulative probabilities of 2, 3 or 4 successful distinct partners.
    result = np.zeros((3, len(P)))
    for j, p in enumerate(P):
        f = np.zeros(4)
        f[0] = 1.0
        for k in c:
            x = (1 - p) ** k
            for a in range(3, 0, -1):
                f[a] = f[a] * x + f[a - 1] * (1 - x)
            f[0] *= x
            if f.sum() < 1e-16:
                break
        for a in range(3):
            result[a, j] = max(0.0, 1.0 - f[: 2 + a].sum())
    return result.ravel()


def features(t, u, v, s, counts):
    # Use full participation stream for time and load controls.
    ids = np.r_[u, v]
    times = np.tile(t, 2)
    order = np.lexsort((times, ids))
    gaps = np.diff(times[order])[np.diff(ids[order]) == 0]
    mean = gaps.mean() if len(gaps) else 0
    std = gaps.std() if len(gaps) else 0
    x = np.bincount(ids)
    q = x[x > 0] / x.sum()
    return np.array(
        [
            (std - mean) / max(1e-30, std + mean),
            -q @ np.log(q),
            np.var(x),
            np.mean([len(c) for c in counts]),
            np.mean([np.sum(c >= 2) for c in counts]),
        ]
    )


def kernels(c):
    B = np.array(
        [
            np.where(c[:, None] >= r, bdtrc(r - 1, c[:, None].astype("i"), P), 0.0)
            for r in range(1, 6)
        ]
    )
    smooth = np.stack(
        [1 - np.exp(-c * 0.25), 1 - np.exp(-c * 0.04), c / (c + 3), c / (c + 20), c]
    )
    return np.vstack([B.transpose(0, 2, 1).reshape(30, -1), smooth])


NAMES = [f"hit_{r}_{p:g}" for r in range(1, 6) for p in P] + [
    "exp025",
    "exp004",
    "rat3",
    "rat20",
    "linear",
]
DNAMES = [f"distinct_{r}_{p:g}" for r in range(2, 5) for p in P]
