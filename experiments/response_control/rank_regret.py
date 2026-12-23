"""Exact finite response geometry. Rows are actions, columns scenarios."""

import numpy as np
from scipy.optimize import linprog
from temporal_curvature.multiplicity import rank_tail_spectrum


def capacities(histograms):
    # The difference of any two yields is affine between consecutive support knots.
    knots = np.unique(
        np.concatenate([np.nonzero(h)[0] for h in histograms] + [np.array([1])])
    )
    curves = []
    for hist in histograms:
        counts = np.nonzero(hist)[0]
        mult = hist[counts]
        mass = counts @ mult
        if mass <= 0:
            raise ValueError("Empty probes")
        cum = np.cumsum(counts * mult)
        above = np.cumsum(mult[::-1])[::-1]
        j = np.searchsorted(counts, knots, side="right")
        curves.append((np.r_[0, cum][j] + np.r_[above, 0][j] * knots) / mass)
    return knots, np.array(curves)


def regret(Y):
    return np.maximum(0, np.max(Y, axis=0) - Y)


def nondominated(Y, tol=1e-12):
    return np.array(
        [
            not np.any(np.all(Y >= y - tol, axis=1) & np.any(Y > y + tol, axis=1))
            for y in Y
        ]
    )


def kernel_yield(counts):
    n = max(max(row) for row in counts)
    return 1 - np.array([rank_tail_spectrum(c, n) for c in counts])


def restricted_regret(Y, A, b):
    values = []
    for y in Y:
        m = []
        for r in Y - y:
            fit = linprog(
                -r,
                A_ub=A,
                b_ub=b,
                A_eq=np.ones((1, len(r))),
                b_eq=[1.0],
                method="highs",
            )
            if not fit.success:
                raise ValueError("inconsistent response observations")
            m.append(-fit.fun)
        values.append(max(m))
    return np.array(values)


def robust_box(Y, eps):
    eps = np.broadcast_to(np.asarray(eps), Y.shape)
    return np.array(
        [
            max(
                [0.0]
                + [np.max(Y[j] - y + eps[j] + eps[i]) for j in range(len(Y)) if i != j]
            )
            for i, y in enumerate(Y)
        ]
    )
