"""Pareto and maximin gains in response units, including signed curvature."""

import numpy as np
from scipy.optimize import linprog


def frontier(x, y):
    return [not np.any((x >= u) & (y >= v) & ((x > u) | (y > v))) for u, v in zip(x, y)]


def selective(benefit, harm):
    margins = np.column_stack([benefit - benefit[0], harm[0] - harm])
    return margins.min(1), margins


def mix_margin(margins):
    n = len(margins)
    if np.any(margins.max(axis=0) <= 0):
        return np.eye(n)[0], 0.0
    q = linprog(
        np.r_[np.zeros(n), -1],
        A_ub=np.c_[-margins.T * 1000, np.ones(margins.shape[1])],
        b_ub=np.zeros(margins.shape[1]),
        A_eq=np.r_[np.ones(n), 0][None, :],
        b_eq=[1],
    )
    if not q.success:
        raise ArithmeticError(q.message)
    return q.x[:-1], -q.fun / 1000
