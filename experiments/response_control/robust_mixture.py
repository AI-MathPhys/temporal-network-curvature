import numpy as np
from scipy.optimize import linprog

from rank_regret import regret


def solve(Y):
    """Return optimal policy, game value and dual lower-bound certificate."""
    cost = regret(Y)
    m, n = cost.shape
    best = np.argmin(cost.max(1))
    val = cost[best].max()
    if val < 1e-13:
        return np.eye(m)[best], 0.0, 0.0
    # Remove equivalent rows and scenarios with zero regret for everyone.
    _, idx = np.unique(cost, axis=0, return_index=True)
    idx = np.sort(idx)
    mat = cost[idx][:, cost.max(0) > 1e-14] * 1000.0
    ans = linprog(
        np.r_[np.zeros(len(idx)), 1],
        A_ub=np.c_[mat.T, -np.ones(mat.shape[1])],
        b_ub=np.zeros(mat.shape[1]),
        A_eq=np.r_[np.ones(len(idx)), 0][None, :],
        b_eq=[1.0],
        method="highs",
    )
    if not ans.success:
        raise ArithmeticError(ans.message)
    w = np.zeros(m)
    w[idx] = np.maximum(0, ans.x[:-1])
    w /= w.sum()
    lo = np.min(mat @ (-ans.ineqlin.marginals)) / 1000
    v = float((w @ cost).max())
    assert v >= lo - 1e-8 and v - lo < 1e-8 and v <= val + 1e-8
    return w, v, float(lo)
