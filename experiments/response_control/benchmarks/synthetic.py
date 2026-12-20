"""Exhaustive integer allocation menus and independent shape-constrained LP."""

from itertools import combinations

from scipy.optimize import linprog

from common_rc import np, save
from rank_regret import capacities, kernel_yield, regret
from robust_mixture import solve


def partitions(total, cap=None):
    if total == 0:
        yield []
        return
    for i in range(1, min(total, cap or total) + 1):
        for rest in partitions(total - i, i):
            yield [i] + rest


def slope_program(a, b):
    # Independent LP in nonnegative nonincreasing increments, not threshold weights.
    n = max(a + b)
    d = np.arange(1, n + 1)
    f = lambda x: np.sum(np.array(x)[:, None] >= d, axis=0) / sum(x)
    fit = linprog(
        f(a) - f(b),
        A_ub=np.diff(np.eye(n), axis=0),
        b_ub=np.zeros(n - 1),
        bounds=[(1, 1)] + [(0, None)] * (n - 1),
    )
    assert fit.success
    return -fit.fun


def run():
    rows = []
    for n in range(2, 15):
        parts = list(partitions(n))
        knots, Y = capacities([np.bincount(x) for x in parts])
        assert np.allclose(Y, kernel_yield([np.array(x) for x in parts]))
        for k in range(1, n + 1):
            mask = [len(row) <= k for row in parts]
            q, r = divmod(n, k)
            balanced = [q + 1] * r + [q] * (k - r)
            expected = Y[parts.index(balanced)]
            assert np.allclose(Y[mask].max(0), expected)
        for i, j in combinations(range(len(parts)), 2):
            u = Y[[i, j]]
            r = regret(u).max(1)
            if n <= 8:
                assert abs(slope_program(parts[i], parts[j]) - r[0]) < 1e-9
                assert abs(slope_program(parts[j], parts[i]) - r[1]) < 1e-9
            mixed = np.prod(r) / r.sum() if min(r) > 0 else 0.0
            if min(r) > 0:
                assert abs(solve(u)[1] - mixed) < 1e-8
            rows.append(
                dict(
                    volume=n,
                    a="|".join(map(str, parts[i])),
                    b="|".join(map(str, parts[j])),
                    pure=min(r),
                    mixed=mixed,
                    advantage=min(r) - mixed,
                )
            )
    x = save(rows, "exact_oracles.parquet")
    print(
        "menus, ambiguous, maximum mixture advantage",
        len(x),
        (x.pure > 1e-12).sum(),
        x.advantage.max(),
    )


if __name__ == "__main__":
    run()
