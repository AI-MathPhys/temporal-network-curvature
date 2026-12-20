from itertools import product

from benchmarks.synthetic import slope_program
from capacity_optimization import allocate
from causal_certification import bounds
from common_rc import np, stream
from simulation.collective_cascades import spread, unpack


def test_allocation():
    M = np.array([[9, 4, 1], [8, 8, 6], [10, 1, 0]])
    for eta in [0.5, 0.8, 0.95, 1.0]:
        K, caps, y = allocate(M, eta)
        assert caps.sum() == min(
            sum(c)
            for c in product([1, 2, 3], repeat=3)
            if sum(sum(r[:k]) for r, k in zip(M, c)) >= eta * M.sum()
        )


def test_paths():
    for j in range(40):
        rng = stream("live", j)
        t = np.sort(rng.integers(4, size=7)).astype(float)
        u, v = np.stack([rng.choice(5, 2, False) for _ in t]).T.copy()
        lo, hi, _ = bounds(t, u, v, 5, 4.0, [0], 0.5)
        a = unpack(u, v, 5)
        seeds = np.array([0], dtype=np.int64)
        counts = []
        for bits in product([False, True], repeat=len(t)):
            live = np.array(bits)
            counts.append(spread(t, u, v, a, 5, seeds, live, 0, 1, 1.0, 4.0))
        assert lo - 1e-10 <= np.mean(counts) <= hi + 1e-10


def test_lp():
    assert np.isclose(slope_program([5, 1, 1, 1], [3, 3, 2]), 0.25)


def test_common_outcome_query():
    from benchmarks.extensions import witness

    Y = np.array([[1.0, 0.0], [0.0, 1.0]])
    assert abs(witness(Y, np.array([0.0, 1.0]), 0.17) - 0.34) < 1e-9
    assert abs(witness(Y, np.array([0.0, 0.0]), 0.0) - 1) < 1e-9


def test_heterogeneous_exactness():
    from temporal_curvature.twohop import exact_twohop_with_certified_ub

    t = np.array([0.0, 0.0, 1.0, 2.0])
    u = np.array([0, 1, 1, 0])
    v = np.array([1, 2, 2, 1])
    p = np.array([0.3, 0.7, 0.5, 0.4])
    lo, hi, dp = bounds(t, u, v, 3, 2.0, [0], p)
    assert hi >= lo and np.allclose([lo, dp], 1.0 + 0.3 + 0.7 * 0.4 + 0.3 * 0.5)
    # The inherited operator agrees with batch processing when all times differ.
    t = np.arange(4, dtype=float)
    lo, hi, dp = bounds(t, u, v, 3, 3.0, [0], 0.5)
    old = exact_twohop_with_certified_ub(
        t,
        np.arange(0, 9, 2, dtype=np.int64),
        np.column_stack((u, v)).astype(np.int64).ravel(),
        3,
        3.0,
        0,
        0.5,
    )
    assert np.isclose(lo, old[0])
