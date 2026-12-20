from common_rc import np
from rank_regret import capacities, regret
from selective_control import mix_margin
from simulation.collective_cascades import spread, unpack


def reach(times, edges):
    u, v = np.array(edges, dtype=np.int64).T.copy()
    return spread(
        np.array(times, dtype=float),
        u,
        v,
        unpack(u, v, 6),
        6,
        np.array([0]),
        np.ones(len(u), bool),
        0,
        1,
        1.0,
        6.0,
    )


def test_equal_spectra():
    assert reach([0, 1], [(0, 1), (1, 2)]) == 3
    assert reach([0, 1], [(1, 2), (0, 1)]) == 2
    assert reach([0, 0], [(0, 1), (1, 2)]) == 2


def test_local_failure_and_additions():
    # Two source partners but missed downstream opportunities.
    a = reach([0, 1, 2, 3, 4], [(1, 3), (3, 4), (4, 5), (0, 1), (0, 2)])
    b = reach([0, 1, 2, 3, 4], [(0, 1), (1, 3), (3, 4), (4, 5), (0, 1)])
    assert (
        a == 3
        and b == 5
        and reach([0, 1, 2, 3, 4, 5], [(0, 1), (1, 3), (3, 4), (4, 5), (0, 1), (0, 2)])
        >= b
    )


def test_overlap():
    assert abs(mix_margin(np.array([[1, -1], [-1, 1], [0, 0]]))[1]) < 1e-10
    k, y = capacities([np.bincount(x) for x in [[1, 1, 1, 1], [3, 1], [4]]])
    assert np.all(y[:, -1] == 1.0) and regret(y)[0].max() == 0.0
