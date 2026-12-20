from common_rc import OUT, json, np, pd
from rank_regret import capacities, regret, restricted_regret, robust_box
from response_acquisition import ALL, OBS, WIDTH, Q, branches
from robust_mixture import solve
from simulation.local_response import distinct


def test_spectrum():
    h = [np.bincount(r) for r in [[4, 1, 1], [2, 2, 2]]]
    k, y = capacities(h)
    assert np.allclose(y[:, 0], 0.5)
    k, y = capacities([np.bincount(r) for r in [[5, 1, 1, 1], [3, 3, 2]]])
    R = regret(y).max(1)
    w, v, l = solve(y)
    assert np.allclose([v, l], np.prod(R) / R.sum())
    assert np.allclose(restricted_regret(y, np.eye(len(k)), np.ones(len(k))), R)
    assert np.all(robust_box(y, 0.03) <= R + 0.06000001)


def test_observation_partitions():
    for q in range(len(Q)):
        for c, p in branches(ALL, q):
            assert p >= 0
            assert np.ptp(OBS[list(c), q]) <= 2 * WIDTH + 1e-10


def test_distinct():
    assert np.isclose(distinct(np.array([2, 2]))[4], 0.75**2)


def test_published():
    r = json.loads((OUT / "summary.json").read_text())
    assert r["atlas"]["max_dual_gap"] < 1e-8 and r["atlas"]["max_linear_error"] == 0
    assert len(pd.read_csv(OUT / "sources.csv").query('role=="primary"')) == 354
