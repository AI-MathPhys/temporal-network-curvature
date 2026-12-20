"""Independent oracle checks for the new extension."""

import numpy as np
import pandas as pd
from itertools import product
from settings import DATA, stream
from service import spectrum, complete, slow, required
from certificates import pairwise, certificates
from live import source_hash
import json


def test_slope_hull_matches_all_suffixes():
    rng = stream("test")
    for j in range(180):
        n = rng.integers(1, 90)
        t = np.sort(rng.integers(0, 80, n) * 0.025)
        d = t + rng.integers(-2, 35, n) * 0.017
        w = rng.lognormal(0, 0.75, n)
        exact = spectrum(t, w, d)
        assert np.allclose(exact, slow(t, w, d), rtol=1e-9, atol=1e-9)
        for v in [0.55, 10.03, 45.07, 201.0]:
            assert np.array_equal(complete(t, w, v) <= d, exact <= v)


def test_critical_equality_and_late_work():
    t = np.array([0.0, 0.0, 0.25])
    w = np.array([1.0, 1.0, 1.0])
    d = np.array([0.0, 1.0, 1.0])
    y = spectrum(t, w, d)
    assert np.isinf(y[0]) and y[1] == 2 and y[2] == 3
    assert complete(t, w, 3.0)[-1] == d[-1]
    assert required(y, [2 / 3])[0] == 3.0


def test_same_window_ranks_different_requirement():
    # Per-window occupancies are [1,1]. Deadlines follow each arrival by one second.
    def need(t):
        return spectrum(t, np.ones(2), t + 1).max()

    assert need(np.array([0.0, 1.0])) == 1.0
    assert need(np.array([0.99, 1.0])) > 1.9


def test_heterogeneous_adversary():
    A = np.array(
        [[[0.1, 0.2, 1.0], [0.2, 0.3, 1.0]], [[0.35, 0.6, 1.0], [0.25, 0.4, 1.0]]]
    )
    D = sum(pairwise(a) for a in A) / 2
    explicit = np.stack(
        [(A[0, :, i] + A[1, :, j]) / 2 for i, j in product(range(3), repeat=2)], axis=1
    )
    assert np.allclose(D, pairwise(explicit))
    assert np.all(D >= pairwise(A.mean(0)) - 1e-12)
    assert np.max(D) > np.max(pairwise(A.mean(0))) + 0.01


def test_switching_costs():
    Y = np.array([[0.3, 0.7, 1], [0.4, 0.8, 1.0]])
    flags = list(certificates(pairwise(Y), np.array([False, True]), 1))
    assert flags[0]["stage"] == "sufficient" and flags[-1]["stage"] == "identify"
    assert np.isclose(flags[-1]["pure"], 0.02)


def test_controller_lock():
    assert json.loads((DATA / "live_lock.json").read_text())["hash"] == source_hash()
    df = pd.read_csv(DATA / "live_holdout.csv")
    assert (
        len(df) == 480 and df.groupby(["block", "policy", "speed"]).size().eq(1).all()
    )
    assert df.offered.eq(144).all() and df.units.eq(144).all()


def test_archive_counts_and_quantiles():
    d = pd.read_csv(DATA / "trace_audit.csv")
    assert d.offers.sum() == 73688289 and d.runs.sum() == 1365
    x = pd.read_parquet(DATA / "service_curves.parquet")
    assert all(np.all(np.diff(a) >= 0) for a in x.delivered)
    for a, b in [
        ("s80", "s90"),
        ("s90", "s95"),
        ("s95", "s99"),
        ("s90_loose", "s90"),
        ("s90", "s90_tight"),
    ]:
        assert (x[a] <= x[b]).all()
    selected = pd.read_parquet(DATA / "matched_exact.parquet")
    assert len(selected) == 70
    for r in selected.itertuples():
        assert np.isclose(
            required(r.critical_jobs_per_second, [0.9])[0],
            x[x.run == r.run].s90.iloc[0],
        )


def test_prior_results_recovered():
    old = pd.read_csv(DATA / "phase_summary.csv")
    test = old.query("d==10 and cost==0 and budget==.2 and ceiling==0").set_index(
        "menu"
    )
    assert test.loc[["open", "strict", "binned"], "identify"].tolist() == [10, 1, 40]
    assert (old.sufficient + old.change + old.identify == old.n).all()


def test_allocation():
    x = pd.read_csv(DATA / "robot_allocations.csv")
    assert len(x) == 784 and x["shape"].nunique() == 28
    y = pd.read_csv(DATA / "robot_games.csv").iloc[1]
    assert (
        y.chosen == "330-321"
        and abs(y.pure - 0.170666666667) < 1e-8
        and abs(y.mixed - 0.168929) < 1e-6
    )


def test_simulator_if_collected():
    if (DATA / "navigation.csv").exists():
        x = pd.read_csv(DATA / "navigation.csv")
        assert (
            len(x) == 280
            and x.groupby(["split", "seed", "arm", "regime"]).size().eq(1).all()
        )
        assert x[x.split == "holdout"].seed.nunique() == 10
        assert x.groupby("seed").tour_s.nunique().max() == 1
        assert x[x.qc].cues.eq(12).all()
