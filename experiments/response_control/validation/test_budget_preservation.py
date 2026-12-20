from temporal_curvature.multiplicity import extract_source_dyad_counts

from candidate_interventions import Window, counts_by_probe, proposals
from common_rc import OUT, np, pd


def test_swaps():
    t = np.tile(np.arange(20), 6).astype(float)
    u = np.repeat(np.arange(6), 20)
    v = 6 + (np.arange(120) % 4)
    w = Window(t, u, v, np.arange(6), np.arange(10), 20, (0), (1, 2, 3))
    for name, h, a, b, n, k in proposals(w, 0.4):
        assert n <= int(0.4 * k)
        assert len(a) == len(u) and np.all(a != b)
        if name in ("strict", "bin8"):
            assert np.array_equal(np.sort(b), np.sort(v))
        if name in ("phase", "timing"):
            assert np.array_equal(v, b)
    for j, c in enumerate(counts_by_probe(u, v, w.probes)):
        old = extract_source_dyad_counts(
            t,
            np.arange(0, 2 * len(t) + 1, 2),
            np.column_stack([u, v]).ravel(),
            10,
            20.0,
            j,
        )
        assert np.array_equal(np.sort(old), np.sort(c))


def test_counts():
    df = pd.read_parquet(OUT / "candidate_spectra.parquet")
    assert (df.edits <= np.floor(df.editable * df.budget)).all()
    assert df.groupby(["id", "d", "window", "budget"]).volume.nunique().eq(1).all()
