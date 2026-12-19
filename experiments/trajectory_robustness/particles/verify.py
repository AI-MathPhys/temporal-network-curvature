"""Independent checks of the G5 summary tables, candidate search and bout logic."""

import argparse
import itertools
from pathlib import Path

import numpy as np
import pandas as pd
from pandas.testing import assert_frame_equal

HERE = Path(__file__).resolve().parent


def tables(directory):
    def read(name):
        return pd.read_csv(directory / f"{name}.csv")

    recordings = read("recordings")
    assert recordings.unit.is_unique and len(recordings) == 28
    assert recordings.rows.sum() == 8929601 and recordings.tracks.sum() == 613228
    structure = read("structure")
    real = structure[~structure.mirror]
    primary = real[real.view == "primary"]
    assert (primary.events - primary.right).sum() == real.loc[
        real.view == "complete", "events"
    ].sum()
    assert primary.events.sum() == 900732 and primary.left.sum() == 1046223
    tails = read("spectra")
    for row in read("sensitivity").itertuples():
        window = tails[tails.width == row.width]
        pair = (
            window[window.view.isin(["primary", row.view])]
            .pivot(index="m", columns="view", values="tail")
            .fillna(0)
        )
        h = pair[row.view].to_numpy()
        assert np.all(np.diff(h) <= 1e-12) and h[-1] == 0
        np.testing.assert_allclose(h[0], 1 - row.occupied / row.events)
        np.testing.assert_allclose(np.max(abs(h - pair.primary)), row.distance)
        # Reconstruct multiplicity counts by finite differences of the tails.
        counts = np.rint(np.diff(np.r_[1, h, 0], n=2) * row.events).astype(int)
        ranks = np.arange(1, len(counts) + 1)
        assert (
            counts.min() >= 0
            and counts.sum() == row.occupied
            and ranks @ counts == row.events
        )
        np.testing.assert_allclose((1 - 0.8**ranks) @ counts, row.single_hit_total)
        np.testing.assert_allclose(row.single_hit_total / row.events, row.efficiency)

    align = read("alignment")
    for r in read("contrast").itertuples():
        z = align[
            (align.delay == r.delay)
            & (align.floor == r.floor)
            & (align.margin == r.margin)
            & (align.subset == r.subset)
        ]
        changes = (
            z.assign(d=z.after - z.before)
            .pivot(index="unit", columns="mirror", values="d")
            .dropna()
        )
        assert len(changes) == r.files
        np.testing.assert_allclose((changes[False] - changes[True]).mean(), r.contrast)

    losses = read("losses")
    assert (
        losses.groupby("unit").fold.nunique().max() == 1 and losses.fold.nunique() == 5
    )
    assert losses.groupby("unit").n.nunique().max() == 1
    assert (
        losses[losses.model == "primary"].n.sum()
        == recordings.forecasts.sum()
        == 557998
    )
    mse = losses.pivot(index="unit", columns="model", values="mse")
    assert mse.notna().all().all()
    for r in read("forecast").itertuples():
        np.testing.assert_allclose(
            1 - mse[r.model].mean() / mse[r.baseline].mean(), r.contrast
        )
    print(
        "Verified 28 recordings, local responses, paired controls and file-held-out losses"
    )


def independent():
    from analyse import RULES, candidates, scan

    rng = np.random.default_rng(807)
    # Test staggered observation spans, exact boundaries, censored bouts and jumps.
    for _ in range(35):
        xy = rng.integers(0, 90, size=(80, 2)).astype(float)
        xy[:4] = [[0, 0], [0, 0], [0, 0], [0, 0]]
        xy[20:24] = [[40, 0], [40, 0], [48, 0], [49, 0]]
        ptr = np.arange(5) * 20
        t = np.concatenate([np.arange(20) + k for k in [0, 0, 3, 7]])
        parent = np.repeat(np.arange(4), 20)
        for mirror in (False, True):
            keys, _, _ = candidates(xy, t, parent, 90.0, mirror)
            actual = scan(
                keys, ptr, t, xy, 90.0, mirror, np.array(list(RULES.values()), float)
            )
            expected = []
            for i in range(4):
                for j in range(i + 1, 4):
                    common, u, v = np.intersect1d(
                        t[parent == i], t[parent == j], return_indices=True
                    )
                    a, b = xy[parent == i][u], xy[parent == j][v]
                    if mirror:
                        b[:, 1] = 90 - b[:, 1]
                    d = np.linalg.norm(a - b, axis=1)
                    jump = (np.linalg.norm(np.diff(a, axis=0), axis=1) > 40) | (
                        np.linalg.norm(np.diff(b, axis=0), axis=1) > 40
                    )
                    for view, (r, n, m, ratio, step, split) in enumerate(
                        RULES.values()
                    ):
                        bounds = np.r_[0, np.nonzero(jump & split)[0] + 1, len(d)]
                        for low, high in itertools.pairwise(bounds):
                            ts = [k for k in range(low, high) if common[k] % step == 0]
                            pos = 0
                            while pos + n <= len(ts):
                                if max(d[ts[pos : pos + n]]) > r:
                                    pos += 1
                                    continue
                                end = pos + n
                                while (
                                    end + m <= len(ts)
                                    and min(d[ts[end : end + m]]) <= ratio * r
                                ):
                                    end += 1
                                right = end + m > len(ts)
                                stop = (
                                    common[high - 1] + 1 if right else common[ts[end]]
                                )
                                expected.append(
                                    (
                                        view,
                                        i,
                                        j,
                                        common[ts[pos]],
                                        common[ts[pos + n - 1]],
                                        stop,
                                        int(pos == 0),
                                        int(right),
                                    )
                                )
                                pos = end + m
            assert sorted(actual) == sorted(expected)
    print("Independent all-pairs reference passed all 10 rules in both geometries")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    independent()
    tables(HERE / "results")
    if args.work:
        for name in (HERE / "results").glob("*.csv"):
            assert_frame_equal(
                pd.read_csv(name),
                pd.read_csv(args.work / "results" / name.name),
                rtol=1e-8,
                atol=1e-10,
            )
        print("All eight regenerated tables agree")
