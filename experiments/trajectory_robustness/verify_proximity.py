"""Audit the optional PRC extension. Keep all individual records local."""

import argparse
import itertools
import json
from pathlib import Path

import numpy as np
import pandas as pd
from proximity import BASE, DAY, HERE, definitions, load_inputs, positions
from scipy.spatial.distance import pdist

PUBLIC = HERE / "proximity" / "results"


def check_tables(results, events=None):
    feat = pd.read_csv(results / "features.csv").set_index("view")
    s = pd.read_csv(results / "sensitivity.csv").set_index(["width", "view"])
    tails = pd.read_csv(results / "spectra.csv")
    views = set(definitions()) | {"both_ends"}
    assert feat.index.is_unique and set(feat.index) == views
    assert (
        set(s.index) == set(itertools.product([1800, 3600, 7200], views))
        and s.index.is_unique
    )
    assert set(zip(tails.width, tails.view)) == set(s.index)
    if events is not None:
        assert set(events.view) == set(definitions())
        assert (
            (events.a < events.b).all()
            and events.a.min() >= 0
            and events.b.max() < feat.nodes.min()
        )
        assert (events.start >= 0).all() and (events.stop <= DAY).all()
        assert (events.start <= events.confirmed).all() and (
            events.confirmed < events.stop
        ).all()
        np.testing.assert_array_equal(events.duration_s, events.stop - events.start)
        for name, group in events.groupby("view"):
            _, _, dwell, _, step, _, _ = definitions()[name]
            assert (group.start % step == 0).all()
            assert (
                (group.confirmed - group.start) == step * ((dwell + step - 1) // step)
            ).all()
            previous = group.groupby(["a", "b"]).stop.shift()
            assert (previous.isna() | (previous <= group.start)).all()
    for width in (1800, 3600, 7200):
        block = (
            tails[tails.width == width]
            .pivot(index="m", columns="view", values="tail")
            .fillna(0)
        )
        for view in views:
            row = s.loc[(width, view)]
            curve = block[view].to_numpy()
            assert row.events == feat.loc[view, "events"]
            assert np.all(np.diff(curve) <= 0) and curve[-1] == 0
            gap = curve - block.primary.to_numpy()
            np.testing.assert_allclose(
                [np.abs(gap).max(), -gap[int(row.capacity) - 1]],
                [row.distance, row.capacity_gap],
                atol=1e-12,
            )
            if events is None:
                continue
            part = events[events.view == ("primary" if view == "both_ends" else view)]
            active = part[~part.left]
            if view == "both_ends":
                active = active[~active.right]
            assert part.left.sum() == feat.loc[view, "left_excluded"]
            assert active.right.sum() == feat.loc[view, "right_censored"]
            assert (
                active.groupby(["a", "b"]).ngroups == feat.loc[view, "distinct_edges"]
            )
            counts = active.groupby(["a", "b", active.start // width]).size().to_numpy()
            assert counts.sum() == row.events and len(counts) == row.occupied
            expected = [
                np.maximum(counts - m, 0).sum() / counts.sum() for m in block.index
            ]
            np.testing.assert_allclose(expected, curve, atol=1e-12)
            total = (1 - 0.8**counts).sum()
            np.testing.assert_allclose(
                [total, total / counts.sum()], [row.single_hit_total, row.efficiency]
            )
    print(len(s), "pair-window comparisons verified")


def direct_primary(root, work, events):
    """Use all synchronous pairs and contiguous run boundaries, without the search tree or episode kernel."""
    d, audit = load_inputs(root)
    t, ids, xyz, h, fresh, labels = positions(d, audit)
    del d
    np.testing.assert_array_equal(
        labels, np.load(work / "flight_ids.npy", allow_pickle=False)
    )
    idx = np.flatnonzero(fresh[3] & (t % 10 == 0))
    edges = set()
    joint = 0
    bounds = np.r_[0, np.flatnonzero(np.diff(t[idx])) + 1, len(idx)]
    for lo, hi in itertools.pairwise(bounds):
        i = idx[lo:hi]
        joint += len(i) * (len(i) - 1) // 2
        near = (pdist(xyz[i]) <= 25000) & (pdist(h[i, None]) <= 2000)
        if near.any():
            a, b = np.triu_indices(len(i), 1)
            edges.update(zip(ids[i[a[near]]], ids[i[b[near]]]))
    check = (
        pd.read_csv(work / "results" / "features.csv").set_index("view").loc["primary"]
    )
    assert joint == check.joint_pair_ticks
    lookup = np.full((len(labels), DAY // BASE), -1, dtype=np.int32)
    good = fresh[3]
    lookup[ids[good], t[good] // BASE] = np.flatnonzero(good)
    expected = []
    for a, b in sorted(edges):
        ticks = np.flatnonzero((lookup[a] >= 0) & (lookup[b] >= 0))
        # Do not span any missing five-second tick even on the ten-second grid.
        for run in np.split(ticks, np.flatnonzero(np.diff(ticks) > 1) + 1):
            grid = run[run % 2 == 0]
            if len(grid) < 4:
                continue
            ia, ib = lookup[a, grid], lookup[b, grid]
            distance = np.linalg.norm(xyz[ia] - xyz[ib], axis=1)
            dz = abs(h[ia] - h[ib])
            near = (distance <= 25000) & (dz <= 2000)
            far = (distance > 30000) | (dz > 2400)
            begin = np.flatnonzero(near[:-3] & near[1:-2] & near[2:-1] & near[3:])
            exits = np.flatnonzero(far[1:] & far[:-1])
            resume = 0
            for pos in begin:
                if pos < resume:
                    continue
                after = exits[exits > pos + 3]
                if len(after):
                    stop = grid[after[0]] * BASE
                    resume = after[0] + 2
                else:
                    stop = (run[-1] + 1) * BASE
                    resume = len(grid)
                expected.append(
                    (
                        a,
                        b,
                        grid[pos] * BASE,
                        grid[pos + 3] * BASE,
                        stop,
                        pos == 0,
                        len(after) == 0,
                    )
                )
    columns = ["a", "b", "start", "confirmed", "stop", "left", "right"]
    actual = events.loc[events.view == "primary", columns]
    assert list(actual.itertuples(index=False, name=None)) == expected
    print(
        joint,
        "simultaneous pair observations,",
        len(expected),
        "confirmed primary bouts including left censoring",
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--inputs", type=Path)
    args = parser.parse_args()
    if args.inputs and not args.work:
        parser.error("--inputs requires --work")
    if args.work:
        work = args.work / "proximity"
        results = work / "results"
        events = pd.read_csv(work / "events.csv.gz")
        check_tables(results, events)
        for name in ("features.csv", "spectra.csv", "sensitivity.csv"):
            pd.testing.assert_frame_equal(
                pd.read_csv(results / name),
                pd.read_csv(PUBLIC / name),
                atol=1e-12,
                rtol=1e-10,
            )
        assert json.loads((results / "audit.json").read_text()) == json.loads(
            (PUBLIC / "audit.json").read_text()
        )
        if args.inputs:
            direct_primary(args.inputs, work, events)
    else:
        check_tables(PUBLIC)
