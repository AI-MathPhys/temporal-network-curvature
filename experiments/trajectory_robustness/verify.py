"""Validate tables, and optionally regenerate pair-window counts from private intermediates."""

import argparse
import json
from pathlib import Path

import numpy as np
import pandas as pd


def flight_counts(legs, audit):
    """Independently reconstruct directed, midnight-aligned pair counts."""
    first, last, a, b = (legs[key] for key in ("first", "last", "a", "b"))
    airports = legs["airports"]
    assert legs["utc_day"].item() == "2022-06-27"
    assert first.shape == last.shape == a.shape == b.shape == (audit["unique_legs"],)
    assert all(np.issubdtype(x.dtype, np.integer) for x in (first, last, a, b))
    assert np.all((0 <= first) & (first < last) & (last < 86400))
    n = audit["airports"]
    assert len(airports) == len(np.unique(airports)) == n
    assert np.array_equal(np.unique(np.r_[a, b]), np.arange(n))
    assert np.all(a != b)
    results = {}
    for width in (1800, 3600, 7200):
        clocks = {"primary": first, "last": last, "floor300": first // 300 * 300}
        for view, t in clocks.items():
            # Within each bin, A to B and B to A are distinct routes.
            key = (t.astype(np.int64) // width * n + a) * n + b
            if view == "primary":
                original = key
            if view == "floor300":
                np.testing.assert_array_equal(key, original)
            results[width, view] = np.unique(key, return_counts=True)[1]
    return results


def check_flight_curves(out, spread):
    """Recompute the two flight contrasts in the manuscript from public outputs."""
    tails = pd.read_csv(out / "spreading_tails.csv")
    matched = pd.read_csv(out / "matched.csv")
    tasks = {
        (v, r) for v in ("primary", "floor300", "last") for r in (1, 2, 5, 10, 20, 50)
    }
    for table in (spread, matched):
        assert len(table) == len(tasks) and set(zip(table.view, table.rung)) == tasks
    curves = {}
    for (view, rung, stream), group in tails.groupby(["view", "rung", "stream"]):
        assert (view, rung) in tasks and stream in ("native", "reference")
        assert np.array_equal(group["rank"], np.arange(1, 1 + len(group)))
        curve = group["tail"].to_numpy()
        assert curve[-1] == 0 and curve[0] <= 1 and np.all(np.diff(curve) <= 0)
        curves[view, rung, stream] = curve
    baseline = spread[spread.view == "primary"].set_index("rung")
    native = spread.set_index(["view", "rung"]).native
    for table in (spread, matched):
        for row in table.itertuples():
            x = curves[row.view, row.rung, "native"]
            if table is matched:
                y = curves["primary", row.rung, "native"]
                diff = native[row.view, row.rung] - baseline.loc[row.rung, "native"]
                np.testing.assert_allclose(row.reach_difference, diff, atol=1e-10)
            else:
                y = curves[row.view, row.rung, "reference"]
            m = max(len(x), len(y))
            gap = np.pad(x, (0, m - len(x))) - np.pad(y, (0, m - len(y)))
            np.testing.assert_allclose(np.abs(gap).max(), row.distance, atol=1e-12)
            assert 1 <= row.capacity <= m
            np.testing.assert_allclose(
                -gap[row.capacity - 1], row.capacity_gap, atol=1e-12
            )


def check_reproduction(work, published):
    """Require the full public table set, including censoring and coordination."""
    generated = work / "results"

    def files(base):
        return {
            p.relative_to(base)
            for p in base.glob("*/*")
            if p.suffix in (".csv", ".json")
        }

    paths = files(published)
    assert paths and paths == files(generated), paths ^ files(generated)
    for rel in sorted(paths):
        left, right = published / rel, generated / rel
        if rel.suffix == ".json":
            assert json.loads(left.read_text()) == json.loads(right.read_text()), rel
        else:
            pd.testing.assert_frame_equal(
                pd.read_csv(left),
                pd.read_csv(right),
                rtol=1e-10,
                atol=1e-12,
                obj=str(rel),
            )
    print(len(paths), "published outputs reproduced")


def check_chemistry(path):
    """Validate the catalogue resource without interpreting sequence indices as time."""
    import h5py

    def inspect(split):
        counts = {}
        for formula, group in split.items():
            for reaction, data in group.items():
                n, atoms, axes = data["positions"].shape
                assert n > 0 and atoms > 0 and axes == 3
                assert data["atomic_numbers"].shape == (atoms,)
                assert data["wB97x_6-31G(d).energy"].shape == (n,)
                assert data["wB97x_6-31G(d).forces"].shape == (n, atoms, 3)
                counts[formula, reaction] = n
        return counts

    with h5py.File(path, "r") as archive:
        full = inspect(archive["data"])
        assert len(full) == 10073 and sum(full.values()) == 9624594
        combined = {}
        for key in ("train", "val", "test"):
            split = inspect(archive[key])
            assert split and combined.keys().isdisjoint(split)
            combined.update(split)
        assert full == combined
    print(
        "Transition1x",
        len(full),
        "reaction paths,",
        sum(full.values()),
        "configurations",
    )


def check_summary(out, work):
    summary = pd.read_csv(out / "sensitivity.csv")
    tails = pd.read_csv(out / "spectra.csv")
    for width, group in summary.groupby("width"):
        block = (
            tails[tails.width == width]
            .pivot(index="m", columns="view", values="tail")
            .fillna(0.0)
        )
        assert set(group.view) == set(block)
        assert np.all(np.diff(block.index) == 1) and block.index[0] == 1
        for r in group.itertuples():
            s = block[r.view].to_numpy()
            assert s[-1] == 0 and np.all(np.diff(s) <= 0)
            # Invert the complete rank tail, check integrality and recover yields.
            survival = -np.diff(np.r_[1.0, s]) * r.events
            hist = -np.diff(np.r_[survival, 0.0])
            np.testing.assert_allclose(hist, hist.round(), atol=1e-7)
            assert hist.min() > -1e-7
            counts = np.repeat(block.index.to_numpy(), hist.round().astype(int))
            assert counts.sum() == r.events and len(counts) == r.occupied
            np.testing.assert_allclose((1 - 0.8**counts).sum(), r.single_hit_total)
            np.testing.assert_allclose(r.efficiency, r.single_hit_total / r.events)
            d = s - block.primary.to_numpy()
            np.testing.assert_allclose(abs(d).max(), r.distance, atol=1e-12)
            np.testing.assert_allclose(
                -d[int(r.capacity) - 1], r.capacity_gap, atol=1e-12
            )
            np.testing.assert_allclose(abs(r.capacity_gap), r.distance, atol=1e-12)
            negative, positive = min(d) < -1e-12, max(d) > 1e-12
            assert (
                r.order
                == {
                    (True, True): "crossing_spectra",
                    (False, True): "view_dominates_all_m",
                    (True, False): "reference_dominates_all_m",
                    (False, False): "identical",
                }[negative, positive]
            )
    if out.name == "flights":
        audit = json.loads((out / "audit.json").read_text())
        assert (summary.events == audit["unique_legs"]).all()
        assert (summary.loc[summary.view == "floor300", "distance"] == 0).all()
        spread = pd.read_csv(out / "spreading.csv")
        check_flight_curves(out, spread)
        if work:
            with np.load(work / "legs.npz", allow_pickle=False) as legs:
                actual = flight_counts(legs, audit)
            assert len(summary) == len(actual)
            assert set(zip(summary.width, summary.view)) == set(actual)
            for r in summary.itertuples():
                counts = actual[r.width, r.view]
                assert len(counts) == r.occupied and counts.sum() == r.events
                curve = tails[(tails.width == r.width) & (tails.view == r.view)]
                assert np.array_equal(curve.m, np.arange(1, counts.max() + 1))
                expected = [
                    np.maximum(counts - m, 0).sum() / counts.sum() for m in curve.m
                ]
                np.testing.assert_allclose(curve["tail"], expected, atol=1e-12)
        assert (spread.lower <= spread.upper).all()
        np.testing.assert_allclose(spread.native - spread.reference, spread["shift"])
        for r in spread.itertuples():
            assert r.certified == (
                "higher" if r.lower > 1e-10 else "lower" if r.upper < -1e-10 else "open"
            )
        print(out.name, audit, len(spread), "spreading tasks")
        return
    audit = pd.read_csv(out / "recordings.csv")
    held = pd.read_csv(out / "held_out.csv")
    assert audit.unit.is_unique and held.unit.is_unique
    if out.name == "cells":
        assert len(audit) == 255 and audit.group.nunique() == 79
        assert audit.group.eq(
            audit.state + "_" + audit.unit.str.split("_").str[-1].str.split("-").str[0]
        ).all()
    else:
        assert len(audit) == 173
    assert set(audit.loc[audit.predictions > 0, "unit"]) == set(held.unit)
    assert held.groupby("group").fold.nunique().max() == 1 and held.fold.nunique() == 5
    for row in pd.read_csv(out / "motion.csv").itertuples():
        np.testing.assert_allclose(held[row.model].mean(), row.mse)
        np.testing.assert_allclose(
            1 - row.mse / held[row.reference].mean(), row.relative_reduction, atol=1e-12
        )
        assert row.examples == audit.predictions.sum() and row.units == len(held)
    if work:
        totals = {(w, v): [] for w, v in zip(summary.width, summary.view)}
        for r in audit.itertuples():
            events = pd.read_csv(work / out.name / r.unit / "events.csv.gz")
            if events.empty:
                continue
            assert (events.start >= 0).all() and (events.stop <= r.frames).all()
            assert (
                (events.start <= events.confirmed) & (events.confirmed < events.stop)
            ).all()
            factor = 140 if out.name == "fish" else 0.1
            np.testing.assert_allclose(
                events.duration, (events.stop - events.start) / factor
            )
            events = events[events.left == False]
            for (v, a, b), pair in events.groupby(["view", "a", "b"]):
                assert 0 <= a < b < (2 if out.name == "fish" else 3)
                assert np.all(pair.start.values[1:] >= pair.stop.values[:-1])
                for width in summary.width.unique():
                    frames = int(width * factor)
                    num = np.bincount(pair.start.to_numpy() // frames)[
                        : r.frames // frames
                    ]
                    totals[width, v].extend(num[num > 0])
        for r in summary.itertuples():
            c = np.array(totals[r.width, r.view])
            assert c.sum() == r.events and len(c) == r.occupied
            test = tails[(tails.width == r.width) & (tails.view == r.view)]
            expected = [np.maximum(c - m, 0).sum() / c.sum() for m in test.m]
            np.testing.assert_allclose(test["tail"], expected, atol=1e-12)
    print(
        out.name,
        len(audit),
        "recordings,",
        len(held),
        "held out,",
        len(summary),
        "spectra",
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Validation requires assertions. Run Python without -O.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--work", type=Path, help="Verify local results including event tables"
    )
    p.add_argument(
        "--chemistry",
        type=Path,
        help="Check Transition1x.h5 shapes and splits (requires h5py)",
    )
    args = p.parse_args()
    root = args.work if args.work else Path(__file__).resolve().parent
    for name in ("fish", "cells", "flights"):
        check_summary(root / "results" / name, args.work)
    if args.work:
        check_reproduction(args.work, Path(__file__).resolve().parent / "results")
    if args.chemistry:
        check_chemistry(args.chemistry)
    print("Validation passed")
