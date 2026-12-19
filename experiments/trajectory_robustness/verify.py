"""Validate tables, and optionally regenerate pair-window counts from private intermediates."""

import argparse
import json
from pathlib import Path

import numpy as np
import pandas as pd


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
            if r.order == "crossing_spectra":
                assert min(d) < -1e-12 and max(d) > 1e-12
    if out.name == "flights":
        audit = json.loads((out / "audit.json").read_text())
        assert (summary.events == audit["unique_legs"]).all()
        assert (summary.loc[summary.view == "floor300", "distance"] == 0).all()
        spread = pd.read_csv(out / "spreading.csv")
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
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--work", type=Path, help="Verify local results including event tables"
    )
    args = p.parse_args()
    root = args.work if args.work else Path(__file__).resolve().parent
    for name in ("fish", "cells", "flights"):
        check_summary(root / "results" / name, args.work)
    print("Validation passed")
