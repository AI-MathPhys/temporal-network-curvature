"""Post hoc stress test of the onset convention on the same recorded bouts."""

import argparse
from collections import defaultdict
from pathlib import Path

import numpy as np
import pandas as pd
from metrics import comparison


def check(work, kind):
    root = work / "results" / kind
    width = 16800 if kind == "fish" else 12
    table = pd.read_csv(root / "recordings.csv")
    counts = defaultdict(list)
    for row in table.itertuples():
        ev = pd.read_csv(work / kind / row.unit / "events.csv.gz")
        if ev.empty:
            continue
        ev = ev[ev.start < row.frames // width * width]
        for label, subset in [
            ("observed_start", ev[~ev.left]),
            ("both_ends", ev[~ev.left & ~ev.right]),
            ("all_fragments", ev),
        ]:
            for (v, a, b), pair in subset.groupby(["view", "a", "b"]):
                n = np.bincount(pair.start.to_numpy() // width)
                counts[label, v].extend(n[n > 0])
    result = []
    for (label, view), values in sorted(counts.items()):
        x = np.asarray(values)
        y = np.asarray(counts[label, "primary"])
        result.append(
            {
                "rule": label,
                "view": view,
                "events": int(x.sum()),
                "efficiency": float((1 - 0.8**x).sum() / x.sum()),
                **comparison(x, y),
            }
        )
    frame = pd.DataFrame(result)
    orig = frame.query("rule=='observed_start'").set_index("view").sort_index()
    ref = (
        pd.read_csv(root / "sensitivity.csv")
        .query("width==120")
        .set_index("view")
        .sort_index()
    )
    for field in ["events", "efficiency", "distance"]:
        np.testing.assert_allclose(orig[field], ref[field], atol=1e-12)
    frame.to_csv(root / "censoring.csv", index=False)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    args = p.parse_args()
    for source in ["fish", "cells"]:
        check(args.work, source)
