"""Exploratory cell coordination around confirmed proximity onsets, by cell line."""

import argparse
from pathlib import Path

import numpy as np
import pandas as pd
from episodes import cosine
from tracks import read_track, tasks_for


def measure(root, work):
    records = []
    for archive, member, folder, _, unit, line, _ in tasks_for(
        root, work, "cells", None
    ):
        pos, _, _ = read_track(archive, member, False)
        events = pd.read_csv(folder / "events.csv.gz")
        events = events[events.left == False]
        for e in events.itertuples():
            t, u = e.start, e.confirmed
            if t < 2 or u + 2 >= len(pos):
                continue
            before = (pos[t] - pos[t - 2])[[e.a, e.b]]
            after = (pos[u + 2] - pos[u])[[e.a, e.b]]
            pre = cosine(*before)
            post = cosine(*after)
            if np.isfinite(pre) and np.isfinite(post):
                records.append(
                    {
                        "unit": unit,
                        "line": line,
                        "view": e.view,
                        "pre": pre,
                        "post": post,
                    }
                )
    df = pd.DataFrame(records)
    grouped = df.groupby(["line", "view", "unit"]).agg(
        pre=("pre", "mean"), post=("post", "mean"), episodes=("unit", "size")
    )
    grouped["change"] = grouped.post - grouped.pre
    # Each recording receives equal weight even if it contains many encounters.
    group = grouped.groupby(level=["line", "view"])
    summary = group.agg(
        before=("pre", "mean"),
        after=("post", "mean"),
        change=("change", "mean"),
        episodes=("episodes", "sum"),
        recordings=("episodes", "size"),
    )
    summary.to_csv(work / "results/cells/coordination.csv")
    # Repeat on the same recordings across radii, although qualifying episodes can differ.
    panel = grouped.change.unstack("view")[
        ["radius_15", "primary", "radius_35"]
    ].dropna()
    estimates = []
    for line, block in panel.groupby(level="line"):
        rng = np.random.default_rng(917)
        weights = rng.multinomial(
            len(block), np.ones(len(block)) / len(block), size=1000
        )
        for name, values in block.items():
            lo, hi = np.quantile(
                weights @ values.to_numpy() / len(block), [0.025, 0.975]
            )
            estimates.append(
                {
                    "line": line,
                    "view": name,
                    "recordings": len(block),
                    "mean_change": values.mean(),
                    "p025": lo,
                    "p975": hi,
                }
            )
    pd.DataFrame(estimates).to_csv(
        work / "results/cells/coordination_matched.csv", index=False
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    measure(args.root, args.work)
