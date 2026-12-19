"""Recording-local Atlas descriptors, rank tails and paired sensitivity estimates."""

import sys
from pathlib import Path

import numpy as np
import pandas as pd

REPO = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(REPO / "src"), str(REPO / "scripts" / "atlas_toolkit")]
from compute_atlas_features import compute_network_features
from temporal_curvature import classify_dominance, rank_tail_spectrum


def descriptors(events, n, scale):
    """Toolkit descriptors are incidence-based, including for airport records."""
    rows = (
        events[["start", "a", "b"]]
        .sort_values("start", kind="stable")
        .to_numpy(dtype=np.int64)
    )
    t = rows[:, 0] * scale
    flat = rows[:, 1:].flatten()
    ptr = np.arange(0, len(flat) + 1, 2)
    result = compute_network_features(t, ptr, flat, n, fit_iet=False)
    return dict(
        result,
        nodes=n,
        events=len(t),
        active_nodes=len(np.unique(flat)),
        distinct_edges=len(np.unique(rows[:, 1:], axis=0)),
    )


def count_hist(events, length, width):
    complete = events.loc[events.start < length // width * width]
    counts = complete.groupby([complete.start // width, "a", "b"]).size().to_numpy()
    return np.bincount(counts, minlength=2)


def comparison(x, y):
    # Compare x to y, including the final zero. Never impute an empty spectrum.
    if not (x.sum() and y.sum()):
        return {"order": "undefined"}
    size = max(x.max(), y.max())
    a = rank_tail_spectrum(x, size)
    b = rank_tail_spectrum(y, size)
    delta = a - b
    k = np.argmax(abs(delta)) + 1
    distance = abs(delta[k - 1])
    gap = np.minimum(x, k).sum() / x.sum() - np.minimum(y, k).sum() / y.sum()
    np.testing.assert_allclose(gap, -delta[k - 1], atol=1e-12)
    relation = (
        classify_dominance(a, b).replace("orig", "view").replace("shuf", "reference")
    )
    return {
        "order": relation,
        "distance": distance,
        "capacity": k,
        "capacity_gap": gap,
        "min_tail_gap": delta.min(),
        "max_tail_gap": delta.max(),
        "min_rank": delta.argmin() + 1,
        "max_rank": delta.argmax() + 1,
    }


def boot_tail(hist, weights):
    sums = weights @ hist.astype(float)
    # Number at each rank and then mass strictly above m
    ranks = np.cumsum(sums[:, :0:-1], axis=1)
    mass = np.cumsum(ranks, axis=1)[:, ::-1]
    return np.divide(
        mass, mass[:, :1], out=np.full_like(mass, np.nan), where=mass[:, :1] > 0
    )


def summarize(records, out):
    summaries, spectra = [], []
    for width, group in records.groupby("width"):
        width_max = max(group["hist"].map(len))
        units = sorted(group.unit.unique())
        rng = np.random.default_rng(38271)
        weights = rng.multinomial(
            len(units), np.ones(len(units)) / len(units), size=1000
        )
        samples, tails = {}, {}
        for name, rows in group.groupby("view"):
            assert sorted(rows.unit) == units
            h = np.array(
                [
                    np.pad(v, (0, width_max - len(v)))
                    for v in rows.sort_values("unit")["hist"]
                ]
            )
            samples[name] = np.repeat(np.arange(width_max), h.sum(axis=0))
            if len(units) > 1:
                tails[name] = boot_tail(h, weights)
        ref = samples["primary"]
        for name, x in samples.items():
            entry = dict(
                width=width,
                view=name,
                units=len(units),
                events=x.sum(),
                occupied=len(x),
                **comparison(x, ref),
            )
            if x.size:
                yield1 = (1 - 0.8**x).sum()
                entry.update(
                    single_hit_total=yield1,
                    efficiency=yield1 / x.sum(),
                    capacity1_total=len(x),
                    capacity1_eff=len(x) / x.sum(),
                    mean_count=x.mean(),
                )
                for m, l in enumerate(rank_tail_spectrum(x), 1):
                    spectra.append({"width": width, "view": name, "m": m, "tail": l})
            if tails:
                delta = np.max(abs(tails[name] - tails["primary"]), axis=1)
                entry["valid_draws"] = np.isfinite(delta).sum()
                if entry["valid_draws"]:
                    entry["p025"], entry["p975"] = np.nanquantile(delta, [0.025, 0.975])
            summaries.append(entry)
    pd.DataFrame(summaries).to_csv(out / "sensitivity.csv", index=False)
    pd.DataFrame(spectra).to_csv(out / "spectra.csv", index=False)
