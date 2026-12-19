"""Forecast from past confirmations and compare matched geometric controls by file."""

import argparse
from pathlib import Path

import numpy as np
import pandas as pd
from sklearn.model_selection import GroupKFold
from threadpoolctl import threadpool_limits


def bootstrap(a, b, relative=False):
    """Estimate b-a, or fractional loss reduction from a to b."""
    x = np.column_stack([a, b])
    x = x[np.isfinite(x).all(axis=1)]
    if not len(x):
        return {"files": 0}
    weights = np.random.default_rng(9245).multinomial(
        len(x), np.ones(len(x)) / len(x), 4000
    )
    first, last = np.vstack([x.mean(axis=0), weights @ x / len(x)]).T
    diff = 1 - last / first if relative else last - first
    lo, hi = np.quantile(diff[1:], [0.025, 0.975])
    return {
        "files": len(x),
        "reference": first[0],
        "estimate": last[0],
        "contrast": diff[0],
        "p025": lo,
        "p975": hi,
    }


def models(data):
    base, local = data["base"], data["local"]
    baseline = np.column_stack([base, local])
    yield "motion", base
    yield "local", baseline
    for key, count in data.items():
        if key in {"target", "base", "local"}:
            continue
        x = np.column_stack([baseline, count > 0])
        if key == "primary":
            yield "any", x
            yield "linear", np.column_stack([x, count])
        yield key, np.column_stack([x, count, 1 - 0.8**count])


def predict(work, units):
    packs = []
    for name in units:
        with np.load(work / f"{name}.npz") as z:
            packs.append(dict(z))
    data = {k: np.concatenate([p[k] for p in packs]) for k in packs[0]}
    group = np.repeat(np.arange(len(packs)), [len(p["target"]) for p in packs])
    y = data["target"]
    assert np.isfinite(y).all() and np.all((0 <= y) & (y <= 2))
    # Only file identity and row counts determine the split.
    folds = list(GroupKFold(n_splits=5).split(y, groups=group))
    results = []
    for label, x in models(data):
        assert np.isfinite(x).all()
        for fold, (train, test) in enumerate(folds):
            assert not set(group[train]).intersection(group[test])
            mu = x[train].mean(axis=0)
            sd = x[train].std(axis=0)
            sd[sd < 1e-10] = 1
            z = (x[train] - mu) / sd
            center = y[train].mean()
            coef = np.linalg.solve(
                z.T @ z + 10 * np.eye(z.shape[1]), z.T @ (y[train] - center)
            )
            pred = np.clip(center + ((x[test] - mu) / sd) @ coef, 0, 2)
            error = (y[test] - pred) ** 2
            for j in np.unique(group[test]):
                mask = group[test] == j
                counts = data["primary"][test[mask]]
                results.append(
                    {
                        "unit": units[j],
                        "fold": fold,
                        "model": label,
                        "n": mask.sum(),
                        "positive": (counts > 0).sum(),
                        "multiple": (counts > 1).sum(),
                        "mse": error[mask].mean(),
                    }
                )
    losses = pd.DataFrame(results)
    losses.to_csv(work / "results/losses.csv", index=False)
    scores = losses.pivot(index="unit", columns="model", values="mse")
    rows = []
    for ref, values in [
        ("motion", ["local"]),
        ("local", scores.columns.drop(["motion", "local"])),
        ("any", ["linear", "primary"]),
        ("linear", ["primary"]),
    ]:
        for label in values:
            rows.append(
                dict(
                    baseline=ref,
                    model=label,
                    **bootstrap(scores[ref], scores[label], relative=True),
                )
            )
    pd.DataFrame(rows).to_csv(work / "results/forecast.csv", index=False)


def contrast(out):
    df = pd.read_csv(out / "alignment.csv")
    df["change"] = df.after - df.before
    rows = []
    cols = ["delay", "floor", "margin", "subset"]
    for keys, group in df.groupby(cols):
        paired = group.pivot(index="unit", columns="mirror", values="change")
        rows.append(
            dict(
                zip(cols, keys),
                observed_n=group.loc[~group.mirror, "n"].sum(),
                reflected_n=group.loc[group.mirror, "n"].sum(),
                **bootstrap(paired[True], paired[False]),
            )
        )
    pd.DataFrame(rows).to_csv(out / "contrast.csv", index=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    work = parser.parse_args().work
    units = pd.read_csv(work / "results/recordings.csv").unit.tolist()
    assert len(units) == len(set(units)) == 28
    contrast(work / "results")
    with threadpool_limits(limits=1):
        predict(work, units)
