"""Blocked ridge validation. No representation selection, tuning or window splits."""

import numpy as np
import pandas as pd
from sklearn.linear_model import Ridge
from sklearn.model_selection import GroupKFold
from sklearn.preprocessing import StandardScaler
from threadpoolctl import threadpool_limits


def validate(frame, out):
    counts = [c for c in frame if c.startswith("count_")]
    spatial = ["distance", "farthest", "lag_distance", "log_distance", "bearing"]
    motion = frame.drop(
        columns=counts
        + ["group", "unit", "focal", "t", "y"]
        + [c for c in spatial if c in frame]
    )
    motion = pd.get_dummies(motion, columns=["state"], dtype=float)
    geo = pd.concat([motion, frame[[c for c in spatial if c in frame]]], axis=1)
    x = geo.to_numpy(dtype=float)
    columns = {
        "motion": list(range(motion.shape[1])),
        "continuous": list(range(x.shape[1])),
    }
    for c in counts:
        key = c[6:]
        n = frame[c].to_numpy()
        k = x.shape[1]
        x = np.column_stack([x, n > 0, n, 1 - 0.8**n])
        columns[key + "_any"] = columns["continuous"] + [k]
        columns[key] = columns[key + "_any"] + [k + 1, k + 2]
    y = frame.y.to_numpy()
    losses = frame[["unit", "group"]].copy()
    errors = np.empty((len(x), len(columns)))
    with threadpool_limits(limits=1):
        for fold, (train, test) in enumerate(
            GroupKFold(5).split(x, y, groups=frame.group)
        ):
            assert set(frame.group.iloc[train]).isdisjoint(frame.group.iloc[test])
            losses.loc[test, "fold"] = fold
            scaler = StandardScaler().fit(x[train])
            a, b = scaler.transform(x[train]), scaler.transform(x[test])
            for j, col in enumerate(columns.values()):
                pred = (
                    Ridge(alpha=10, solver="cholesky")
                    .fit(a[:, col], y[train])
                    .predict(b[:, col])
                )
                errors[test, j] = (
                    y[test] - np.clip(pred, 0, 2 if "depth" in frame else 1)
                ) ** 2
    losses[list(columns)] = errors
    means = losses.groupby(["unit", "group", "fold"], as_index=False).mean()
    means.to_csv(out / "held_out.csv", index=False)
    # Resample recording groups, preserving the equal-recording point estimator.
    groups = means.groupby("group")
    weights = np.random.default_rng(739).multinomial(
        groups.ngroups, np.ones(groups.ngroups) / groups.ngroups, size=1000
    )
    stats = []
    for name in columns:
        if name == "motion" or name.endswith("_any"):
            continue
        for reference in (
            ["motion"] if name == "continuous" else ["continuous", name + "_any"]
        ):
            m = means[name].mean()
            baseline = means[reference].mean()
            sums = groups[[name, reference]].sum().to_numpy()
            draws = weights @ sums
            lo, hi = np.quantile(1 - draws[:, 0] / draws[:, 1], [0.025, 0.975])
            stats.append(
                {
                    "model": name,
                    "reference": reference,
                    "units": len(means),
                    "groups": groups.ngroups,
                    "examples": len(x),
                    "mse": m,
                    "reference_mse": baseline,
                    "relative_reduction": 1 - m / baseline,
                    "p025": lo,
                    "p975": hi,
                }
            )
    pd.DataFrame(stats).to_csv(out / "motion.csv", index=False)
