"""Read the recovered nested archives and analyse projected Euglena encounters."""

import argparse
import csv
import io
import sys
from concurrent.futures import ProcessPoolExecutor
from itertools import chain
from pathlib import Path
from zipfile import ZipFile

import numpy as np
import pandas as pd
from numba import njit
from scipy.spatial import cKDTree

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from episodes import cosine, episodes, norm
from metrics import count_hist, descriptors, summarize
from recover import digest

# radius, consecutive near and far observations, exit multiplier, stride, jump screen
RULES = {"primary": (40, 2, 2, 1.2, 1, False)}
for label, col, vals in [
    ("radius", 0, [30, 50]),
    ("near", 1, [1, 3]),
    ("far", 2, [1, 3]),
    ("exit", 3, [1]),
    ("stride", 4, [2]),
    ("jump", 5, [True]),
]:
    for val in vals:
        setting = list(RULES["primary"])
        setting[col] = val
        RULES[f"{label}_{val}"] = tuple(setting)
COLS = ["view_id", "a", "b", "start", "confirmed", "stop", "left", "right"]


def archive(root):
    with (HERE.parent / "sources.csv").open() as f:
        (row,) = [
            r
            for r in csv.DictReader(f)
            if r["local_path"].endswith("/experimental_data.zip")
        ]
    p = root / row["local_path"]
    if digest(p) != row["sha256"]:
        raise ValueError(f"Unexpected archive digest for {p}")
    return p


def load(path, member):
    with ZipFile(path) as outer, ZipFile(io.BytesIO(outer.read(member))) as z:
        (name,) = [
            s for s in z.namelist() if s.endswith(".csv") and not s.startswith("__")
        ]
        data = z.read(name)
    if data.startswith(b"Average,"):
        summary = pd.read_csv(io.BytesIO(data), skiprows=2)
        assert name == "exp-ftau-0.48-T02-coord.csv" and summary.Time.nunique() == 500
        return None
    cols = ["Position X", "Position Y", "Unit", "Time", "Parent", "ID"]
    df = pd.read_csv(io.BytesIO(data), skiprows=3, usecols=cols)
    assert df.Unit.eq("um").all() and df.ID.is_unique and not df.isna().any().any()
    df.sort_values(["Parent", "Time"], inplace=True)
    xy = df[cols[:2]].to_numpy(dtype=float)
    t = df.Time.to_numpy(dtype=np.int64) - 1
    ids, parent, counts = np.unique(df.Parent, return_inverse=True, return_counts=True)
    assert np.all(np.isfinite(xy)) and t.min() >= 0
    assert np.all(np.diff(t)[np.diff(parent) == 0] == 1)
    ptr = np.r_[0, counts.cumsum()]
    return xy, t, ids, parent, ptr


def candidates(xy, t, parent, axis_sum, mirror):
    """All pairs ever in entry range. Clip forecast distances at 50 micrometres."""
    order = t.argsort(kind="stable")
    degree = np.zeros(len(t), dtype=int)
    nearest = np.full(len(t), 50.0)
    keys = []
    size = int(parent.max()) + 1
    for rows in np.split(order, np.cumsum(np.bincount(t))[:-1]):
        if len(rows) < 2:
            continue
        z = xy[rows]
        tree = cKDTree(z)
        if mirror:
            other = z.copy()
            other[:, 1] = axis_sum - z[:, 1]
            pairs = tree.sparse_distance_matrix(
                cKDTree(other), 50, output_type="ndarray"
            )
            i, j = pairs["i"], pairs["j"]
            keep = i < j
            a, b = rows[i[keep]], rows[j[keep]]
        else:
            pair = tree.query_pairs(50, output_type="ndarray")
            a, b = rows[pair].T
            dist = norm(xy[a] - xy[b])
            for side in (a, b):
                np.minimum.at(nearest, side, dist)
                np.add.at(degree, side[dist <= 40], 1)
        keys.append(
            np.minimum(parent[a], parent[b]) * size + np.maximum(parent[a], parent[b])
        )
    return np.unique(np.concatenate(keys)), degree, nearest


@njit(cache=True)
def scan(keys, ptr, t, xy, axis_sum, mirror, settings):
    """Run the shared state machine on each pair's uninterrupted overlap."""
    rows = []
    size = len(ptr) - 1
    for key in keys:
        a, b = key // size, key % size
        ta, tb = t[ptr[a]], t[ptr[b]]
        start = max(ta, tb)
        end = min(t[ptr[a + 1] - 1], t[ptr[b + 1] - 1]) + 1
        n = end - start
        i, j = ptr[a] + start - ta, ptr[b] + start - tb
        ds = np.empty(n)
        facing = np.zeros(n, dtype=np.bool_)
        cuts = [0]
        for k in range(n):
            dy = xy[i + k, 1] - (axis_sum - xy[j + k, 1] if mirror else xy[j + k, 1])
            ds[k] = np.sqrt((xy[i + k, 0] - xy[j + k, 0]) ** 2 + dy**2)
            if k:
                for p in (i + k, j + k):
                    if (xy[p, 0] - xy[p - 1, 0]) ** 2 + (
                        xy[p, 1] - xy[p - 1, 1]
                    ) ** 2 > 1600:
                        cuts.append(k)
                        break
        cuts.append(n)
        for v in range(len(settings)):
            r, near, far, ratio, stride, jump = settings[v]
            step = int(stride)
            for part in range(len(cuts) - 1 if jump else 1):
                lo, hi = (cuts[part], cuts[part + 1]) if jump else (0, n)
                lo += (-(start + lo)) % step
                if lo >= hi:
                    continue
                # A skipped frame cannot hide missing data within a continuous segment.
                for s, c, e, left, right in episodes(
                    ds[lo:hi:step], facing, r, int(near), int(far), 1, ratio, False
                ):
                    anchor = start + lo
                    rows.append(
                        (
                            v,
                            a,
                            b,
                            anchor + s * step,
                            anchor + c * step,
                            min(start + hi, anchor + e * step),
                            int(left),
                            int(right),
                        )
                    )
    return rows


def motion(events, xy, t, ptr, mirror, axis_sum):
    a, b, starts = events[["a", "b", "start"]].to_numpy().T
    ia = ptr[a] + starts - t[ptr[a]]
    ib = ptr[b] + starts - t[ptr[b]]
    repeats = events.duplicated(["a", "b"]).to_numpy()
    out = []
    for delay, floor, margin in [(3, 2, 0), (5, 2, 0), (3, 4, 0), (3, 2, 100)]:
        keep = np.ones(len(a), bool)
        for ix, p in [(ia, a), (ib, b)]:
            keep &= (ix - 3 >= ptr[p]) & (ix + delay + 2 < ptr[p + 1])
            if margin:
                keep &= abs(xy[ix, 1] - axis_sum / 2) > margin
        i, j = ia[keep], ib[keep]
        pre, post = [], []
        valid = np.ones(len(i), bool)
        for ix in (i, j):
            u = xy[ix - 1] - xy[ix - 3]
            v = xy[ix + delay + 2] - xy[ix + delay]
            valid &= (norm(u) > floor) & (norm(v) > floor)
            pre.append(u)
            post.append(v)
        if mirror:
            pre[1][:, 1] *= -1
            post[1][:, 1] *= -1
        first, last = cosine(*pre), cosine(*post)
        for subset in ("all", "first", "repeat"):
            mask = (
                valid
                if subset == "all"
                else valid & (repeats[keep] == (subset == "repeat"))
            )
            out.append(
                {
                    "delay": delay,
                    "floor": floor,
                    "margin": margin,
                    "subset": subset,
                    "n": mask.sum(),
                    "before": first[mask].mean() if mask.any() else np.nan,
                    "after": last[mask].mean() if mask.any() else np.nan,
                }
            )
    return out


def forecast(xy, t, parent, ptr, degree, nearest, freq, observed, reflected):
    lo = ptr[parent]
    usable = (np.arange(len(t)) - lo >= 6) & (np.arange(len(t)) + 3 < ptr[parent + 1])
    k = np.flatnonzero(usable & (t % 5 == 0))
    prior = xy[k] - xy[k - 2]
    future = xy[k + 3] - xy[k + 1]
    k = k[(norm(prior) > 2) & (norm(future) > 2)]
    prior, future, old = xy[k] - xy[k - 2], xy[k + 3] - xy[k + 1], xy[k - 2] - xy[k - 4]
    target = 1 - cosine(prior, future)
    pop = np.bincount(t)
    # Displacements available at each frame, with no use of future survivors.
    rows = np.flatnonzero(np.arange(len(t)) - lo >= 2)
    vel = xy[rows] - xy[rows - 2]
    ok = norm(vel) > 2
    velocity = vel[ok] / norm(vel[ok])[:, None]
    index = t[rows[ok]]
    den = np.bincount(index, minlength=len(pop))
    mean = np.column_stack(
        [np.bincount(index, weights=c, minlength=len(pop)) for c in velocity.T]
    ) / np.maximum(den[:, None], 1)
    base = np.column_stack(
        [
            xy[k],
            xy[k] ** 2,
            prior,
            norm(prior),
            norm(old),
            np.nan_to_num(cosine(prior, old)),
            t[k] / len(pop),
            pop[t[k]],
            mean[t[k]],
            k - lo[k],
            np.tile(np.array([0.48, 0.53, 1.23, 2, 5.4]) == freq, (len(k), 1)),
        ]
    )
    local = np.column_stack([nearest[k], nearest[k - 2], degree[k], degree[k - 2]])
    histories = {}
    for label, events in [*observed.items(), ("reflected", reflected)]:
        if label == "complete":
            continue
        a, b, c = events[["a", "b", "confirmed"]].to_numpy().T
        row = np.r_[ptr[a] + c - t[ptr[a]], ptr[b] + c - t[ptr[b]]]
        total = np.bincount(row, minlength=len(t)).cumsum()
        histories[label] = total[k] - total[k - 6]
    return dict(base=base, local=local, target=target, **histories), norm(
        mean[den > 0]
    ).mean()


def analyse(args):
    path, member, work = args
    name = Path(member).name[9:-14]
    freq = float(name.split("-")[0])
    data = load(path, member)
    if data is None:
        return None
    xy, t, ids, parent, ptr = data
    axis_sum = xy[:, 1].min() + xy[:, 1].max()
    pop = np.bincount(t)
    jump = (norm(np.diff(xy, axis=0)) > 40) & (np.diff(parent) == 0)
    info = {
        "unit": name,
        "ftau": freq,
        "rows": len(t),
        "frames": len(pop),
        "seen": (pop > 0).sum(),
        "tracks": len(ids),
        "median_length": np.median(np.diff(ptr)),
        "jumps": jump.sum(),
        "mean_count": pop[pop > 0].mean(),
        "xmin": xy[:, 0].min(),
        "xmax": xy[:, 0].max(),
        "ymin": xy[:, 1].min(),
        "ymax": xy[:, 1].max(),
    }
    details, align, hist = [], [], []
    for mirror in [False, True]:
        keys, deg, near = candidates(xy, t, parent, axis_sum, mirror)
        if not mirror:
            degree, nearest = deg, near
            info.update(multiple=(degree >= 2).mean(), mean_degree=degree.mean())
        rows = scan(
            keys, ptr, t, xy, axis_sum, mirror, np.array(list(RULES.values()), float)
        )
        all_rows = pd.DataFrame(rows, columns=COLS)
        del rows
        all_rows.to_csv(
            work / f"{name}_{int(mirror)}.csv.gz",
            index=False,
            compression={"method": "gzip", "compresslevel": 1},
        )
        groups = {
            label: all_rows[(all_rows.view_id == v) & (all_rows.left == 0)]
            for v, label in enumerate(RULES)
        }
        groups["complete"] = groups["primary"].loc[groups["primary"].right == 0]
        for label, df in groups.items():
            entry = {"unit": name, "mirror": mirror, "view": label}
            summary = {
                "events": len(df),
                "distinct_edges": len(df[["a", "b"]].drop_duplicates()),
            }
            if not mirror:
                summary = descriptors(df, len(ids), 1)
            details.append(
                dict(
                    **entry,
                    **summary,
                    right=df.right.sum(),
                    median_span=(df.stop - df.start).median(),
                    left=(
                        all_rows.loc[
                            all_rows.view_id == list(RULES).index(label), "left"
                        ].sum()
                        if label != "complete"
                        else np.nan
                    ),
                )
            )
            if not mirror:
                for width in (25, 50, 100):
                    hist.append(
                        {
                            "unit": name,
                            "view": label,
                            "width": width,
                            "hist": count_hist(df, len(pop), width),
                        }
                    )
            if label == "primary":
                align.extend(
                    dict(**entry, **s) for s in motion(df, xy, t, ptr, mirror, axis_sum)
                )
        if not mirror:
            observed = groups
        else:
            examples, order = forecast(
                xy, t, parent, ptr, degree, nearest, freq, observed, groups["primary"]
            )
            info.update(order=order, forecasts=len(examples["target"]))
            np.savez(work / f"{name}.npz", **examples)
            np.save(work / f"{name}_parents.npy", ids)
    print(name, info["rows"], info["forecasts"], flush=True)
    return info, details, align, hist


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("work", type=Path)
    p.add_argument("--workers", type=int, default=3)
    p.add_argument("--first", action="store_true", help="Smoke test on the first file")
    args = p.parse_args()
    path = archive(args.root)
    work = args.work
    out = work / "results"
    out.mkdir(exist_ok=True, parents=True)
    with ZipFile(path) as z:
        members = sorted(
            n
            for n in z.namelist()
            if n.startswith("experiment/exp-") and n.endswith(".csv.zip")
        )
        assert len(members) == 29
    jobs = [(path, m, work) for m in members]
    if args.first:
        results = [analyse(jobs[0])]
    else:
        with ProcessPoolExecutor(args.workers) as pool:
            results = [r for r in pool.map(analyse, jobs) if r is not None]
        assert len(results) == 28
    info, details, align, hist = zip(*results)
    pd.DataFrame(info).to_csv(out / "recordings.csv", index=False)
    pd.DataFrame(chain.from_iterable(details)).to_csv(
        out / "structure.csv", index=False
    )
    pd.DataFrame(chain.from_iterable(align)).to_csv(out / "alignment.csv", index=False)
    summarize(pd.DataFrame(chain.from_iterable(hist)), out)


if __name__ == "__main__":
    main()
