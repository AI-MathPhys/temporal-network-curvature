"""Reconstruct unordered flight-pair proximity from the independent PRC selection."""

import argparse
import csv
import itertools
import json
from pathlib import Path

import numpy as np
import pandas as pd
import pyarrow.parquet as pq
from episodes import episodes
from metrics import count_hist, descriptors, summarize
from recover import digest
from scipy.spatial import cKDTree

HERE = Path(__file__).resolve().parent
DATE = "2022-06-27"
DAY = 86400
BASE = 5
FT = 0.3048
# radius (km), altitude band (ft), elapsed dwell (s), split (s of far
# sample bins), cadence (s), exit multiplier, unchanged-coordinate lag (s).
PRIMARY = (25, 2000, 30, 20, 10, 1.2, 3)


def definitions():
    views = {"primary": PRIMARY}
    for column, (label, opts) in enumerate(
        [
            ("km", (10, 50)),
            ("ft", (1000, 4000)),
            ("span", (0, 60)),
            ("split", (10, 40)),
            ("grid", (5, 20)),
            ("exit", (1.0,)),
            ("fresh", (1, 0)),
        ]
    ):
        for value in opts:
            views[f"{label}_{value}"] = (
                PRIMARY[:column] + (value,) + PRIMARY[column + 1 :]
            )
    return views


def cartesian(lat, lon, alt_ft):
    lat, lon = np.deg2rad(lat), np.deg2rad(lon)
    radius = 6371008.8 + FT * alt_ft
    xy = radius * np.cos(lat)
    return np.column_stack((xy * np.cos(lon), xy * np.sin(lon), radius * np.sin(lat)))


def load_inputs(root):
    paths = {}
    with (HERE / "sources.csv").open() as f:
        for r in csv.DictReader(f):
            if r["source"] == "prc":
                p = root / r["local_path"]
                if (
                    p.stat().st_size != int(r["downloaded_bytes"])
                    or digest(p) != r["sha256"]
                ):
                    raise ValueError(f"Unexpected PRC input: {p.name}")
                paths[p.name] = p
    meta = pd.read_csv(
        paths["flight_list.csv"],
        usecols=[
            "flight_id",
            "date",
            "actual_offblock_time",
            "arrival_time",
            "taxiout_time",
        ],
    ).set_index("flight_id")
    if not meta.index.is_unique:
        raise ValueError("Ambiguous listed flight IDs")
    epoch = pd.Timestamp(DATE, tz="UTC")
    filepath = paths[DATE + ".parquet"]
    keys = pq.read_table(filepath, columns=["flight_id", "timestamp"]).to_pandas()
    if keys.duplicated(["flight_id", "timestamp"]).any():
        raise ValueError("Ambiguous positions at identical timestamps")
    day = keys.timestamp.between(epoch, epoch + pd.Timedelta(days=1), inclusive="left")
    ids = pd.Index(keys.flight_id.unique())
    audit = {
        "parquet_rows": len(keys),
        "day_rows": int(day.sum()),
        "parquet_ids": len(ids),
        "listed_ids": len(ids.intersection(meta.index)),
    }
    del keys, day
    meta = meta.loc[meta.date == DATE].copy()
    for c in ("actual_offblock_time", "arrival_time"):
        meta[c] = (pd.to_datetime(meta[c], utc=True) - epoch).dt.total_seconds()
    meta["begin"] = meta.actual_offblock_time + 60 * meta.taxiout_time
    meta = meta[
        (meta.actual_offblock_time >= 0)
        & (meta.arrival_time < DAY)
        & (meta.taxiout_time >= 0)
        & (meta.begin < meta.arrival_time)
    ]
    d = pq.read_table(
        filepath,
        columns=["timestamp", "flight_id", "latitude", "longitude", "altitude"],
        filters=[("flight_id", "in", meta.index.tolist())],
    ).to_pandas()
    sec = (d.pop("timestamp") - epoch).dt.total_seconds()
    if not (sec % 1 == 0).all():
        raise ValueError("Subsecond observations must not be rounded")
    d["s"] = sec.astype(np.int32)
    audit.update(
        eligible_listed=len(meta),
        matched_ids=d.flight_id.nunique(),
        matched_rows=len(d),
    )
    keep = (d.s >= d.flight_id.map(meta.begin)) & (
        d.s < d.flight_id.map(meta.arrival_time)
    )
    keep &= (
        d.latitude.between(-90, 90)
        & d.longitude.between(-180, 180)
        & d.altitude.between(10000, 45000)
    )
    d = d.loc[keep].sort_values(["flight_id", "s"], ignore_index=True)
    audit["in_band_rows"] = len(d)
    if d.duplicated(["s", "latitude", "longitude", "altitude"]).any():
        raise ValueError("Coincident records may duplicate a physical track")
    return d, audit


def positions(d, audit):
    s = d.s.to_numpy()
    ids, labels = pd.factorize(d.flight_id, sort=True)
    lat, lon, h = (d[c].to_numpy() for c in ("latitude", "longitude", "altitude"))
    # With unique integer times sorted by flight, ten rows spanning exactly
    # ten seconds guarantee that all eleven reports survived the filters.
    j = np.flatnonzero(s % BASE == 0)
    j = j[j >= 10]
    j = j[(ids[j] == ids[j - 10]) & (s[j] - s[j - 10] == 10)]
    audit["complete_history_ticks"] = len(j)
    xyz = cartesian(lat[j], lon[j], h[j])
    old = cartesian(lat[j - 10], lon[j - 10], h[j - 10])
    speed = np.linalg.norm(xyz - old, axis=1) / 10
    keep = (speed >= 50) & (speed <= 360) & (abs(h[j] - h[j - 10]) * FT <= 400)
    j, xyz = j[keep], xyz[keep]
    audit["plausible_ticks"] = len(j)
    order = np.argsort(s[j], kind="stable")
    j, xyz = j[order], xyz[order]
    fresh = {0: np.ones(len(j), dtype=bool)}
    for lag in (1, 3):
        fresh[lag] = (lat[j] != lat[j - lag]) | (lon[j] != lon[j - lag])
    return s[j], ids[j], xyz, h[j], fresh, labels


def candidates(t, ids, xyz, n):
    # Search every base tick, before freshness filters. A pair must be
    # inside some entry radius at least once to produce any episode.
    bounds = np.r_[0, np.flatnonzero(np.diff(t)) + 1, len(t)]
    limit = max(v[0] for v in definitions().values()) * 1000
    pairs = set()
    for lo, hi in itertools.pairwise(bounds):
        a, b = cKDTree(xyz[lo:hi]).query_pairs(limit, output_type="ndarray").T
        u, v = ids[lo + a], ids[lo + b]
        pairs.update((np.minimum(u, v) * n + np.maximum(u, v)).tolist())
    return [divmod(x, n) for x in sorted(pairs)]


def extract(t, ids, xyz, h, fresh, labels, audit):
    n = len(labels)
    lookup = np.full((n, DAY // BASE), -1, dtype=np.int32)
    lookup[ids, t // BASE] = np.arange(len(t))
    views = definitions()
    pairs = candidates(t, ids, xyz, n)
    audit["candidate_pairs"] = len(pairs)
    found = []
    dummy = np.zeros(DAY // BASE, dtype=bool)
    for a, b in pairs:
        ticks = np.flatnonzero((lookup[a] >= 0) & (lookup[b] >= 0))
        x, y = lookup[a, ticks], lookup[b, ticks]
        dist = np.linalg.norm(xyz[x] - xyz[y], axis=1)
        dz = abs(h[x] - h[y])
        # Slice from a common multiple of all clocks, preserving UTC phase.
        origin = ticks[0] // 4 * 4
        z = np.empty(ticks[-1] + 1 - origin)
        for view, (km, ft, dwell, gap, step, ratio, lag) in views.items():
            ok = fresh[lag][x] & fresh[lag][y]
            level = np.maximum(dist / (1000 * km), dz / ft)
            if not np.any(ok & (level <= 1)):
                continue
            z.fill(np.nan)
            z[ticks[ok] - origin] = level[ok]
            stride = step // BASE
            # episodes uses inclusive bin lengths. Add one stride to get
            # a minimum elapsed span measured between observation times.
            bouts = episodes(
                z, dummy, 1.0, dwell // BASE + stride, gap // BASE, stride, ratio, False
            )
            for start, confirm, stop, left, right in bouts:
                found.append(
                    (
                        view,
                        a,
                        b,
                        (start + origin) * BASE,
                        (confirm + origin) * BASE,
                        (stop + origin) * BASE,
                        left,
                        right,
                    )
                )
    return pd.DataFrame(
        found, columns=["view", "a", "b", "start", "confirmed", "stop", "left", "right"]
    )


def run(root, work):
    d, audit = load_inputs(root)
    t, ids, xyz, h, fresh, labels = positions(d, audit)
    del d
    out = work / "proximity"
    out.mkdir(parents=True, exist_ok=True)
    if not (out / ".gitignore").exists():
        (out / ".gitignore").write_text("*\n")
    all_events = extract(t, ids, xyz, h, fresh, labels, audit)
    all_events["duration_s"] = all_events.stop - all_events.start
    all_events.to_csv(out / "events.csv.gz", index=False)
    np.save(
        out / "flight_ids.npy", np.asarray(labels, dtype=np.int64), allow_pickle=False
    )
    rows, features = [], []
    views = definitions()
    views["both_ends"] = PRIMARY
    for name, args in views.items():
        _, _, _, _, step, _, lag = args
        sel = (t % step == 0) & fresh[lag]
        counts = np.bincount(t[sel] // step, minlength=DAY // step).astype(np.int64)
        view = all_events[
            all_events.view == ("primary" if name == "both_ends" else name)
        ]
        events = view[~view.left]
        if name == "both_ends":
            events = events[~events.right]
        features.append(
            dict(
                view=name,
                ticks=int(sel.sum()),
                observed_ids=len(np.unique(ids[sel])),
                sampled_times=int((counts > 0).sum()),
                joint_pair_ticks=int((counts * (counts - 1) // 2).sum()),
                left_excluded=int(view.left.sum()),
                right_censored=int(events.right.sum()),
                **descriptors(events, len(labels), 1),
            )
        )
        for width in (1800, 3600, 7200):
            rows.append(
                {
                    "unit": DATE,
                    "view": name,
                    "width": width,
                    "hist": count_hist(events, DAY, width),
                }
            )
    public = out / "results"
    public.mkdir(exist_ok=True)
    pd.DataFrame(features).to_csv(public / "features.csv", index=False)
    summarize(pd.DataFrame(rows), public)
    (public / "audit.json").write_text(json.dumps(audit, indent=2) + "\n")
    print(audit, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("work", type=Path)
    args = p.parse_args()
    run(args.root, args.work)
