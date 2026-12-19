"""Directed airport events. No aircraft IDs, airport IDs or times enter public results."""

import argparse
import json
from pathlib import Path

import numpy as np
import pandas as pd
from metrics import comparison, count_hist, descriptors, summarize
from recover import digest
from temporal_curvature import contagion_simple_hetero_strict as cascade
from temporal_curvature import exact_twohop_and_bounds_hetero_strict as bounds
from temporal_curvature import rank_tail_spectrum

DAY = 86400
DATE = "2022-06-27"
SHA = "1c3d3caadf8840c731c562033f7b880df81d7e9d84dfbfb7fe79ff611364541c"


def load_day(path):
    if digest(path) != SHA:
        raise ValueError("Flight table differs from Zenodo 6797232")
    fields = ["firstseen", "lastseen", "origin", "destination", "icao24"]
    chunks = pd.read_csv(
        path, usecols=fields, dtype=str, chunksize=100000, keep_default_na=False
    )
    df = pd.concat(
        [x[x.firstseen.str.startswith(DATE)] for x in chunks], ignore_index=True
    )
    audit = {"first_seen_in_day": len(df)}
    for col in fields[:2]:
        df[col] = (
            pd.to_datetime(df[col], utc=True) - pd.Timestamp(DATE, tz="UTC")
        ).dt.total_seconds()
    df = df[(df.firstseen < df.lastseen) & (df.lastseen < DAY)]
    audit["within_day_positive"] = len(df)
    df = df[
        df.origin.str.fullmatch("[A-Z0-9]{4}")
        & df.destination.str.fullmatch("[A-Z0-9]{4}")
    ]
    audit["two_codes"] = len(df)
    df = df[df.origin != df.destination]
    audit["nonloop"] = len(df)
    df = df.drop_duplicates(fields)
    audit["unique_legs"] = len(df)
    codes, labels = pd.factorize(pd.concat([df.origin, df.destination]), sort=True)
    a, b = np.split(codes, 2)
    first = df.firstseen.to_numpy(dtype=np.int64)
    last = df.lastseen.to_numpy(dtype=np.int64)
    return first, last, a, b, labels, audit


def evaluate(stream, n, design, seed):
    """Fixed cohort of day-level airports. Bounds include the seed."""
    t, a, b = stream
    p = np.full(len(t), 0.2)
    counts, limits, means = [], [], []
    for start, end, origins in design:
        sl = slice(t.searchsorted(start), t.searchsorted(end, side="right"))
        args = t[sl], a[sl], b[sl], p[sl], n, end
        for source in origins:
            counts.extend(np.unique(b[sl][a[sl] == source], return_counts=True)[1])
            limits.append(bounds(*args, source)[5:7])
            means.append(
                [cascade(*args, source, seed + 64 * len(means) + i) for i in range(64)]
            )
    lo, hi = np.mean(limits, axis=0)
    assert lo <= hi + 1e-9
    return np.array(counts, dtype=int), lo, hi, np.mean(means, axis=0)


def benchmark(views, n, mu, out):
    rng = np.random.default_rng(12480)
    top = np.argsort(-np.bincount(views["primary"][1]), kind="stable")[:100]
    sources = [rng.choice(top, size=6, replace=False) for _ in range(20)]
    permutations = [rng.permutation(len(views["primary"][0])) for _ in range(5)]
    results, spectra, matched = [], [], []
    for rung in [1, 2, 5, 10, 20, 50, 100, 200]:
        horizon = rung * mu
        if horizon >= DAY:
            continue
        starts = np.linspace(0, DAY - 1 - horizon, 20)
        design = [(t, t + horizon, u) for t, u in zip(starts, sources)]
        for view, (t, a, b) in views.items():
            print(view, rung, flush=True)
            order = np.argsort(t, kind="stable")
            # Reassign edges to sorted timestamps. The same permutations apply to each clock.
            items = [
                evaluate(
                    (t[order], a[idx], b[idx]), n, design, 131000 * j + 1000000 * rung
                )
                for j, idx in enumerate([order] + permutations)
            ]
            x, lo, hi, y = items[0]
            if view == "primary":
                primary = x, lo, hi, y
            c0, lo0, hi0, y0 = primary
            matched.append(
                dict(
                    view=view,
                    rung=rung,
                    events=x.sum(),
                    primary_events=c0.sum(),
                    reach_difference=(y - y0).mean(),
                    paired_mc_se=(y - y0).std(ddof=1) / 8,
                    contrast_lower=lo - hi0,
                    contrast_upper=hi - lo0,
                    **comparison(x, c0),
                )
            )
            ref = np.concatenate([z[0] for z in items[1:]])
            lower = lo - np.mean([z[2] for z in items[1:]])
            upper = hi - np.mean([z[1] for z in items[1:]])
            mc = y - np.mean([z[3] for z in items[1:]], axis=0)
            cert = "higher" if lower > 1e-10 else "lower" if upper < -1e-10 else "open"
            results.append(
                dict(
                    view=view,
                    rung=rung,
                    seconds=horizon,
                    native=y.mean(),
                    reference=y.mean() - mc.mean(),
                    shift=mc.mean(),
                    min_shuffle_shift=min(y.mean() - z[3].mean() for z in items[1:]),
                    max_shuffle_shift=max(y.mean() - z[3].mean() for z in items[1:]),
                    mc_se=mc.std(ddof=1) / 8,
                    lower=lower,
                    upper=upper,
                    certified=cert,
                    **comparison(x, ref),
                )
            )
            for kind, counts in [("native", x), ("reference", ref)]:
                for m, val in enumerate(rank_tail_spectrum(counts), 1):
                    spectra.append(
                        {
                            "view": view,
                            "rung": rung,
                            "stream": kind,
                            "rank": m,
                            "tail": val,
                        }
                    )
    frame = pd.DataFrame(results)
    frame.to_csv(out / "spreading.csv", index=False)
    pd.DataFrame(spectra).to_csv(out / "spreading_tails.csv", index=False)
    pd.DataFrame(matched).to_csv(out / "matched.csv", index=False)
    checks = []
    base = frame[frame.view == "primary"].reset_index(drop=True)
    for name, block in frame.groupby("view"):
        v = block.reset_index(drop=True)
        nz = v[v["shift"] != 0]
        cross = np.flatnonzero(np.diff(np.sign(nz["shift"])))
        first = np.nan
        if len(cross):
            pair = nz.iloc[cross[0] : cross[0] + 2]
            f = abs(pair["shift"].iloc[0]) / abs(pair["shift"]).sum()
            first = np.exp(np.log(pair.rung) @ [1 - f, f])
        cert = base.certified != "open"
        checks.append(
            {
                "view": name,
                "rungs": len(v),
                "first_reversal_mu": first,
                "sign_matches": (np.sign(v["shift"]) == np.sign(base["shift"])).sum(),
                "order_matches": (v.order == base.order).sum(),
                "primary_certificates": cert.sum(),
                "retained": (cert & (v.certified == base.certified)).sum(),
            }
        )
    pd.DataFrame(checks).to_csv(out / "agreement.csv", index=False)


def main(root, work):
    out = work / "results" / "flights"
    out.mkdir(parents=True, exist_ok=True)
    path = (
        root
        / "raw/Transport_telemetry/opensky-historical/flightlist_20220601_20220630.csv.gz"
    )
    first, last, a, b, labels, audit = load_day(path)
    np.savez_compressed(
        work / "legs.npz",
        first=first,
        last=last,
        a=a,
        b=b,
        airports=labels.to_numpy(dtype=str),
        utc_day=DATE,
    )
    n = len(labels)
    audit["airports"] = n
    (out / "audit.json").write_text(json.dumps(audit, indent=2) + "\n")
    views = {
        key: (t, a, b)
        for key, t in [
            ("primary", first),
            ("last", last),
            ("floor300", first // 300 * 300),
        ]
    }
    features, records = [], []
    for view, (t, a, b) in views.items():
        frame = pd.DataFrame({"start": t, "a": a, "b": b})
        features.append(dict(view=view, **descriptors(frame, n, 1)))
        for width in [1800, 3600, 7200]:
            records.append(
                {
                    "unit": DATE,
                    "view": view,
                    "width": width,
                    "hist": count_hist(frame, DAY, width),
                }
            )
    pd.DataFrame(features).to_csv(out / "features.csv", index=False)
    summarize(pd.DataFrame(records), out)
    benchmark(views, n, features[0]["mu"], out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    main(args.root, args.work)
