"""E1. Window manifest, exact integer spectra and local response panels."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from time import perf_counter

from candidate_interventions import counts_by_probe, proposals, windows
from common_rc import BUDGET, GRID, OUT, TMP, block, json, np, pd, save
from simulation.local_response import DNAMES, NAMES, distinct, features, kernels

cols = ["burst", "entropy", "variance", "diversity", "recurrence"]


def measures(w, b):
    native = None
    for name, t, u, v, changed, editable in proposals(w, b):
        if not changed and native is not None:
            yield dict(native, action=name)
            continue
        counts = counts_by_probe(u, v, w.probes)
        c, h = np.unique(np.concatenate(counts), return_counts=True)
        mass = int(c @ h)
        y = kernels(c) @ h
        z = sum(distinct(a) for a in counts)
        assert mass > 0 and np.isfinite(y).all() and abs(y[-1] - mass) < 1e-7
        row = dict(
            action=name,
            edits=changed,
            editable=editable,
            volume=mass,
            ranks=c,
            ties=h,
            **dict(zip(cols, features(t, u, v, w.probes, counts))),
            **dict(zip(NAMES, y)),
            **dict(zip(DNAMES, z)),
        )
        if native is None:
            native = row
        assert mass == native["volume"]
        yield row


def one(row):
    i = row.id
    start = perf_counter()
    out = TMP / "local"
    out.mkdir(exist_ok=True)
    data = block(i)
    results = []
    log = []
    for d in GRID:
        meta = dict(id=i, d=d)
        if row.role == "primary" and str(d) not in row.horizons.split("|"):
            log.append(dict(meta, n=0, reason="outside_frozen_grid"))
            continue
        ws, bad = windows(data, i, d)
        log.append(
            dict(
                meta,
                n=len(ws),
                reason=json.dumps(bad, sort_keys=True),
                test=len(ws) >= 3,
            )
        )
        for j, w in enumerate(ws):
            for b in BUDGET:
                for r in measures(w, b):
                    results.append(
                        dict(
                            meta,
                            window=j,
                            draw=w.key[-1],
                            pairs=len(w.t),
                            budget=b,
                            **r,
                        )
                    )
    pd.DataFrame(results).to_parquet(
        out / f"{i}.parquet", index=False, compression="zstd"
    )
    pd.DataFrame(log).to_csv(out / f"{i}.csv", index=False)
    return i, len(results), round(perf_counter() - start, 2)


def merge(rows):
    out = TMP / "local"
    save(pd.concat([pd.read_csv(out / f"{r.id}.csv") for r in rows]), "eligibility.csv")
    df = pd.concat(
        [pd.read_parquet(out / f"{r.id}.parquet") for r in rows], ignore_index=True
    )
    k = ["id", "d", "window", "budget", "action"]
    save(
        df[k + ["draw", "pairs", "edits", "editable", "volume", "ranks", "ties"]],
        "candidate_spectra.parquet",
    )
    save(df.drop(columns=["ranks", "ties"]), "local_response_results.parquet")
    save(
        df.groupby(["id", "d", "budget", "action"], sort=False)
        .agg(
            windows=("window", "size"),
            changed_windows=("edits", lambda x: (x > 0).sum()),
            changed_slots=("edits", "sum"),
            slots=("editable", "sum"),
            exposures=("volume", "sum"),
        )
        .reset_index(),
        "intervention_constraints.csv",
    )
    print("windows, actions", len(df) // 36, len(df))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=5)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--pilot", action="store_true")
    args = parser.parse_args()
    rows = list(
        pd.read_csv(OUT / "sources.csv", keep_default_na=False).itertuples(
            index=False, name="Source"
        )
    )
    todo = [
        r for r in rows if not args.resume or not (TMP / f"local/{r.id}.csv").exists()
    ]
    from types import SimpleNamespace

    with ProcessPoolExecutor(args.workers) as pool:
        for stats in pool.map(
            one,
            [
                SimpleNamespace(**r._asdict())
                for r in (todo[:3] if args.pilot else todo)
            ],
        ):
            print(*stats, flush=True)
    if not args.pilot:
        merge(rows)
