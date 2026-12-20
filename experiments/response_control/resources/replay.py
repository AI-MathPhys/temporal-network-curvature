"""Reconstruct complete critical-speed distributions from the v1.2 archive."""

import json, sys, hashlib, zipfile, shutil
import numpy as np
import pandas as pd
import pyarrow.parquet as pq
from settings import DATA, WORK, OUT
from service import spectrum, required, complete, slow

STUDIES = ["capacity_48", "confirm_144", "shared_809", "transfer_252", "two_site"]
TARGETS = np.array([0.8, 0.9, 0.95, 0.99])


def offers(source, s):
    # Peer intervals may cross row groups. Keep only positive validation ranks.
    worker = pd.read_csv(source.open(s + "_workers.csv"))
    peer = pd.read_csv(source.open(s + "_peers.csv"))
    run = worker.member.str.split("/").str[-2].to_numpy()[peer.worker_index.to_numpy()]
    path = WORK / (s + ".parquet")
    if not path.exists():
        with source.open(s + ".parquet") as a, path.open("wb") as f:
            shutil.copyfileobj(a, f, 1 << 22)
    files = {
        k: h
        for h, k in [
            line.split() for line in source.read("FILES.sha256").decode().splitlines()
        ]
    }
    with path.open("rb") as f:
        assert hashlib.file_digest(f, "sha256").hexdigest() == files[path.name]
    pf = pq.ParquetFile(path)
    assert pf.metadata.num_rows == peer.event_count.sum()
    batches = pf.iter_batches(
        batch_size=1048576, columns=["At", "Sent", "Rank", "Peer"]
    )
    arr = np.empty((0, 4), np.int64)
    j = 0
    start = 0
    for name, row in zip(run, peer.itertuples()):
        assert row.start_row == start
        start += row.event_count
        if j + row.event_count > len(arr):
            a = next(batches)
            arr = np.concatenate(
                [arr[j:], np.column_stack([c.to_numpy() for c in a.columns])]
            )
            j = 0
        a = arr[j : j + row.event_count]
        j += row.event_count
        a = a[a[:, 2] > 0]
        if len(a):
            assert np.all(a[:, 3] == row.peer)
            a = a[a[:, 0].argsort(kind="stable")]
            yield name, int(row.peer), a
    pf.close()


def run(path):
    log = []
    curve = []
    audit = []
    grid = np.geomspace(0.5, 4096, 157)
    with zipfile.ZipFile(path) as src:
        for study in STUDIES:
            order = {}
            checks = 0
            total = 0
            negative = 0
            # Preserve every threshold at float64, +inf denotes a missed deadline at arrival.
            with (WORK / (study + ".f64")).open("wb") as dst:
                for name, peer, a in offers(src, study):
                    key = dict(
                        study=study, run=name, peer=peer, start=total, count=len(a)
                    )
                    t = a[:, 0] * 1e-9
                    w = np.ones(len(t))
                    release = a[:, 1] * 1e-9
                    negative += int((t < release).sum())
                    d = release + 0.140
                    rates = spectrum(t, w, d)
                    if checks < 3:
                        assert np.allclose(slow(t, w, d), rates, rtol=1e-10)
                    if checks % 83 == 0:
                        for v in [16.125, 45.25, 125.625]:
                            assert np.array_equal(complete(t, w, v) <= d, rates <= v)
                    checks += 1
                    rates.tofile(dst)
                    total += len(a)
                    rates.sort()
                    log.append(
                        dict(
                            key,
                            negative=(t < release).sum(),
                            late=np.isinf(rates).sum(),
                        )
                    )
                    if name not in order:
                        order[name] = [[], [], [], []]
                    order[name][0].append(rates)
                    order[name][1].append(a[:, 2])
                    order[name][2].append(spectrum(t, w, d - 0.008))
                    order[name][3].append(spectrum(t, w, d + 0.008))
            for name, parts in order.items():
                rates, rank, tight, loose = [np.concatenate(h) for h in parts]
                q = required(rates, TARGETS)
                data = {f"s{int(k * 100)}": v for k, v in zip(TARGETS, q)}
                data.update(
                    n=len(rates),
                    k90=required(rank, [0.9])[0],
                    s90_tight=required(tight, [0.9])[0],
                    s90_loose=required(loose, [0.9])[0],
                    ceiling=np.isfinite(rates).mean(),
                )
                curve.append(
                    dict(
                        study=study,
                        run=name,
                        **data,
                        delivered=np.searchsorted(np.sort(rates), grid, side="right"),
                    )
                )
            print(study, len(order), total, flush=True)
            audit.append(
                dict(
                    study=study,
                    runs=len(order),
                    offers=total,
                    negative=negative,
                    receiver_streams=checks,
                )
            )
            del order
    df = pd.DataFrame(curve)
    df.to_parquet(DATA / "service_curves.parquet", compression="zstd", index=False)
    df.drop(columns="delivered").to_csv(DATA / "service_quantiles.csv", index=False)
    pd.DataFrame(log).to_parquet(
        DATA / "service_offsets.parquet", compression="zstd", index=False
    )
    pd.DataFrame(audit).to_csv(DATA / "trace_audit.csv", index=False)
    (DATA / "speed_grid.json").write_text(json.dumps(list(grid)))
    predict()


def predict():
    df = pd.read_csv(DATA / "service_quantiles.csv")
    idx = pd.read_parquet(DATA / "service_offsets.parquet")
    base = (
        pd.read_csv(OUT / "uncapped_arrivals.csv")
        .query("study=='shared_809' and primary")
        .merge(df, on=["study", "run"])
    )
    assert len(base) == 70
    mm = np.memmap(WORK / "shared_809.f64", mode="r", dtype="float64")
    rows = []
    for row in base.itertuples():
        train = base[base.block != row.block]
        same = train[train.schedule == row.schedule]

        def fetch(ids):
            g = idx[(idx.study == "shared_809") & idx.run.isin(ids)]
            return np.concatenate(
                [mm[v.start : v.start + v.count] for v in g.itertuples()]
            )

        test = fetch([row.run])
        other = fetch(same.run)
        # A rank-only model is given independent-window capacity on the training records.
        # Fit its speed mapping across the other blocks, without using schedule names.
        rank = same.k90.median()
        pred = train[train.k90 == rank].s90.median()
        if not np.isfinite(pred):
            pred = train.s90.median()
        for method, v in [
            ("rank", pred),
            ("service", required(other, [0.9])[0]),
            ("median", same.s90.median()),
            ("conservative", same.s90.max()),
        ]:
            rows.append(
                dict(
                    run=row.run,
                    schedule=row.schedule,
                    block=row.block,
                    method=method,
                    true_speed=row.s90,
                    predicted=v,
                    attained=(test <= v).mean(),
                    absolute_error=abs(v - row.s90),
                    relative_error=abs(v / row.s90 - 1),
                )
            )
    pd.DataFrame(rows).to_csv(DATA / "prediction.csv", index=False)
    base.to_csv(DATA / "matched_replay.csv", index=False)


if __name__ == "__main__":
    run(sys.argv[1])
