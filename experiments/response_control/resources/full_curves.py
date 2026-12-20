"""Lossless empirical CDFs at every change point in float64 precision.
Use with private scratch arrays produced by replay.py. Each list is sorted.
"""

import argparse
import hashlib
import numpy as np
import pandas as pd
import pyarrow as pa
import pyarrow.parquet as pq
from settings import DATA, WORK
from replay import TARGETS
from service import required


def export(path):
    index = pd.read_parquet(DATA / "service_offsets.parquet")
    expected = pd.read_csv(DATA / "service_quantiles.csv").set_index(["study", "run"])
    full = pd.read_csv(DATA / "matched_replay.csv")
    n = 0
    runs = 0
    selected = []
    schema = pa.schema(
        [
            ("study", pa.string()),
            ("run", pa.string()),
            ("critical_jobs_per_second", pa.list_(pa.float64())),
        ],
        metadata={
            b"units": b"One work unit per recorded validation offer, common per-peer server rate",
            b"model": b"140 ms after Sent, initially empty work-conserving infinite FIFO. +inf means infeasible.",
            b"credit": b"Aurelien Pelissier (2026), doi:10.5281/zenodo.25458490, derived aggregate, CC BY 4.0",
        },
    )
    with pq.ParquetWriter(
        path, schema, compression="zstd", use_dictionary=False
    ) as writer:
        for study, f in index.groupby("study", sort=False):
            mm = np.memmap(WORK / (study + ".f64"), dtype="float64", mode="r")
            assert f["count"].sum() == len(mm)
            for run, g in f.groupby("run", sort=False):
                rates = np.sort(
                    np.concatenate(
                        [mm[r.start : r.start + r.count] for r in g.itertuples()]
                    )
                )
                n += len(rates)
                runs += 1
                ref = expected.loc[study, run]
                assert len(rates) == ref["n"]
                assert np.allclose(
                    required(rates, TARGETS), [ref[f"s{int(t * 100)}"] for t in TARGETS]
                )
                table = pa.Table.from_arrays(
                    [
                        pa.array([study]),
                        pa.array([run]),
                        pa.array([rates], type=schema[2].type),
                    ],
                    schema=schema,
                )
                writer.write_table(table)
                if run in full.run.values:
                    selected.append(table)
    pq.write_table(
        pa.concat_tables(selected),
        DATA / "matched_exact.parquet",
        compression="zstd",
        use_dictionary=False,
    )
    assert runs == len(expected) == pq.ParquetFile(path).metadata.num_rows
    m = 0
    for row in pq.ParquetFile(path).iter_batches(batch_size=4):
        vector = row.column(2).values.to_numpy()
        assert not np.isnan(vector).any()
        m += len(vector)
    assert n == m
    with open(path, "rb") as f:
        print(runs, n, hashlib.file_digest(f, "sha256").hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("file")
    export(parser.parse_args().file)
