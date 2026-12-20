"""Collapse archived per-peer admission ranks into marginal-capacity tables."""

import hashlib
import shutil
import tempfile
import zipfile

import pyarrow.parquet as pq

from common_rc import TMP, Path, np, pd, save, sys


def extract(zipfile_path):
    rows = []
    with zipfile.ZipFile(zipfile_path) as z:
        sums = {
            name: h
            for h, name in (
                l.split() for l in z.read("FILES.sha256").decode().splitlines()
            )
        }
        for study in [
            "capacity_48",
            "confirm_144",
            "transfer_252",
            "shared_809",
            "two_site",
        ]:

            def csv(file):
                with z.open(study + "_" + file + ".csv") as f:
                    return pd.read_csv(f)

            w = csv("workers")
            peers = csv("peers")
            path = w.iloc[:, 1].str.split("/").str[-2]
            names = path.to_numpy()[peers.worker_index.to_numpy()]
            assert (w.worker_index == np.arange(len(w))).all()
            starts = peers.start_row.to_numpy()
            assert (np.r_[0, np.cumsum(peers.event_count)[:-1]] == starts).all()
            name = study + ".parquet"
            with tempfile.TemporaryDirectory(dir=TMP) as td:
                p = Path(td) / name
                with z.open(name) as a, p.open("wb") as b:
                    shutil.copyfileobj(a, b, 4 << 20)
                with p.open("rb") as f:
                    assert hashlib.file_digest(f, "sha256").hexdigest() == sums[name]
                pf = pq.ParquetFile(p)
                offset = 0
                assert peers.event_count.sum() == pf.metadata.num_rows
                hist = np.zeros((len(starts), 32), np.int64)
                for batch in pf.iter_batches(columns=["Rank"], batch_size=1048576):
                    ranks = batch[0].to_numpy().astype(np.int64)
                    if ranks.max() >= hist.shape[1]:
                        hist = np.pad(
                            hist, ((0, 0), (0, int(ranks.max() + 1 - hist.shape[1])))
                        )
                    ii = np.flatnonzero(ranks > 0)
                    where = np.searchsorted(starts, ii + offset, side="right") - 1
                    np.add.at(hist, (where, ranks[ii]), 1)
                    offset += len(ranks)
                pf.close()
            assert np.all(hist[:, 2:] <= hist[:, 1:-1])
            for j, h in enumerate(hist):
                top = np.where(h > 0)[0]
                rows.append(
                    (
                        study,
                        names[j],
                        int(peers.peer.iloc[j]),
                        h[1 : top[-1] + 1].tolist() if len(top) else [],
                    )
                )
            print(
                study,
                len(set(names)),
                len(starts),
                int(hist.sum()),
                hist.shape,
                flush=True,
            )
    save(
        pd.DataFrame(rows, columns=["study", "run", "receiver", "marginal"]),
        "receiver_marginals.parquet",
    )


if __name__ == "__main__":
    extract(sys.argv[1])
