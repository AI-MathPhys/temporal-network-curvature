"""Link the original 354-record horizon grid to privately reconstructed NPZ inputs."""

import argparse
import gc
import shutil
import tempfile
import traceback
import zipfile

import pyarrow as pa
from common_rc import (
    OUT,
    TMP,
    Path,
    json,
    np,
    pd,
    save,
)  # Registers paths for the original Atlas modules.
from atlas_contiguous import load_fast_contiguous_csr
from atlas_io import compute_mu


def materialize(record, path, packed):
    k = record.dataset_id
    with tempfile.TemporaryDirectory(dir=TMP) as at:
        f = Path(at) / "s.npz"
        if path.suffix == ".zip":
            with (
                zipfile.ZipFile(path) as z,
                z.open(record.member) as a,
                f.open("wb") as b,
            ):
                shutil.copyfileobj(a, b, 2**20)
        elif path.suffix == ".zst":
            with pa.input_stream(str(path), compression="zstd") as a, f.open("wb") as b:
                shutil.copyfileobj(a, b, 2**22)
        else:
            f = path
        if k == "konect:ca-cit-hepph" and f.stat().st_size > 200_000_000:
            packed_source = Path(at) / "compressed.npz"
            with np.load(f, allow_pickle=False) as src:
                np.savez_compressed(packed_source, **{key: src[key] for key in src})
            f = packed_source
        x = load_fast_contiguous_csr(f, 150000)
        if x is None:
            raise ValueError("Atlas loader rejected this source")
        t, ptr, flat = x["time"], x["ptr"], x["flat"]
        with np.load(f, allow_pickle=False) as data:
            metadata = json.loads(str(data["metadata_json"])) if "metadata_json" in data else {}
        revised = metadata.get("atlas_clock_revision") == "1.3.0"
        if revised and (metadata["dataset_id"] != k or metadata["time_unit"] != "seconds"):
            raise ValueError("Inconsistent corrected clock")
        removed = upstream = 0
        if k == "rescan:mangal-repository" and revised:
            assert len(t) == 131462 and metadata["undated_excluded"] == 14146
            upstream = 14141  # undated non-self events in the historical reference
        if k == "rescan:mangal-repository" and not revised:
            # The original drop-self step removes 386 events including five missing dates.
            assert (
                len(t) == 145603
                and (t == t[0]).sum() == 14141
                and np.all(np.diff(ptr) == 2)
            )
            removed = 14141
            t = t[removed:]
            flat = flat[ptr[removed] :]
            ptr = ptr[removed:] - ptr[removed]
            flat = np.unique(flat, return_inverse=True)[1]
        t = (t - t[0]) * (1 if revised else record.seconds_factor)
        mu = compute_mu(t, ptr, flat)
        assert np.all(t[1:] >= t[:-1]) and np.isfinite(mu) and mu > 0
        n = int(flat.max()) + 1
        np.savez(packed, time=t, ptr=ptr, flat=flat, n=n, mu=mu)
        return dict(
            events=len(t),
            nodes=n,
            mu=float(mu),
            span_over_mu=float(np.ptp(t) / mu),
            max_members=int(np.diff(ptr).max()),
            removed=removed,
            excluded_upstream=upstream,
        )


def run(manifest, paths):
    base = TMP / "blocks"
    base.mkdir(exist_ok=True)
    df = pd.read_csv(manifest, keep_default_na=False)
    locations = json.loads(Path(paths).read_text(encoding="utf8"))
    failed = []
    for row in df.itertuples():
        s = base / f"{row.id}.json"
        packed = s.with_suffix(".npz")
        if s.exists() and packed.exists():
            continue
        try:
            p = Path(locations[row.dataset_id])
            stats = materialize(row, p, packed)
            stats["source_match"] = bool(
                not row.ref_events
                or int(row.ref_events) in (
                    stats["events"] + stats["removed"],
                    stats["events"] + stats["removed"] + stats["excluded_upstream"],
                )
            )
            stats.update(id=row.id, dataset_id=row.dataset_id)
            s.write_text(json.dumps(stats))
            print(
                row.id,
                stats["events"],
                stats["max_members"],
                stats["source_match"],
                flush=True,
            )
        except Exception:
            failed.append(row.id)
            print(
                "FAILED",
                row.id,
                row.dataset_id,
                traceback.format_exc()[-370:],
                flush=True,
            )
        gc.collect()
    if failed:
        raise RuntimeError(f"Missing input blocks {failed}")
    save(
        [json.loads((base / f"{i}.json").read_text()) for i in df.id], "block_audit.csv"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "paths", help="private JSON object with one file path per dataset_id"
    )
    run(OUT / "sources.csv", parser.parse_args().paths)
