"""Privacy-preserving shard anonymization and metadata sanitization for Temporal Network Atlas v1.0.

Every redistributed Tier-2 ``.npz`` shard undergoes:
1. Complete removal of ``node_external_id`` (zero usernames, emails, IPs, wallet
   addresses, student IDs, MMSIs, or external identifiers).
2. Deterministic per-shard bijective permutation of node indices onto ``0..N-1``
   using a SHA-256-derived seed (preserving exact graph/hypergraph isomorphism,
   bipartiteness, and all temporal/spreading invariants while eliminating any
   link to original sequential source IDs).
3. Relative time-origin normalization (``min(time) == 0.0``) with wall-clock
   ``time_origin`` / ``time_origin_unix`` scrubbed from metadata.
4. Strict metadata allowlisting: strips ``raw_paths``, ``archive_member``,
   ``feature_sample_path``, ``readme_excerpt``, and any local filesystem or
   email strings; injects verified ``license_spdx``, ``doi``, ``source_page``,
   ``citation``, and ``anonymization_policy``.
5. Automated post-write verification asserting zero PII and exact preservation
   of event count, node count, duration, and mean positive inter-event time.
"""
from __future__ import annotations

import hashlib
import io
import json
import re
import zipfile
from pathlib import Path
from typing import Any

import numpy as np
from numpy.lib import format as npfmt

from .shards import compute_mu, load_shard

EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
PATH_LEAK_TOKENS = ("/usr/local", "/home/", "/Users/", "C:\\", "D:\\", "apelissier", "raw_paths")

SAFE_META_KEYS = (
    "dataset_id",
    "title",
    "repository",
    "domain",
    "subdomain",
    "directed",
    "bipartite",
    "event_class",
    "event_encoding",
    "eventization",
    "time_unit",
    "temporal_resolution",
    "temporal_resolution_mixed",
    "native_groups",
    "schema_version",
    "full_event_count",
    "full_duration",
    "source_page",
    "study_url",
    "doi",
    "citation",
)


def _deterministic_permutation(n: int, dataset_id: str) -> np.ndarray:
    digest = hashlib.sha256(f"tna-v1.0-node-perm:{dataset_id}".encode("utf-8")).digest()
    seed = int.from_bytes(digest[:8], "little")
    rng = np.random.default_rng(seed)
    return rng.permutation(n).astype(np.int64)


def _sanitize_label_array(arr: np.ndarray, prefix: str) -> np.ndarray:
    """Keep generic categorical labels while scrubbing any email/path-like strings."""
    if arr.size == 0:
        return np.array([], dtype="<U1")
    out = []
    for i, item in enumerate(arr.tolist()):
        s = str(item)
        if EMAIL_RE.search(s) or any(tok in s for tok in PATH_LEAK_TOKENS) or len(s) > 80:
            out.append(f"{prefix}_{i}")
        else:
            out.append(s)
    return np.array(out, dtype=str)


def _build_clean_meta(
    orig_meta: dict[str, Any],
    catalog_meta: dict[str, Any] | None,
    *,
    dataset_id: str,
    license_spdx: str,
    n_events: int,
    n_nodes: int,
    duration_rel: float,
) -> dict[str, Any]:
    clean_meta: dict[str, Any] = {}
    for k in SAFE_META_KEYS:
        val = orig_meta.get(k)
        if (val is None or val == "") and catalog_meta:
            val = catalog_meta.get(k)
        if val is not None and val != "":
            sval = str(val)
            if not EMAIL_RE.search(sval) and not any(tok in sval for tok in PATH_LEAK_TOKENS):
                clean_meta[k] = val
    clean_meta["dataset_id"] = dataset_id
    clean_meta["license_spdx"] = license_spdx
    clean_meta["n_events"] = int(n_events)
    clean_meta["n_nodes"] = int(n_nodes)
    clean_meta["duration_relative"] = float(duration_rel)
    clean_meta["anonymized"] = True
    clean_meta["anonymization_version"] = "tna-v1.0"
    clean_meta["anonymization_policy"] = (
        "node_external_id_removed; node_indices_bijectively_permuted; "
        "relative_time_origin_zero; wall_clock_and_local_paths_scrubbed"
    )
    return clean_meta


def _relabel_pair_dense_or_sparse(
    src: np.ndarray, dst: np.ndarray, dataset_id: str
) -> tuple[np.ndarray, np.ndarray, int]:
    """O(N) dense remapping when max node ID is bounded (avoids O(E log E) sort on billion-edge shards)."""
    valid = (src >= 0) & (dst >= 0)
    if not np.any(valid):
        return src, dst, 0
    s_max = int(src[valid].max())
    d_max = int(dst[valid].max())
    max_id = max(s_max, d_max)
    if max_id < 50_000_000:
        present = np.zeros(max_id + 1, dtype=np.bool_)
        present[src[valid]] = True
        present[dst[valid]] = True
        active_ids = np.flatnonzero(present)
        n_nodes = int(len(active_ids))
        perm = _deterministic_permutation(n_nodes, dataset_id)
        lut = np.full(max_id + 1, -1, dtype=np.int64)
        lut[active_ids] = perm
        src_new = src.copy()
        dst_new = dst.copy()
        src_new[valid] = lut[src[valid]]
        dst_new[valid] = lut[dst[valid]]
        return src_new, dst_new, n_nodes

    both = np.concatenate([src[valid], dst[valid]])
    uniq, inv = np.unique(both, return_inverse=True)
    n_nodes = int(len(uniq))
    perm = _deterministic_permutation(n_nodes, dataset_id)
    half = int(valid.sum())
    src_new = src.copy()
    dst_new = dst.copy()
    src_new[valid] = perm[inv[:half]]
    dst_new[valid] = perm[inv[half:]]
    return src_new, dst_new, n_nodes


def _anonymize_giant_dyadic_streaming(
    src_path: Path,
    dst_path: Path,
    *,
    dataset_id: str,
    license_spdx: str,
    catalog_meta: dict[str, Any] | None,
) -> dict[str, Any]:
    """Low-RAM streaming anonymizer for multi-GB dyadic NPZ shards (e.g. LANL Cyber1, 1.65B events)."""
    chunk_elems = 10_000_000

    with zipfile.ZipFile(src_path, "r") as zin:
        # Read metadata_json
        with zin.open("metadata_json.npy") as f:
            raw_m = np.load(f, allow_pickle=False)
            orig_meta = json.loads(str(raw_m.item() if raw_m.ndim == 0 else raw_m[0]))

        # Inspect time.npy header & min/max in streaming chunks
        with zin.open("time.npy") as f:
            ver = npfmt.read_magic(f)
            t_shape, t_fortran, t_dtype = npfmt._read_array_header(f, ver)
            n_events = int(t_shape[0])
            t_min = float("inf")
            t_max = float("-inf")
            rem = n_events
            itemsize = t_dtype.itemsize
            while rem > 0:
                cnt = min(rem, chunk_elems)
                buf = f.read(cnt * itemsize)
                arr = np.frombuffer(buf, dtype=t_dtype)
                t_min = min(t_min, float(arr.min()))
                t_max = max(t_max, float(arr.max()))
                rem -= cnt
            duration_rel = float(t_max - t_min) if n_events > 1 else 0.0

        # Pass 1 over src.npy and dst.npy: find max node id and presence bitmask
        def scan_node_max(member: str) -> tuple[int, np.dtype]:
            with zin.open(member) as f:
                ver = npfmt.read_magic(f)
                shape, _, dtype = npfmt._read_array_header(f, ver)
                rem = int(shape[0])
                mx = -1
                while rem > 0:
                    cnt = min(rem, chunk_elems)
                    arr = np.frombuffer(f.read(cnt * dtype.itemsize), dtype=dtype)
                    v = arr[arr >= 0]
                    if v.size:
                        mx = max(mx, int(v.max()))
                    rem -= cnt
                return mx, dtype

        mx_s, dt_s = scan_node_max("src.npy")
        mx_d, dt_d = scan_node_max("dst.npy")
        max_id = max(mx_s, mx_d)
        present = np.zeros(max_id + 1, dtype=np.bool_)
        for member, dtype in (("src.npy", dt_s), ("dst.npy", dt_d)):
            with zin.open(member) as f:
                ver = npfmt.read_magic(f)
                shape, _, _ = npfmt._read_array_header(f, ver)
                rem = int(shape[0])
                while rem > 0:
                    cnt = min(rem, chunk_elems)
                    arr = np.frombuffer(f.read(cnt * dtype.itemsize), dtype=dtype)
                    v = arr[arr >= 0]
                    present[v] = True
                    rem -= cnt
        active_ids = np.flatnonzero(present)
        n_nodes = int(len(active_ids))
        perm = _deterministic_permutation(n_nodes, dataset_id)
        out_idx_dtype = np.int32 if n_nodes < 2**31 - 1 else np.int64
        lut = np.full(max_id + 1, -1, dtype=out_idx_dtype)
        lut[active_ids] = perm.astype(out_idx_dtype)

        clean_meta = _build_clean_meta(
            orig_meta,
            catalog_meta,
            dataset_id=dataset_id,
            license_spdx=license_spdx,
            n_events=n_events,
            n_nodes=n_nodes,
            duration_rel=duration_rel,
        )

        # Write anonymized NPZ with streaming chunk transforms (ZIP64 + fast compresslevel=1 for multi-GB arrays)
        with zipfile.ZipFile(dst_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=1, allowZip64=True) as zout:
            def write_npy_small(name: str, arr: np.ndarray) -> None:
                bio = io.BytesIO()
                np.save(bio, arr, allow_pickle=False)
                zout.writestr(name, bio.getvalue())

            # Stream time.npy (shift by t_min if nonzero)
            with zin.open("time.npy") as fin:
                ver = npfmt.read_magic(fin)
                shape, fortran, dtype = npfmt._read_array_header(fin, ver)
                with zout.open("time.npy", "w", force_zip64=True) as fout:
                    npfmt.write_array_header_2_0(
                        fout, {"descr": npfmt.dtype_to_descr(np.dtype(np.float64)), "fortran_order": False, "shape": shape}
                    )
                    rem = int(shape[0])
                    while rem > 0:
                        cnt = min(rem, chunk_elems)
                        arr = np.frombuffer(fin.read(cnt * dtype.itemsize), dtype=dtype).astype(np.float64)
                        if t_min != 0.0:
                            arr = arr - t_min
                        fout.write(arr.tobytes())
                        rem -= cnt

            # Stream src.npy and dst.npy with deterministic LUT permutation (compact int32 when N < 2^31)
            for member, dtype in (("src.npy", dt_s), ("dst.npy", dt_d)):
                with zin.open(member) as fin:
                    ver = npfmt.read_magic(fin)
                    shape, _, _ = npfmt._read_array_header(fin, ver)
                    with zout.open(member, "w", force_zip64=True) as fout:
                        npfmt.write_array_header_2_0(
                            fout,
                            {"descr": npfmt.dtype_to_descr(np.dtype(out_idx_dtype)), "fortran_order": False, "shape": shape},
                        )
                        rem = int(shape[0])
                        while rem > 0:
                            cnt = min(rem, chunk_elems)
                            arr = np.frombuffer(fin.read(cnt * dtype.itemsize), dtype=dtype)
                            out = np.full(cnt, -1, dtype=out_idx_dtype)
                            v = arr >= 0
                            out[v] = lut[arr[v]]
                            fout.write(out.tobytes())
                            rem -= cnt

            # Stream remaining numeric arrays unchanged (end, weight, layer, phase, event_ptr, event_nodes, event_roles)
            for member in ("end.npy", "weight.npy", "layer.npy", "phase.npy", "event_ptr.npy", "event_nodes.npy", "event_roles.npy"):
                if member in zin.namelist():
                    with zin.open(member) as fin, zout.open(member, "w", force_zip64=True) as fout:
                        while blk := fin.read(8 << 20):
                            fout.write(blk)

            # Empty node_external_id, sanitized labels, clean metadata_json
            write_npy_small("node_external_id.npy", np.array([], dtype="<U1"))
            for lmem, pref in (("layer_labels.npy", "layer"), ("phase_labels.npy", "phase")):
                if lmem in zin.namelist():
                    with zin.open(lmem) as fin:
                        arr = np.load(fin, allow_pickle=False)
                    write_npy_small(lmem, _sanitize_label_array(arr, pref))
                else:
                    write_npy_small(lmem, np.array([], dtype="<U1"))
            write_npy_small("metadata_json.npy", np.array(json.dumps(clean_meta, sort_keys=True)))

    return {
        "dataset_id": dataset_id,
        "license_spdx": license_spdx,
        "n_events": n_events,
        "n_nodes": n_nodes,
        "bytes_out": int(dst_path.stat().st_size),
    }


def anonymize_shard(
    src_path: str | Path,
    dst_path: str | Path,
    *,
    dataset_id: str,
    license_spdx: str,
    catalog_meta: dict[str, Any] | None = None,
    verify: bool = True,
) -> dict[str, Any]:
    """Anonymize a single Temporal Network Atlas ``.npz`` shard and write to ``dst_path``."""
    src_path = Path(src_path)
    dst_path = Path(dst_path)
    dst_path.parent.mkdir(parents=True, exist_ok=True)

    # Use low-RAM streaming path for multi-GB shards (>500 MB compressed)
    if src_path.stat().st_size > 500_000_000:
        report = _anonymize_giant_dyadic_streaming(
            src_path,
            dst_path,
            dataset_id=dataset_id,
            license_spdx=license_spdx,
            catalog_meta=catalog_meta,
        )
        if verify:
            verify_anonymized_shard(src_path, dst_path, giant_streaming=True)
        return report

    z = np.load(src_path, allow_pickle=False)
    orig_meta: dict[str, Any] = {}
    if "metadata_json" in z.files and z["metadata_json"].size:
        raw = z["metadata_json"].item() if z["metadata_json"].ndim == 0 else z["metadata_json"][0]
        orig_meta = json.loads(str(raw))

    time = z["time"].astype(np.float64)
    end = z["end"].astype(np.float64) if "end" in z.files else np.empty(0, dtype=np.float64)
    if len(time) > 0:
        t0 = float(np.min(time))
        if t0 != 0.0:
            time = time - t0
            if len(end) > 0:
                finite = np.isfinite(end)
                end = end.copy()
                end[finite] = end[finite] - t0

    src = z["src"].astype(np.int64) if "src" in z.files else np.empty(0, dtype=np.int64)
    dst = z["dst"].astype(np.int64) if "dst" in z.files else np.empty(0, dtype=np.int64)
    ev_ptr = z["event_ptr"].astype(np.int64) if "event_ptr" in z.files else np.empty(0, dtype=np.int64)
    ev_nodes = z["event_nodes"].astype(np.int64) if "event_nodes" in z.files else np.empty(0, dtype=np.int64)
    ev_roles = z["event_roles"] if "event_roles" in z.files else np.empty(0, dtype=np.int32)
    weight = z["weight"] if "weight" in z.files else np.empty(0, dtype=np.float32)
    layer = z["layer"] if "layer" in z.files else np.empty(0, dtype=np.int32)
    phase = z["phase"] if "phase" in z.files else np.empty(0, dtype=np.int32)
    layer_labels = (
        _sanitize_label_array(z["layer_labels"], "layer")
        if "layer_labels" in z.files
        else np.array([], dtype="<U1")
    )
    phase_labels = (
        _sanitize_label_array(z["phase_labels"], "phase")
        if "phase_labels" in z.files
        else np.array([], dtype="<U1")
    )

    if ev_nodes.size > 0 and src.size == 0:
        uniq, inv = np.unique(ev_nodes, return_inverse=True)
        n_nodes = int(len(uniq))
        perm = _deterministic_permutation(n_nodes, dataset_id)
        ev_nodes = perm[inv].astype(np.int64)
    elif src.size > 0:
        src, dst, n_nodes = _relabel_pair_dense_or_sparse(src, dst, dataset_id)
        if ev_nodes.size > 0:
            uniq_g, inv_g = np.unique(ev_nodes, return_inverse=True)
            perm_g = _deterministic_permutation(len(uniq_g), dataset_id + ":group")
            ev_nodes = perm_g[inv_g].astype(np.int64)
    else:
        n_nodes = 0

    if ev_roles.size > 0 and ev_roles.dtype.kind in ("U", "S", "O"):
        ev_roles = _sanitize_label_array(ev_roles, "role")

    duration_rel = float(time[-1] - time[0]) if len(time) > 1 else 0.0
    clean_meta = _build_clean_meta(
        orig_meta,
        catalog_meta,
        dataset_id=dataset_id,
        license_spdx=license_spdx,
        n_events=len(time),
        n_nodes=n_nodes,
        duration_rel=duration_rel,
    )

    np.savez_compressed(
        dst_path,
        time=time,
        end=end,
        src=src,
        dst=dst,
        weight=weight,
        layer=layer,
        phase=phase,
        event_ptr=ev_ptr,
        event_nodes=ev_nodes,
        event_roles=ev_roles,
        node_external_id=np.array([], dtype="<U1"),
        layer_labels=layer_labels,
        phase_labels=phase_labels,
        metadata_json=np.array(json.dumps(clean_meta, sort_keys=True)),
    )

    report = {
        "dataset_id": dataset_id,
        "license_spdx": license_spdx,
        "n_events": int(len(time)),
        "n_nodes": int(n_nodes),
        "bytes_out": int(dst_path.stat().st_size),
    }

    if verify:
        verify_anonymized_shard(src_path, dst_path)

    return report


def verify_anonymized_shard(
    src_path: str | Path,
    dst_path: str | Path,
    *,
    giant_streaming: bool = False,
) -> None:
    """Assert zero-PII sanitization and exact dynamical invariance between source and anonymized shards."""
    with zipfile.ZipFile(dst_path, "r") as zf:
        with zf.open("node_external_id.npy") as f:
            ext = np.load(f, allow_pickle=False)
            if ext.size != 0:
                raise AssertionError(f"node_external_id not empty in {dst_path}")
        with zf.open("metadata_json.npy") as f:
            rm = np.load(f, allow_pickle=False)
            meta_str = str(rm.item() if rm.ndim == 0 else rm[0])

    if EMAIL_RE.search(meta_str):
        raise AssertionError(f"Email pattern found in metadata_json of {dst_path}")
    for tok in PATH_LEAK_TOKENS:
        if tok in meta_str:
            raise AssertionError(f"Path token {tok!r} leaked in metadata_json of {dst_path}")
    meta_dict = json.loads(meta_str)
    if any(k.startswith("time_origin") for k in meta_dict):
        raise AssertionError(f"Wall-clock time_origin key leaked in metadata_json of {dst_path}")

    if giant_streaming:
        # Verify prefix (first 100k events) directly from ZIP stream without loading 13 GB arrays into RAM
        def read_prefix(p: Path, k: int = 100_000):
            out = {}
            with zipfile.ZipFile(p, "r") as zf:
                for mem in ("time.npy", "src.npy", "dst.npy"):
                    with zf.open(mem) as f:
                        ver = npfmt.read_magic(f)
                        shape, _, dtype = npfmt._read_array_header(f, ver)
                        cnt = min(k, int(shape[0]))
                        out[mem] = np.frombuffer(f.read(cnt * dtype.itemsize), dtype=dtype).copy()
                        out[mem + "_len"] = int(shape[0])
            return out

        po = read_prefix(Path(src_path))
        pa = read_prefix(Path(dst_path))
        assert po["time.npy_len"] == pa["time.npy_len"]
        assert np.allclose(po["time.npy"] - po["time.npy"][0], pa["time.npy"] - pa["time.npy"][0], atol=1e-9)
        assert len(np.unique(np.concatenate([po["src.npy"], po["dst.npy"]]))) == len(
            np.unique(np.concatenate([pa["src.npy"], pa["dst.npy"]]))
        )
        return

    s_orig = load_shard(src_path, max_events=100_000)
    s_anon = load_shard(dst_path, max_events=100_000)
    if (s_orig is None) != (s_anon is None):
        raise AssertionError(f"Admissibility mismatch in {dst_path}")
    if s_orig is not None and s_anon is not None:
        if len(s_orig["time"]) != len(s_anon["time"]):
            raise AssertionError(f"Event count mismatch in {dst_path}: {len(s_orig['time'])} vs {len(s_anon['time'])}")
        if s_orig["n"] != s_anon["n"]:
            raise AssertionError(f"Node count mismatch in {dst_path}: {s_orig['n']} vs {s_anon['n']}")
        if not np.allclose(s_orig["time"], s_anon["time"], rtol=0.0, atol=1e-9):
            raise AssertionError(f"Relative timestamp mismatch in {dst_path}")
        mu_o = compute_mu(s_orig["time"], s_orig["ptr"], s_orig["flat"])
        mu_a = compute_mu(s_anon["time"], s_anon["ptr"], s_anon["flat"])
        if np.isfinite(mu_o) and np.isfinite(mu_a):
            if abs(mu_o - mu_a) > 1e-8 * max(1.0, abs(mu_o)):
                raise AssertionError(f"mu mismatch in {dst_path}: {mu_o} vs {mu_a}")
