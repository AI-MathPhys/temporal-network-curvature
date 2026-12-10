"""Loading, indexing, and shuffling Temporal Network Atlas CSR shards."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import numpy as np

from .paths import get_paths

DEFAULT_MAX_EVENTS = 400_000


def load_shard(path: str | Path, max_events: int = DEFAULT_MAX_EVENTS) -> dict[str, Any] | None:
    """Load a dyadic or higher-order Temporal Network Atlas ``.npz`` shard into CSR form.

    Works identically on both native shards and anonymized Zenodo Atlas v1.0 shards.
    Returns ``None`` if the shard contains no admissible events.
    """
    path = Path(path)
    z = np.load(path, allow_pickle=False)
    meta: dict[str, Any] = {}
    if "metadata_json" in z.files and z["metadata_json"].size:
        raw_meta = z["metadata_json"].item() if z["metadata_json"].ndim == 0 else z["metadata_json"][0]
        meta = json.loads(str(raw_meta))

    time = z["time"].astype(np.float64)
    if len(time) == 0:
        return None

    if "event_ptr" in z.files and z["event_ptr"].size:
        ptr = z["event_ptr"].astype(np.int64)
        nodes = z["event_nodes"].astype(np.int64)
        members = [nodes[ptr[i] : ptr[i + 1]] for i in range(len(ptr) - 1)]
        keep = np.array([2 <= len(np.unique(g)) <= 25 for g in members])
        time = time[: len(members)][keep]
        members = [np.unique(g) for g, k in zip(members, keep) if k]
        if len(time) == 0:
            return None
        order = np.argsort(time, kind="stable")
        time = time[order]
        members = [members[i] for i in order]
        if max_events and len(time) > max_events:
            time, members = time[:max_events], members[:max_events]
        time = time - time[0]
        ptr_out = np.r_[0, np.cumsum([len(g) for g in members])].astype(np.int64)
        flat_raw = np.concatenate(members).astype(np.int64)
        encoding = "group"
    else:
        src, dst = z["src"].astype(np.int64), z["dst"].astype(np.int64)
        keep = (src != dst) & (src >= 0) & (dst >= 0)
        time, src, dst = time[keep], src[keep], dst[keep]
        if len(time) == 0:
            return None
        order = np.argsort(time, kind="stable")
        time, src, dst = time[order], src[order], dst[order]
        if max_events and len(time) > max_events:
            time, src, dst = time[:max_events], src[:max_events], dst[:max_events]
        time = time - time[0]
        u = np.minimum(src, dst)
        v = np.maximum(src, dst)
        n_ev = len(time)
        ptr_out = np.arange(0, 2 * n_ev + 1, 2, dtype=np.int64)
        flat_raw = np.empty(2 * n_ev, dtype=np.int64)
        flat_raw[0::2] = u
        flat_raw[1::2] = v
        encoding = "dyadic"

    uniq_nodes, inv = np.unique(flat_raw, return_inverse=True)
    return {
        "time": time,
        "ptr": ptr_out,
        "flat": inv.astype(np.int64),
        "n": int(len(uniq_nodes)),
        "meta": meta,
        "encoding": encoding,
    }


def make_csr(
    times: np.ndarray,
    groups: list[tuple[int, ...]] | list[list[int]],
    n_nodes: int | None = None,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
    """Convert raw ``(times, groups)`` sequences into time-sorted 0..N-1 CSR arrays."""
    t_arr = np.asarray(times, dtype=np.float64)
    if len(t_arr) == 0:
        return (
            np.empty(0, dtype=np.float64),
            np.zeros(1, dtype=np.int64),
            np.empty(0, dtype=np.int64),
            0,
        )
    order = np.argsort(t_arr, kind="stable")
    t_arr = t_arr[order] - t_arr[order[0]]
    ordered_groups = [np.unique(np.asarray(groups[i], dtype=np.int64)) for i in order]
    keep = [i for i, g in enumerate(ordered_groups) if len(g) >= 2]
    if not keep:
        return (
            np.empty(0, dtype=np.float64),
            np.zeros(1, dtype=np.int64),
            np.empty(0, dtype=np.int64),
            0,
        )
    t_arr = t_arr[keep]
    ordered_groups = [ordered_groups[i] for i in keep]
    ptr = np.r_[0, np.cumsum([len(g) for g in ordered_groups])].astype(np.int64)
    flat_raw = np.concatenate(ordered_groups).astype(np.int64)
    uniq, inv = np.unique(flat_raw, return_inverse=True)
    n = int(n_nodes) if n_nodes is not None and n_nodes >= len(uniq) else int(len(uniq))
    return t_arr, ptr, inv.astype(np.int64), n


def compute_mu(time: np.ndarray, ptr: np.ndarray, flat: np.ndarray) -> float:
    """Mean positive node-level inter-event time ``mu`` across all incidences."""
    if len(time) < 2:
        return float("nan")
    t_inc = np.repeat(time, np.diff(ptr))
    order = np.lexsort((t_inc, flat))
    tt, oo = t_inc[order], flat[order]
    same = oo[1:] == oo[:-1]
    iets = (tt[1:] - tt[:-1])[same]
    pos = iets[iets > 0]
    return float(pos.mean()) if len(pos) else float("nan")


def timestamp_shuffle(
    time: np.ndarray,
    ptr: np.ndarray,
    flat: np.ndarray,
    seed: int = 20260918,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Randomly permute timestamps across events while preserving event multisets."""
    rng = np.random.default_rng(seed)
    perm = rng.permutation(len(time))
    t2 = time[perm]
    order = np.argsort(t2, kind="stable")
    t_shuf = t2[order]
    sizes = np.diff(ptr)[order]
    ptr_shuf = np.r_[0, np.cumsum(sizes)].astype(np.int64)
    flat_shuf = np.concatenate([flat[ptr[i] : ptr[i + 1]] for i in order]).astype(np.int64)
    return t_shuf, ptr_shuf, flat_shuf


def build_shard_index(atlas_dir: str | Path | None = None) -> dict[str, Path]:
    """Discover all ``.npz`` shards under ``atlas_dir`` keyed by ``dataset_id``."""
    base = Path(atlas_dir) if atlas_dir is not None else get_paths().atlas_dir
    index: dict[str, Path] = {}
    if not base.exists():
        return index

    idx_npz = base / "00_Catalogue_and_documentation" / "atlas_index.npz"
    if idx_npz.exists():
        z = np.load(idx_npz, allow_pickle=False)
        for did, rel in zip(z["dataset_id"], z["relative_path"]):
            p = base / str(rel).replace("\\", "/")
            if p.exists():
                index[str(did)] = p

    # Also index any shards unpacked from Zenodo multi-license ZIP bundles
    for p in base.rglob("*.npz"):
        if p.name == "atlas_index.npz":
            continue
        try:
            z = np.load(p, allow_pickle=False)
            if "metadata_json" in z.files and z["metadata_json"].size:
                raw = z["metadata_json"].item() if z["metadata_json"].ndim == 0 else z["metadata_json"][0]
                did = json.loads(str(raw)).get("dataset_id")
                if did:
                    index.setdefault(str(did), p)
        except Exception:
            continue
    return index
