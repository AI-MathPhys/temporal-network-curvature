"""Self-contained I/O utilities for Temporal Network Atlas v1.0 CSR `.npz` shards.

Works directly on both anonymized Zenodo Atlas v1.0 shards and user-constructed
`.npz` shards following the Atlas CSR schema. Zero external repository dependencies.
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import numpy as np

DEFAULT_MAX_EVENTS = 400_000


def load_atlas_shard(path: str | Path, max_events: int = DEFAULT_MAX_EVENTS) -> dict[str, Any] | None:
    """Load an anonymized or native Temporal Network Atlas ``.npz`` shard into CSR arrays.

    Returns a dictionary with keys:
      ``time`` (float64[E]), ``ptr`` (int64[E+1]), ``flat`` (int64[I]),
      ``n`` (int), ``meta`` (dict), ``encoding`` ("dyadic" | "group").
    Returns ``None`` if the shard has no admissible events.
    """
    path = Path(path)
    z = np.load(path, allow_pickle=False)
    meta: dict[str, Any] = {}
    if "metadata_json" in z.files and z["metadata_json"].size:
        raw = z["metadata_json"].item() if z["metadata_json"].ndim == 0 else z["metadata_json"][0]
        meta = json.loads(str(raw))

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

    uniq, inv = np.unique(flat_raw, return_inverse=True)
    return {
        "time": time,
        "ptr": ptr_out,
        "flat": inv.astype(np.int64),
        "n": int(len(uniq)),
        "meta": meta,
        "encoding": encoding,
        "dataset_id": str(meta.get("dataset_id", path.stem)),
    }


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
    """Randomly permute event timestamps while preserving event multisets."""
    rng = np.random.default_rng(seed)
    perm = rng.permutation(len(time))
    t2 = time[perm]
    order = np.argsort(t2, kind="stable")
    t_shuf = t2[order]
    sizes = np.diff(ptr)[order]
    ptr_shuf = np.r_[0, np.cumsum(sizes)].astype(np.int64)
    flat_shuf = np.concatenate([flat[ptr[i] : ptr[i + 1]] for i in order]).astype(np.int64)
    return t_shuf, ptr_shuf, flat_shuf


def discover_shards(path: str | Path) -> list[Path]:
    """Return a sorted list of ``.npz`` shard paths from a single file or directory tree."""
    p = Path(path)
    if p.is_file() and p.suffix == ".npz":
        return [p]
    return sorted(f for f in p.rglob("*.npz") if f.name != "atlas_index.npz")
