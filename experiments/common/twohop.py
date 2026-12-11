"""Causal two-hop reachability and CSR conversion for unified EventRecord streams."""
from __future__ import annotations

from typing import Iterable

import numpy as np

from temporal_curvature.twohop import exact_twohop_with_certified_ub
from .event_schema import EventRecord


def event_stream_to_csr(
    records: Iterable[EventRecord],
    *,
    event_types: set[str] | None = None,
    only_success: bool = False,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, dict[str, int]]:
    """Convert calibrated ``EventRecord`` sequence into sorted CSR arrays for ``temporal_curvature.twohop``."""
    filtered = [
        r for r in records
        if (event_types is None or r.event_type in event_types)
        and (not only_success or r.success)
    ]
    filtered.sort(key=lambda r: r.timestamp)
    nodes = sorted({r.sender_id for r in filtered} | {r.receiver_id for r in filtered})
    node_map = {u: idx for idx, u in enumerate(nodes)}
    m = len(filtered)
    seg_t = np.empty(m, dtype=np.float64)
    seg_ptr = np.arange(0, 2 * m + 1, 2, dtype=np.int64)
    seg_flat = np.empty(2 * m, dtype=np.int64)
    for idx, r in enumerate(filtered):
        seg_t[idx] = r.timestamp
        seg_flat[2 * idx] = node_map[r.sender_id]
        seg_flat[2 * idx + 1] = node_map[r.receiver_id]
    return seg_t, seg_ptr, seg_flat, node_map


def compute_event_stream_twohop(
    records: Iterable[EventRecord],
    *,
    deadline: float,
    p: float,
    sources: list[str] | None = None,
    event_types: set[str] | None = None,
) -> dict[str, float]:
    """Evaluate mean exact two-hop reachability and certified upper bound across sources."""
    seg_t, seg_ptr, seg_flat, node_map = event_stream_to_csr(records, event_types=event_types)
    n = len(node_map)
    if n == 0 or len(seg_t) == 0:
        return {"mean_n2": 0.0, "mean_n_ub": 0.0, "n_nodes": 0, "n_events": 0}
    src_ids = [node_map[s] for s in sources if s in node_map] if sources else list(range(n))
    n2_vals = []
    ub_vals = []
    for s in src_ids:
        n2, n_ub, _, _ = exact_twohop_with_certified_ub(seg_t, seg_ptr, seg_flat, n, float(deadline), int(s), float(p))
        n2_vals.append(float(n2))
        ub_vals.append(float(n_ub))
    return {
        "mean_n2": float(np.mean(n2_vals)) if n2_vals else 0.0,
        "mean_n_ub": float(np.mean(ub_vals)) if ub_vals else 0.0,
        "n_nodes": int(n),
        "n_events": int(len(seg_t)),
    }
