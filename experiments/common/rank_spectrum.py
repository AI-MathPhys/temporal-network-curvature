"""Pooled interaction-rank tail spectra across sender-partner and receiver-window units."""
from __future__ import annotations

from collections import Counter
from typing import Iterable

import numpy as np

from temporal_curvature.multiplicity import classify_dominance, rank_tail_spectrum
from .event_schema import EventRecord


def compute_dyad_rank_spectrum(
    records: Iterable[EventRecord],
    *,
    event_types: set[str] | None = None,
    directed: bool = True,
    group_by_message: bool = False,
    m_max: int = 16,
) -> tuple[np.ndarray, np.ndarray]:
    """Extract pooled interaction counts ``c_j`` and rank-tail spectrum ``L(m)``.

    Parameters
    ----------
    records : Iterable[EventRecord]
        Events for a single trial or ensemble (including failed attempts).
    event_types : set[str] | None
        Optional filter on ``EventRecord.event_type``.
    directed : bool
        If True, count ``(sender_id, receiver_id)``; if False, undirected sorted pair.
    group_by_message : bool
        If True, count ``(sender_id, receiver_id, message_id)`` units (e.g. repeated
        wireless delivery attempts for the same message).
    m_max : int
        Maximum rank threshold ``m`` in ``L(1..m_max)``.
    """
    counts: Counter[tuple[str, ...]] = Counter()
    for r in records:
        if event_types is not None and r.event_type not in event_types:
            continue
        if directed:
            key: tuple[str, ...] = (r.sender_id, r.receiver_id)
        else:
            a, b = (r.sender_id, r.receiver_id) if r.sender_id <= r.receiver_id else (r.receiver_id, r.sender_id)
            key = (a, b)
        if group_by_message:
            key = key + (r.message_id,)
        counts[key] += 1
    arr = np.fromiter(counts.values(), dtype=np.int64)
    return arr, rank_tail_spectrum(arr, m_max=m_max)


def compute_receiver_window_rank_spectrum(
    records: Iterable[EventRecord],
    window_sec: float,
    *,
    event_types: set[str] | None = None,
    m_max: int = 16,
) -> tuple[np.ndarray, np.ndarray]:
    """Extract pooled receiver-window arrival counts ``A_{r,w}`` and ``L_recv(K)``.

    Implements the exact capacity-clipping counting unit from Supplementary Section E.4 & G.2:
    ``eta_K = 1 - L_recv(K) = sum_{r,w} min(A_{r,w}, K) / sum_{r,w} A_{r,w}``.
    """
    if window_sec <= 0:
        raise ValueError("window_sec must be positive")
    counts: Counter[tuple[str, int]] = Counter()
    for r in records:
        if event_types is not None and r.event_type not in event_types:
            continue
        w = int(np.floor(r.timestamp / window_sec))
        counts[(r.receiver_id, w)] += 1
    arr = np.fromiter(counts.values(), dtype=np.int64)
    return arr, rank_tail_spectrum(arr, m_max=m_max)


def summarize_exposure_concentration(counts: np.ndarray, m_max: int = 12) -> dict[str, float | int | list[float]]:
    """Return compact concentration diagnostics for an exposure multiplicity array."""
    c = np.asarray(counts, dtype=np.int64)
    c = c[c > 0]
    if len(c) == 0:
        return {
            "n_units": 0,
            "total_exposures": 0,
            "mean_multiplicity": 0.0,
            "max_multiplicity": 0,
            "L1": 0.0,
            "L2": 0.0,
            "rank_tail": [0.0] * m_max,
        }
    L = rank_tail_spectrum(c, m_max=m_max)
    return {
        "n_units": int(len(c)),
        "total_exposures": int(c.sum()),
        "mean_multiplicity": float(c.mean()),
        "max_multiplicity": int(c.max()),
        "L1": float(L[0]),
        "L2": float(L[1]) if len(L) > 1 else 0.0,
        "rank_tail": [float(x) for x in L],
    }


__all__ = [
    "classify_dominance",
    "compute_dyad_rank_spectrum",
    "compute_receiver_window_rank_spectrum",
    "rank_tail_spectrum",
    "summarize_exposure_concentration",
]
