"""Rank-tail multiplicity spectrum, Abel curvature identity, and threshold phase law.

Implements Theorem 1 (exact summation-by-parts decomposition), the Multiplicity
Ordering Principle (necessary-and-sufficient first-order stochastic dominance on
pooled partner-tie interaction ranks), arbitrary r-hit threshold response curves,
and joint window-and-shuffle studentized sup-t simultaneous confidence bands.
"""
from __future__ import annotations

from typing import Callable

import numpy as np
from numba import njit


def rank_tail_spectrum(counts: np.ndarray, m_max: int | None = None) -> np.ndarray:
    """Compute the normalized rank-tail spectrum ``L(m) = P(R > m)`` for ``m = 1..m_max``.

    For a pooled collection of positive partner-tie multiplicities ``c_j``,
    ``L(m) = sum_j (c_j - m)_+ / sum_j c_j``.
    """
    c = np.asarray(counts, dtype=np.int64)
    c = c[c > 0]
    total = int(c.sum())
    if total == 0:
        return np.zeros(max(1, m_max or 1), dtype=np.float64)
    cmax = int(c.max())
    if m_max is None:
        m_max = max(1, cmax)
    m_vals = np.arange(1, m_max + 1, dtype=np.int64)
    # Vectorized exact excess sum via bincount
    hist = np.bincount(c, minlength=cmax + 1).astype(np.float64)
    tail_cnt = np.cumsum(hist[::-1])[::-1]  # tail_cnt[k] = #{c_j >= k}
    out = np.zeros(m_max, dtype=np.float64)
    if cmax >= 2:
        s_tail = np.cumsum(tail_cnt[2:][::-1])[::-1]  # index 0 -> m=1: sum_{k>=2} tail_cnt[k]
        lim = min(m_max, len(s_tail))
        out[:lim] = s_tail[:lim] / float(total)
    return out


def discrete_second_difference(psi_vals: np.ndarray) -> np.ndarray:
    """Return discrete curvature ``Delta^2 Psi(m - 1) = Psi(m+1) - 2*Psi(m) + Psi(m-1)`` for ``m >= 1``."""
    v = np.asarray(psi_vals, dtype=np.float64)
    if len(v) < 3:
        return np.zeros(0, dtype=np.float64)
    return v[2:] - 2.0 * v[1:-1] + v[:-2]


def threshold_response(r: int, p: float, c_max: int) -> np.ndarray:
    """Exact r-hit Binomial response ``Psi_r(c; p) = P(Bin(c, p) >= r)`` for ``c = 0..c_max``."""
    if r < 1:
        raise ValueError("r must be >= 1")
    pmf = np.zeros(r, dtype=np.float64)
    pmf[0] = 1.0
    psi = np.zeros(c_max + 1, dtype=np.float64)
    for c in range(1, c_max + 1):
        new_pmf = np.zeros(r, dtype=np.float64)
        new_pmf[0] = pmf[0] * (1.0 - p)
        for k in range(1, r):
            new_pmf[k] = pmf[k] * (1.0 - p) + pmf[k - 1] * p
        pmf = new_pmf
        psi[c] = float(np.clip(1.0 - pmf.sum(), 0.0, 1.0))
    return psi


def build_psi_tables(r_list: list[int], p_list: list[float], c_max: int) -> dict[tuple[int, float], np.ndarray]:
    """Precompute ``Psi_r(c; p)`` lookup tables for ``(r, p)`` pairs."""
    return {(r, p): threshold_response(r, p, c_max) for r in r_list for p in p_list}


def threshold_curvature(r: int, p: float, c_max: int) -> np.ndarray:
    """Discrete curvature ``Delta^2 Psi_r(m - 1; p)`` for ``m = 1..c_max - 1``."""
    psi = threshold_response(r, p, c_max)
    return discrete_second_difference(psi)


def local_efficiency_per_contact(counts: np.ndarray, psi: Callable[[np.ndarray], np.ndarray] | np.ndarray) -> float:
    """Compute ``e_Psi = sum_j Psi(c_j) / sum_j c_j`` directly from partner multiplicities."""
    c = np.asarray(counts, dtype=np.int64)
    c = c[c > 0]
    total = float(c.sum())
    if total <= 0.0:
        return 0.0
    if callable(psi):
        vals = np.asarray(psi(c), dtype=np.float64)
    else:
        arr = np.asarray(psi, dtype=np.float64)
        vals = arr[c]
    return float(vals.sum() / total)


def abel_efficiency_difference(
    counts_x: np.ndarray,
    counts_y: np.ndarray,
    psi_vals: np.ndarray,
) -> float:
    """Compute ``e_Psi^X - e_Psi^Y = sum_{m>=1} [L_X(m) - L_Y(m)] * Delta^2 Psi(m - 1)``."""
    cx = np.asarray(counts_x, dtype=np.int64)
    cy = np.asarray(counts_y, dtype=np.int64)
    cmax = max(int(cx.max()) if len(cx) else 1, int(cy.max()) if len(cy) else 1)
    if len(psi_vals) < cmax + 2:
        raise ValueError(f"psi_vals length ({len(psi_vals)}) must be >= c_max + 2 ({cmax + 2})")
    lx = rank_tail_spectrum(cx, m_max=cmax)
    ly = rank_tail_spectrum(cy, m_max=cmax)
    d2 = discrete_second_difference(psi_vals[: cmax + 2])
    return float(np.dot(lx - ly, d2))


def classify_dominance(l_x: np.ndarray, l_y: np.ndarray, eps: float = 1e-12) -> str:
    """Classify empirical rank-tail dominance between ensembles ``X`` and ``Y``."""
    m = max(len(l_x), len(l_y))
    ax = np.zeros(m, dtype=np.float64)
    ay = np.zeros(m, dtype=np.float64)
    ax[: len(l_x)] = l_x
    ay[: len(l_y)] = l_y
    dL = ax - ay
    max_pos = float(np.max(dL))
    min_neg = float(np.min(dL))
    if min_neg >= -eps and max_pos > eps:
        return "orig_dominates_all_m"
    if max_pos <= eps and min_neg < -eps:
        return "shuf_dominates_all_m"
    if max_pos <= eps and min_neg >= -eps:
        return "identical"
    return "crossing_spectra"


@njit(cache=True)
def extract_source_dyad_counts(
    seg_t: np.ndarray,
    seg_ptr: np.ndarray,
    seg_flat: np.ndarray,
    n: int,
    deadline: float,
    source: int,
) -> np.ndarray:
    """Return array of nonzero partner contact counts ``c_j(D)`` for ``source`` over ``[0, deadline]``."""
    counts = np.zeros(n, np.int64)
    n_pos = 0
    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a, b = seg_ptr[e], seg_ptr[e + 1]
        has_s = False
        for k in range(a, b):
            if seg_flat[k] == source:
                has_s = True
                break
        if has_s:
            for k in range(a, b):
                u = seg_flat[k]
                if u != source:
                    if counts[u] == 0:
                        n_pos += 1
                    counts[u] += 1
    out = np.empty(n_pos, np.int64)
    idx = 0
    for j in range(n):
        if counts[j] > 0:
            out[idx] = counts[j]
            idx += 1
    return out
