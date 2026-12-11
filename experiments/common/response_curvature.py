"""Response-curvature functionals and exact Abel predictions across platforms.

Supports:
1. Single-hit diminishing returns (wireless delivery & Robotarium Task A):
   Psi_1(c; p) = 1 - (1 - p)^c, with Delta^2 Psi_1 <= 0 (globally concave).
2. Hard capacity clipping (GossipSub validation cap K):
   Psi_K(c) = min(c, K), yielding eta_K = 1 - L_recv(K).
3. Uncertain-evidence Gaussian localization (Robotarium Task B):
   Psi_B(c; sigma, r_tol, c_min) = P(||x_hat_c - x*||_2 <= r_tol and c >= c_min),
   which exhibits an initial convex (reinforcing) regime before saturating.
"""
from __future__ import annotations

import math
import numpy as np

from temporal_curvature.multiplicity import (
    abel_efficiency_difference,
    discrete_second_difference,
    local_efficiency_per_contact,
    rank_tail_spectrum,
    threshold_response,
)


def single_hit_response(p: float, c_max: int) -> np.ndarray:
    """Exact single-hit concave response ``Psi_1(c; p) = 1 - (1 - p)^c`` for ``c = 0..c_max``."""
    return threshold_response(r=1, p=p, c_max=c_max)


def marginal_delivery_benefit(p_link: float, attempts: int) -> float:
    """Marginal delivery gain ``Delta_j(c) = P_ij * (1 - P_ij)^c`` under independent attempts."""
    if not (0.0 <= p_link <= 1.0):
        raise ValueError(f"p_link must be in [0, 1], got {p_link}")
    if attempts < 0:
        raise ValueError(f"attempts must be >= 0, got {attempts}")
    return float(p_link * ((1.0 - p_link) ** attempts))


def capacity_clipping_response(capacity_k: int, c_max: int) -> np.ndarray:
    """Exact receiver capacity-clipping response ``Psi_K(c) = min(c, K)`` for ``c = 0..c_max``."""
    c = np.arange(0, c_max + 1, dtype=np.float64)
    if capacity_k <= 0:
        return c
    return np.minimum(c, float(capacity_k))


def predict_capacity_admission(counts: np.ndarray, capacity_k: int) -> float:
    """Exact clipped admission rate ``eta_K = 1 - L_recv(K)`` for receiver-window counts."""
    c = np.asarray(counts, dtype=np.int64)
    c = c[c > 0]
    total = int(c.sum())
    if total == 0:
        return 1.0
    if capacity_k <= 0:
        return 1.0
    L = rank_tail_spectrum(c, m_max=max(capacity_k, 1))
    return float(1.0 - L[capacity_k - 1])


def empirical_gaussian_localization_response(
    c_max: int,
    *,
    sigma: float = 0.55,
    radius_tol: float = 0.25,
    min_confidence_obs: int = 2,
) -> np.ndarray:
    """Exact 2D Gaussian coordinate-averaging acquisition probability ``Psi_B(c)``.

    Under ``z_k = x* + eps_k``, ``eps_k ~ N(0, sigma^2 I_2)``, the sample mean
    ``x_hat_c = (1/c) sum_{k=1}^c z_k`` has isotropic covariance ``(sigma^2 / c) I_2``.
    Hence ``||x_hat_c - x*||_2^2 / (sigma^2 / c) ~ chi^2_2 = Exp(rate=1/2)``, so
    ``P(||x_hat_c - x*||_2 <= r_tol) = 1 - exp(-c * r_tol^2 / (2 * sigma^2))``.
    When navigation triggers only once confidence exceeds the threshold (requiring
    ``c >= min_confidence_obs``, e.g. posterior std ``sigma / sqrt(c) <= sigma_thresh``),
    ``Psi_B(c) = 0`` for ``c < min_confidence_obs``, creating a genuine convex
    reinforcement regime at small ``c`` followed by saturation at large ``c``.
    """
    psi = np.zeros(c_max + 1, dtype=np.float64)
    if sigma <= 0:
        psi[min_confidence_obs:] = 1.0
        return psi
    for c in range(max(1, min_confidence_obs), c_max + 1):
        psi[c] = 1.0 - math.exp(-c * (radius_tol ** 2) / (2.0 * sigma ** 2))
    return psi


def predict_abel_delta(
    counts_x: np.ndarray,
    counts_y: np.ndarray,
    psi_vals: np.ndarray,
) -> dict[str, float]:
    """Compute direct efficiency contrast and exact Abel curvature identity check."""
    cx = np.asarray(counts_x, dtype=np.int64)
    cy = np.asarray(counts_y, dtype=np.int64)
    e_x = local_efficiency_per_contact(cx, psi_vals)
    e_y = local_efficiency_per_contact(cy, psi_vals)
    direct = e_x - e_y
    abel = abel_efficiency_difference(cx, cy, psi_vals)
    return {
        "e_x": float(e_x),
        "e_y": float(e_y),
        "direct_delta": float(direct),
        "abel_delta": float(abel),
        "identity_abs_error": float(abs(direct - abel)),
    }


def summarize_response_curvature(psi_vals: np.ndarray) -> dict[str, object]:
    """Characterize sign structure of ``Delta^2 Psi(m - 1)`` (concave, convex, or S-shaped)."""
    d2 = discrete_second_difference(psi_vals)
    tol = 1e-12
    has_pos = bool(np.any(d2 > tol))
    has_neg = bool(np.any(d2 < -tol))
    if has_neg and not has_pos:
        regime = "globally_concave"
    elif has_pos and not has_neg:
        regime = "globally_convex"
    elif has_pos and has_neg:
        regime = "s_shaped_mixed_curvature"
    else:
        regime = "linear"
    return {
        "regime": regime,
        "delta2_values": [float(x) for x in d2],
        "max_positive_curvature": float(np.max(d2)) if len(d2) else 0.0,
        "min_negative_curvature": float(np.min(d2)) if len(d2) else 0.0,
        "inflection_m": [int(i + 1) for i in range(len(d2) - 1) if d2[i] > tol and d2[i + 1] < -tol],
    }
