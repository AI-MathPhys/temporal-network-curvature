"""Observation coarse-graining contraction and Weibull clock scaling."""
from __future__ import annotations

import numpy as np


def log_hazard_gap(log_hazards: np.ndarray, axis: int = -1) -> np.ndarray | float:
    """Convex AM--GM log-hazard gap ``J(z) = ln(mean(exp(z))) - mean(z) >= 0``.

    Strictly convex modulo uniform additive shifts ``z -> z + c * 1``.
    """
    z = np.asarray(log_hazards, dtype=np.float64)
    z_max = np.max(z, axis=axis, keepdims=True)
    lse = np.squeeze(z_max, axis=axis) + np.log(np.mean(np.exp(z - z_max), axis=axis))
    val = lse - np.mean(z, axis=axis)
    return float(val) if np.ndim(val) == 0 else val
