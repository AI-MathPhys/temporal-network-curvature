"""Paired inference, interaction contrasts, and calibration diagnostics.

Treats independent experimental runs (hardware reservations, robot trials, or
distributed deployments) as the primary replication units.
"""
from __future__ import annotations

from typing import Sequence

import numpy as np
from scipy import stats


def paired_bootstrap_ci(
    x: Sequence[float],
    y: Sequence[float],
    *,
    n_boot: int = 5000,
    alpha: float = 0.05,
    seed: int = 2026,
) -> dict[str, float]:
    """Paired mean difference ``E[x - y]`` with percentile bootstrap confidence interval."""
    ax = np.asarray(x, dtype=np.float64)
    ay = np.asarray(y, dtype=np.float64)
    if ax.shape != ay.shape or ax.size == 0:
        raise ValueError("x and y must be non-empty arrays of identical shape")
    diff = ax - ay
    rng = np.random.default_rng(seed)
    n = diff.size
    idx = rng.integers(0, n, size=(n_boot, n))
    boot_means = diff[idx].mean(axis=1)
    lo = float(np.quantile(boot_means, alpha / 2.0))
    hi = float(np.quantile(boot_means, 1.0 - alpha / 2.0))
    return {
        "n_pairs": int(n),
        "mean_x": float(ax.mean()),
        "mean_y": float(ay.mean()),
        "mean_diff": float(diff.mean()),
        "median_diff": float(np.median(diff)),
        "sd_diff": float(diff.std(ddof=1)) if n > 1 else 0.0,
        "ci_low": lo,
        "ci_high": hi,
    }


def paired_wilcoxon_summary(
    x: Sequence[float],
    y: Sequence[float],
    *,
    n_boot: int = 5000,
    seed: int = 2026,
) -> dict[str, float]:
    """Combine paired bootstrap CI with two-sided Wilcoxon signed-rank and paired t tests."""
    res = paired_bootstrap_ci(x, y, n_boot=n_boot, seed=seed)
    diff = np.asarray(x, dtype=np.float64) - np.asarray(y, dtype=np.float64)
    if np.allclose(diff, 0.0):
        w_stat, w_p = 0.0, 1.0
        t_stat, t_p = 0.0, 1.0
    else:
        try:
            w = stats.wilcoxon(diff, alternative="two-sided", zero_method="wilcox")
            w_stat, w_p = float(w.statistic), float(w.pvalue)
        except Exception:
            w_stat, w_p = float("nan"), 1.0
        t = stats.ttest_1samp(diff, 0.0)
        t_stat, t_p = float(t.statistic), float(t.pvalue)
    res.update({
        "wilcoxon_stat": w_stat,
        "wilcoxon_p": w_p,
        "t_stat": t_stat,
        "t_p": t_p,
        "frac_positive": float(np.mean(diff > 0)),
    })
    return res


def interaction_contrast_test(
    a_rot: Sequence[float],
    a_pers: Sequence[float],
    b_rot: Sequence[float],
    b_pers: Sequence[float],
    *,
    n_boot: int = 10000,
    n_perm: int = 10000,
    seed: int = 2026,
) -> dict[str, float]:
    """Test 2x2 interaction ``(mean(A_rot) - mean(A_pers)) - (mean(B_rot) - mean(B_pers))``.

    Used in Robotarium to test whether encounter organization (rotating vs. persistent)
    has opposite-sign or statistically distinct effects on Task A (single-cue) vs.
    Task B (uncertain Gaussian accumulation).
    """
    ar = np.asarray(a_rot, dtype=np.float64)
    ap = np.asarray(a_pers, dtype=np.float64)
    br = np.asarray(b_rot, dtype=np.float64)
    bp = np.asarray(b_pers, dtype=np.float64)

    delta_a = float(ar.mean() - ap.mean())
    delta_b = float(br.mean() - bp.mean())
    interaction = delta_a - delta_b

    rng = np.random.default_rng(seed)
    boot_int = np.empty(n_boot, dtype=np.float64)
    for i in range(n_boot):
        ba = ar[rng.integers(0, len(ar), len(ar))].mean() - ap[rng.integers(0, len(ap), len(ap))].mean()
        bb = br[rng.integers(0, len(br), len(br))].mean() - bp[rng.integers(0, len(bp), len(bp))].mean()
        boot_int[i] = ba - bb

    # Permutation test under the null of equal organization effect across tasks:
    # permute condition labels within Task A and Task B independently
    pool_a = np.concatenate([ar, ap])
    pool_b = np.concatenate([br, bp])
    na, nb = len(ar), len(br)
    exceed = 0
    for _ in range(n_perm):
        pa = rng.permutation(pool_a)
        pb = rng.permutation(pool_b)
        da = pa[:na].mean() - pa[na:].mean()
        db = pb[:nb].mean() - pb[nb:].mean()
        if abs(da - db) >= abs(interaction) - 1e-12:
            exceed += 1
    perm_p = float((exceed + 1) / (n_perm + 1))

    # Welch SE for parametric interaction z/t approximation
    var_int = (
        ar.var(ddof=1) / len(ar)
        + ap.var(ddof=1) / len(ap)
        + br.var(ddof=1) / len(br)
        + bp.var(ddof=1) / len(bp)
    )
    se = float(np.sqrt(max(var_int, 1e-18)))
    z = float(interaction / se)
    z_p = float(2.0 * (1.0 - stats.norm.cdf(abs(z))))

    return {
        "delta_task_a_rot_minus_pers": delta_a,
        "delta_task_b_rot_minus_pers": delta_b,
        "interaction_a_minus_b": interaction,
        "se_interaction": se,
        "z_stat": z,
        "z_p": z_p,
        "perm_p": perm_p,
        "ci_low": float(np.quantile(boot_int, 0.025)),
        "ci_high": float(np.quantile(boot_int, 0.975)),
    }


def calibration_diagnostics(
    predicted: Sequence[float],
    observed: Sequence[float],
) -> dict[str, float]:
    """Compute MAE, RMSE, Pearson r, calibration slope/intercept, and pairwise sign accuracy."""
    p = np.asarray(predicted, dtype=np.float64)
    o = np.asarray(observed, dtype=np.float64)
    if p.shape != o.shape or p.size < 2:
        return {"n": int(p.size), "mae": float("nan"), "rmse": float("nan"), "r": float("nan"), "slope": float("nan"), "intercept": float("nan"), "sign_accuracy": float("nan")}
    err = o - p
    mae = float(np.mean(np.abs(err)))
    rmse = float(np.sqrt(np.mean(err ** 2)))
    if np.std(p) < 1e-12 or np.std(o) < 1e-12:
        r, slope, intercept = float("nan"), float("nan"), float("nan")
    else:
        lr = stats.linregress(p, o)
        r, slope, intercept = float(lr.rvalue), float(lr.slope), float(lr.intercept)
    # Pairwise sign accuracy for choosing the better intervention
    n_pairs = 0
    n_correct = 0
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            dp = p[i] - p[j]
            do = o[i] - o[j]
            if abs(dp) > 1e-9 and abs(do) > 1e-9:
                n_pairs += 1
                if (dp > 0 and do > 0) or (dp < 0 and do < 0):
                    n_correct += 1
    sign_acc = float(n_correct / n_pairs) if n_pairs else float("nan")
    return {
        "n": int(len(p)),
        "mae": mae,
        "rmse": rmse,
        "r": r,
        "slope": slope,
        "intercept": intercept,
        "sign_accuracy": sign_acc,
        "n_sign_pairs": int(n_pairs),
    }
