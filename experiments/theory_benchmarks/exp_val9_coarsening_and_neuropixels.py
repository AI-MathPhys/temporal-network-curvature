#!/usr/bin/env python3
"""Final Validation Task 9: Confirmatory Audits of Corrected Degree-k Coarsening & Neuropixels.

Part 9A — Atlas Coarsening Confirmatory Audit (exact degree-k homogeneous):
  1. Paired native-to-coarse contraction tests + canonical-family bootstrap 95% CIs
     on all 81 multi-scale canonical families and positive-native subsets (S_0 > 0, S_0 > 0.05).
  2. Continuous regression of coarsening contraction against Weibull clock shape kappa,
     both univariate and confounder-adjusted OLS controlling for log10(N), mean order,
     canonical domain, and (in a secondary specification) native contrast S_0, with HC3 SEs.
  3. Family-held-out 5-fold CV comparing four competing coarsening curves on both all
     eligible families and positive-native subsets:
       - Rational:              g(x) = [1 + (x / tau_r)^beta]^(-1)
       - Exponential:           g(x) = exp(-x / tau_e)
       - Stretched-exponential: g(x) = exp(-(x / tau_s)^gamma)
       - Nonparametric monotone isotonic regression on log10(x)

Part 9B — IBL Brainwide Map Neuropixels Confirmatory Audit (exact degree-k):
  1. Full 8-bin profile (2, 5, 10, 20, 50, 100, 200, 500 ms) across all 20 valid sessions
     mapped to exact OpenAlyx mouse subject IDs (animal-clustered inference!) comparing:
       - real                     : observed spike trains
       - surrogate_A_isi          : stationary ISI shuffle
       - surrogate_B_rate         : rate-preserving operational-time ISI shuffle
       - surrogate_C_inhom_poisson: independent inhomogeneous Poisson (matched slow rate, no refractoriness)
       - surrogate_C_rate_renewal : independent inhomogeneous Weibull/Gamma renewal (matched rate + kappa)
  2. Multiplicity correction across all 8 bins: Holm-Bonferroni adjusted p-values AND
     simultaneous 95% max-t studentized animal-cluster bootstrap confidence bands.
  3. Bin-origin phase-shift sensitivity (offsets 0, 0.25w, 0.50w, 0.75w across all 8 bins).
  4. Candidate-group definition sensitivity (baseline cliques CANDCAP=4000, CANDCAP=1000,
     and dyads-only k=2 without clique lifting).

Outputs:
    data/val9_coarsening_confirmatory.json
    data/val9_neuropixels_confirmatory_curves.csv
    data/val9_neuropixels_confirmatory.json
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import glob
import hashlib
import json
import math
import multiprocessing as mp
import sys
import time
from pathlib import Path
from typing import Any

import networkx as nx
import numpy as np
import pandas as pd
from scipy import sparse, stats
from scipy.optimize import curve_fit, minimize
from scipy.special import logsumexp
from sklearn.isotonic import IsotonicRegression
from sklearn.model_selection import KFold

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from exp_atlas_reconcile_stage2b_propensity_rg_neural import (  # noqa: E402
    MIN_INTERVALS,
    NEURAL_BINS_MS,
    NEURAL_N_UNITS,
    NEURAL_SEED,
    NEURAL_WINDOW_S,
    REL,
    _crossover_ms,
    _isi_shuffle,
    _rate_preserving_shuffle,
    piecewise_hazard_norm,
    piecewise_index,
)

SEED = 20261211


# =============================================================================
# PART 9A: ATLAS COARSENING CONFIRMATORY AUDIT
# =============================================================================
def _boot_median_mean_ci(arr: np.ndarray, n_boot: int = 2000, seed: int = SEED) -> dict[str, float]:
    a = np.asarray(arr, dtype=float)
    a = a[np.isfinite(a)]
    if len(a) == 0:
        return {"n": 0, "mean": float("nan"), "median": float("nan")}
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, len(a), size=(n_boot, len(a)))
    samp = a[idx]
    meds = np.median(samp, axis=1)
    means = np.mean(samp, axis=1)
    return {
        "n": int(len(a)),
        "mean": float(np.mean(a)),
        "mean_ci95_lo": float(np.quantile(means, 0.025)),
        "mean_ci95_hi": float(np.quantile(means, 0.975)),
        "median": float(np.median(a)),
        "median_ci95_lo": float(np.quantile(meds, 0.025)),
        "median_ci95_hi": float(np.quantile(meds, 0.975)),
    }


def _ols_hc3(X: np.ndarray, y: np.ndarray, names: list[str]) -> dict[str, Any]:
    """OLS with HC3 heteroskedasticity-robust standard errors."""
    n, p = X.shape
    beta, _, rank, _ = np.linalg.lstsq(X, y, rcond=None)
    yhat = X @ beta
    resid = y - yhat
    ss_res = float(np.sum(resid ** 2))
    ss_tot = float(np.sum((y - y.mean()) ** 2))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else float("nan")
    adj_r2 = 1.0 - (1.0 - r2) * (n - 1) / max(n - p, 1) if np.isfinite(r2) else float("nan")

    XtX_inv = np.linalg.pinv(X.T @ X)
    H_diag = np.sum((X @ XtX_inv) * X, axis=1)
    denom = np.clip(1.0 - H_diag, 1e-4, None)
    w = (resid / denom) ** 2
    meat = X.T @ (X * w[:, None])
    cov = XtX_inv @ meat @ XtX_inv
    se = np.sqrt(np.maximum(np.diag(cov), 1e-18))
    df = max(n - p, 1)
    t_vals = beta / se
    p_vals = 2.0 * stats.t.sf(np.abs(t_vals), df=df)

    coefs = {}
    for nm, b, s, t, pv in zip(names, beta, se, t_vals, p_vals):
        coefs[nm] = {
            "coef": float(b),
            "hc3_se": float(s),
            "t_stat": float(t),
            "p_value": float(pv),
        }
    return {
        "n": int(n),
        "p": int(p),
        "rank": int(rank),
        "r2": float(r2),
        "adj_r2": float(adj_r2),
        "coefficients": coefs,
    }


def _fit_and_predict_curve(
    curve_name: str, x_tr: np.ndarray, y_tr: np.ndarray, x_te: np.ndarray
) -> tuple[np.ndarray, dict[str, float]]:
    """Fit coarsening decay curve strictly on training families and predict on held-out x_te."""
    x_tr = np.clip(np.asarray(x_tr, dtype=float), 1e-8, 1e6)
    y_tr = np.asarray(y_tr, dtype=float)
    x_te = np.clip(np.asarray(x_te, dtype=float), 1e-8, 1e6)

    if curve_name == "rational":
        def f_rat(x: np.ndarray, tau: float, beta: float) -> np.ndarray:
            return 1.0 / (1.0 + np.power(x / tau, beta))
        try:
            popt, _ = curve_fit(
                f_rat, x_tr, y_tr, p0=[1.0, 0.7], bounds=([1e-4, 0.05], [1e4, 5.0]), maxfev=10000
            )
            return f_rat(x_te, *popt), {"tau": float(popt[0]), "beta": float(popt[1])}
        except Exception:
            return np.full_like(x_te, float(np.mean(y_tr))), {"tau": float("nan"), "beta": float("nan")}

    if curve_name == "exponential":
        def f_exp(x: np.ndarray, tau: float) -> np.ndarray:
            return np.exp(-x / tau)
        try:
            popt, _ = curve_fit(
                f_exp, x_tr, y_tr, p0=[1.0], bounds=([1e-4], [1e4]), maxfev=10000
            )
            return f_exp(x_te, *popt), {"tau": float(popt[0])}
        except Exception:
            return np.full_like(x_te, float(np.mean(y_tr))), {"tau": float("nan")}

    if curve_name == "stretched_exponential":
        def f_str(x: np.ndarray, tau: float, gamma: float) -> np.ndarray:
            return np.exp(-np.power(x / tau, gamma))
        try:
            popt, _ = curve_fit(
                f_str, x_tr, y_tr, p0=[1.0, 0.6], bounds=([1e-4, 0.05], [1e4, 5.0]), maxfev=10000
            )
            return f_str(x_te, *popt), {"tau": float(popt[0]), "gamma": float(popt[1])}
        except Exception:
            return np.full_like(x_te, float(np.mean(y_tr))), {"tau": float("nan"), "gamma": float("nan")}

    if curve_name == "isotonic_monotone":
        iso = IsotonicRegression(increasing=False, out_of_bounds="clip")
        iso.fit(np.log10(x_tr), y_tr)
        return iso.predict(np.log10(x_te)), {"n_thresholds": int(len(iso.X_thresholds_))}

    raise ValueError(curve_name)


def run_part_9a_coarsening(data_dir: Path) -> dict[str, Any]:
    rg = pd.read_csv(data_dir / "atlas_definitive_rg_collapse_degk.csv")
    fams = pd.read_csv(data_dir / "atlas_definitive_families.csv")
    desc = pd.read_csv(data_dir / "atlas_definitive_structural_descriptors.csv")

    meta = fams[[
        "canonical_family_id", "canonical_domain", "family_representation_stratum",
        "primary_nodes", "primary_events", "primary_k_max",
    ]].merge(
        desc[["canonical_family_id", "I8_native_log_arity", "I5_tie_recurrence"]],
        on="canonical_family_id",
        how="left",
    )

    # Summarize each canonical family with >= 2 valid scales (native + >=1 coarse)
    fam_rows = []
    valid_curves: dict[str, pd.DataFrame] = {}
    for cf, g in rg.groupby("canonical_family_id", sort=True):
        g = g[g["score_degk"].notna() & (g["scored"] >= 20)].sort_values("ratio").copy()
        if len(g) < 2 or float(g["ratio"].iloc[0]) != 0.0:
            continue
        s0 = float(g["score_degk"].iloc[0])
        s_coarse = float(g["score_degk"].iloc[-1])
        s_min = float(g["score_degk"].min())
        s0_d1 = float(g["score_deg1"].iloc[0])
        s_c_d1 = float(g["score_deg1"].iloc[-1])
        w0 = float(g["w_over_tau"].iloc[0])
        wmax = float(g["w_over_tau"].iloc[-1])
        kap = float(g["kappa"].iloc[0])
        # Compute monotone step fraction along ladder
        diffs = np.diff(g["score_degk"].values)
        fam_rows.append({
            "canonical_family_id": cf,
            "dataset_id": str(g["dataset_id"].iloc[0]),
            "canonical_domain": str(g["canonical_domain"].iloc[0]),
            "stratum": str(g["family_representation_stratum"].iloc[0]),
            "n_scales": int(len(g)),
            "kappa": kap,
            "w0": w0,
            "wmax": wmax,
            "S_native_degk": s0,
            "S_coarse_degk": s_coarse,
            "S_min_degk": s_min,
            "delta_S_degk": s0 - s_coarse,
            "delta_S_deg1": s0_d1 - s_c_d1,
            "contracted_degk": bool(s_coarse < s0),
            "frac_steps_nonincreasing": float(np.mean(diffs <= 1e-12)) if len(diffs) else float("nan"),
        })
        valid_curves[cf] = g

    fdf = pd.DataFrame(fam_rows).merge(
        meta[["canonical_family_id", "primary_nodes", "primary_k_max", "I8_native_log_arity", "I5_tie_recurrence"]],
        on="canonical_family_id",
        how="left",
    )
    fdf["log10_N"] = np.log10(np.clip(fdf["primary_nodes"].astype(float), 2.0, None))
    fdf["mean_order"] = np.exp(fdf["I8_native_log_arity"].fillna(math.log(2.0)).astype(float))
    fdf["is_higher_order"] = (fdf["stratum"] == "higher_order_k_ge_3").astype(float)

    # 1. Paired native-to-coarse contraction tests across subsets
    contraction_tests: dict[str, Any] = {}
    for label, sub in [
        ("all_multiscale_families", fdf),
        ("positive_native_S0_gt_0", fdf[fdf["S_native_degk"] > 0.0]),
        ("strong_positive_native_S0_gt_0p05", fdf[fdf["S_native_degk"] > 0.05]),
        ("nonpositive_native_S0_le_0", fdf[fdf["S_native_degk"] <= 0.0]),
    ]:
        d = sub["delta_S_degk"].dropna().values
        s0_v = sub["S_native_degk"].dropna().values
        sc_v = sub["S_coarse_degk"].dropna().values
        w_p = float(stats.wilcoxon(d, alternative="greater").pvalue) if len(d) >= 6 else float("nan")
        w_p_2s = float(stats.wilcoxon(d).pvalue) if len(d) >= 6 else float("nan")
        contraction_tests[label] = {
            "n_families": int(len(sub)),
            "S_native_median": float(np.median(s0_v)) if len(s0_v) else float("nan"),
            "S_coarse_median": float(np.median(sc_v)) if len(sc_v) else float("nan"),
            "delta_S_boot": _boot_median_mean_ci(d),
            "frac_contracted": float(np.mean(d > 0.0)) if len(d) else float("nan"),
            "wilcoxon_p_greater": w_p,
            "wilcoxon_p_two_sided": w_p_2s,
        }

    # 2. Continuous regression vs Weibull kappa (univariate + confounder-adjusted OLS)
    reg_df = fdf.dropna(subset=["delta_S_degk", "kappa", "log10_N", "mean_order", "S_native_degk"]).copy()
    univ_delta_kap = {
        "n": int(len(reg_df)),
        "pearson_r": float(stats.pearsonr(reg_df["kappa"], reg_df["delta_S_degk"]).statistic),
        "pearson_p": float(stats.pearsonr(reg_df["kappa"], reg_df["delta_S_degk"]).pvalue),
        "spearman_rho": float(stats.spearmanr(reg_df["kappa"], reg_df["delta_S_degk"]).statistic),
        "spearman_p": float(stats.spearmanr(reg_df["kappa"], reg_df["delta_S_degk"]).pvalue),
        "S_native_vs_kappa_pearson_r": float(stats.pearsonr(reg_df["kappa"], reg_df["S_native_degk"]).statistic),
        "S_native_vs_kappa_spearman_rho": float(stats.spearmanr(reg_df["kappa"], reg_df["S_native_degk"]).statistic),
        "S_native_vs_kappa_spearman_p": float(stats.spearmanr(reg_df["kappa"], reg_df["S_native_degk"]).pvalue),
    }

    # Domain dummies (collapse domains with < 4 families into "Other" to keep design matrix well-conditioned)
    dom_counts = reg_df["canonical_domain"].value_counts()
    major_doms = sorted(dom_counts[dom_counts >= 4].index.tolist())
    reg_df["dom_grp"] = reg_df["canonical_domain"].where(reg_df["canonical_domain"].isin(major_doms), "Other")
    dom_dummies = pd.get_dummies(reg_df["dom_grp"], prefix="dom", drop_first=True, dtype=float)

    # Spec A: delta_S ~ 1 + kappa + log10_N + mean_order + domain (no baseline conditioning)
    X_a = pd.concat(
        [
            pd.Series(1.0, index=reg_df.index, name="intercept"),
            reg_df[["kappa", "log10_N", "mean_order"]],
            dom_dummies,
        ],
        axis=1,
    )
    ols_no_s0 = _ols_hc3(X_a.values, reg_df["delta_S_degk"].values, list(X_a.columns))

    # Spec B: delta_S ~ 1 + kappa + log10_N + mean_order + S_native + domain (baseline-adjusted)
    X_b = pd.concat(
        [
            pd.Series(1.0, index=reg_df.index, name="intercept"),
            reg_df[["kappa", "log10_N", "mean_order", "S_native_degk"]],
            dom_dummies,
        ],
        axis=1,
    )
    ols_with_s0 = _ols_hc3(X_b.values, reg_df["delta_S_degk"].values, list(X_b.columns))

    # Spec C: Same on positive-native subset (S_native > 0)
    reg_pos = reg_df[reg_df["S_native_degk"] > 0.0].copy()
    dom_pos_cnt = reg_pos["canonical_domain"].value_counts()
    maj_pos = sorted(dom_pos_cnt[dom_pos_cnt >= 3].index.tolist())
    reg_pos["dom_grp"] = reg_pos["canonical_domain"].where(reg_pos["canonical_domain"].isin(maj_pos), "Other")
    dd_pos = pd.get_dummies(reg_pos["dom_grp"], prefix="dom", drop_first=True, dtype=float)
    X_pos = pd.concat(
        [
            pd.Series(1.0, index=reg_pos.index, name="intercept"),
            reg_pos[["kappa", "log10_N", "mean_order"]],
            dd_pos,
        ],
        axis=1,
    )
    ols_pos_no_s0 = _ols_hc3(X_pos.values, reg_pos["delta_S_degk"].values, list(X_pos.columns))
    univ_pos_kap = {
        "n": int(len(reg_pos)),
        "pearson_r": float(stats.pearsonr(reg_pos["kappa"], reg_pos["delta_S_degk"]).statistic),
        "pearson_p": float(stats.pearsonr(reg_pos["kappa"], reg_pos["delta_S_degk"]).pvalue),
        "spearman_rho": float(stats.spearmanr(reg_pos["kappa"], reg_pos["delta_S_degk"]).statistic),
        "spearman_p": float(stats.spearmanr(reg_pos["kappa"], reg_pos["delta_S_degk"]).pvalue),
    }

    # 3. Family-held-out 5-fold CV comparing 4 functional forms
    # Evaluate BOTH:
    #   (i) Normalized decay trajectory y_norm(w) = (S(w) - S_coarse) / (S_0 - S_coarse) for w > 0
    #       on (a) all contracting families (delta_S > 0.01) and (b) positive-native contracting (S_0 > 0.05 & delta_S > 0.01)
    #   (ii) Direct raw-scale prediction S_hat(w) = S_coarse + (S_0 - S_coarse) * g(w/tau) AND S_hat(w) = S_0 * g(w/tau)
    #        across ALL 81 families and positive-native families (S_0 > 0)
    curves = ["rational", "exponential", "stretched_exponential", "isotonic_monotone"]

    def _run_curve_cv(fam_list: list[str], mode: str) -> dict[str, Any]:
        fam_arr = np.array(sorted(fam_list))
        if len(fam_arr) < 10:
            return {"n_families": int(len(fam_arr)), "note": "too_few_families"}
        kf = KFold(n_splits=5, shuffle=True, random_state=SEED)
        # Collect per-family held-out predictions
        per_curve_pts: dict[str, list[tuple[str, float, float]]] = {c: [] for c in curves}
        fold_params: dict[str, list[dict[str, float]]] = {c: [] for c in curves}

        for tr_idx, te_idx in kf.split(fam_arr):
            tr_fams = fam_arr[tr_idx]
            te_fams = fam_arr[te_idx]

            def _extract_pts(flist: np.ndarray) -> tuple[np.ndarray, np.ndarray, list[str], np.ndarray, np.ndarray]:
                xs, ys, fids, s0s, scs = [], [], [], [], []
                for cf in flist:
                    g = valid_curves[cf]
                    s0 = float(g["score_degk"].iloc[0])
                    sc = float(g["score_degk"].iloc[-1])
                    sub_g = g[g["ratio"] > 0.0]
                    for _, rr in sub_g.iterrows():
                        x = float(rr["w_over_tau"])
                        sv = float(rr["score_degk"])
                        if mode == "normalized_decay":
                            span = s0 - sc
                            if span <= 1e-6:
                                continue
                            yv = float(np.clip((sv - sc) / span, -0.5, 1.5))
                        elif mode == "raw_zero_asymptote":
                            if abs(s0) < 1e-6:
                                continue
                            yv = float(np.clip(sv / s0, -1.0, 2.0))
                        else:
                            raise ValueError(mode)
                        xs.append(x)
                        ys.append(yv)
                        fids.append(cf)
                        s0s.append(s0)
                        scs.append(sc)
                return np.asarray(xs, float), np.asarray(ys, float), fids, np.asarray(s0s, float), np.asarray(scs, float)

            x_tr, y_tr, _, _, _ = _extract_pts(tr_fams)
            x_te, y_te, te_fids, te_s0, te_sc = _extract_pts(te_fams)
            if len(x_tr) < 10 or len(x_te) == 0:
                continue

            for cname in curves:
                yp, params = _fit_and_predict_curve(cname, x_tr, y_tr, x_te)
                fold_params[cname].append(params)
                if mode == "normalized_decay":
                    for fid, yt_i, yp_i in zip(te_fids, y_te, yp):
                        per_curve_pts[cname].append((fid, float(yt_i), float(yp_i)))
                else:
                    # Also convert back to raw S(w) scale: S_hat = S_0 * yp vs S_true = S_0 * yt
                    for fid, yt_i, yp_i, s0_i in zip(te_fids, y_te, yp, te_s0):
                        per_curve_pts[cname].append((fid, float(s0_i * yt_i), float(s0_i * yp_i)))

        out_curves: dict[str, Any] = {}
        fam_mse_by_curve: dict[str, dict[str, float]] = {}
        for cname in curves:
            pts = per_curve_pts[cname]
            yt = np.array([p[1] for p in pts], float)
            yp = np.array([p[2] for p in pts], float)
            fids = [p[0] for p in pts]
            err = yp - yt
            rmse = float(np.sqrt(np.mean(err ** 2)))
            mae = float(np.mean(np.abs(err)))
            ss_res = float(np.sum(err ** 2))
            ss_tot = float(np.sum((yt - yt.mean()) ** 2))
            r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else float("nan")
            r = float(stats.pearsonr(yt, yp).statistic) if np.std(yp) > 1e-12 else float("nan")
            rho = float(stats.spearmanr(yt, yp).statistic) if np.std(yp) > 1e-12 else float("nan")
            # Family-level equal-weighted RMSE
            by_f: dict[str, list[float]] = collections.defaultdict(list)
            for fid, e2 in zip(fids, err ** 2):
                by_f[fid].append(float(e2))
            fam_mses = {fid: float(np.mean(v)) for fid, v in by_f.items()}
            fam_mse_by_curve[cname] = fam_mses
            mean_fam_rmse = float(np.mean([math.sqrt(v) for v in fam_mses.values()]))
            # Full-sample parameter estimate
            x_all, y_all = [], []
            for cf in fam_arr:
                g = valid_curves[cf]
                s0 = float(g["score_degk"].iloc[0])
                sc = float(g["score_degk"].iloc[-1])
                for _, rr in g[g["ratio"] > 0.0].iterrows():
                    if mode == "normalized_decay":
                        if s0 - sc > 1e-6:
                            x_all.append(float(rr["w_over_tau"]))
                            y_all.append(float(np.clip((float(rr["score_degk"]) - sc) / (s0 - sc), -0.5, 1.5)))
                    else:
                        if abs(s0) > 1e-6:
                            x_all.append(float(rr["w_over_tau"]))
                            y_all.append(float(np.clip(float(rr["score_degk"]) / s0, -1.0, 2.0)))
            _, full_params = _fit_and_predict_curve(cname, np.asarray(x_all), np.asarray(y_all), np.array([1.0]))
            out_curves[cname] = {
                "n_families": int(len(fam_mses)),
                "n_points": int(len(yt)),
                "oof_rmse": rmse,
                "oof_mae": mae,
                "oof_r2": r2,
                "oof_pearson_r": r,
                "oof_spearman_rho": rho,
                "mean_family_rmse": mean_fam_rmse,
                "full_fit_params": full_params,
            }

        # Paired Wilcoxon tests comparing Rational family MSE vs each alternative
        paired_vs_rat = {}
        rat_f = fam_mse_by_curve["rational"]
        for alt in ["exponential", "stretched_exponential", "isotonic_monotone"]:
            common = sorted(set(rat_f) & set(fam_mse_by_curve[alt]))
            diff = np.array([fam_mse_by_curve[alt][f] - rat_f[f] for f in common], float)
            # Positive diff means alt has higher MSE (Rational is better)
            pv = float(stats.wilcoxon(diff).pvalue) if len(diff) >= 6 and np.any(diff != 0) else float("nan")
            paired_vs_rat[f"rational_vs_{alt}"] = {
                "n_families": int(len(common)),
                "frac_rational_lower_mse": float(np.mean(diff > 0)),
                "median_mse_diff_alt_minus_rat": float(np.median(diff)),
                "wilcoxon_p_two_sided": pv,
            }
        return {"curves": out_curves, "paired_family_mse_tests": paired_vs_rat}

    fams_all_81 = fdf["canonical_family_id"].tolist()
    fams_pos_0 = fdf[fdf["S_native_degk"] > 0.0]["canonical_family_id"].tolist()
    fams_contract_all = fdf[fdf["delta_S_degk"] > 0.01]["canonical_family_id"].tolist()
    fams_contract_pos = fdf[(fdf["S_native_degk"] > 0.05) & (fdf["delta_S_degk"] > 0.01)]["canonical_family_id"].tolist()

    cv_results = {
        "normalized_decay_all_contracting_dS_gt_0p01": _run_curve_cv(fams_contract_all, "normalized_decay"),
        "normalized_decay_positive_native_S0_gt_0p05": _run_curve_cv(fams_contract_pos, "normalized_decay"),
        "raw_scale_all_81_families": _run_curve_cv(fams_all_81, "raw_zero_asymptote"),
        "raw_scale_positive_native_S0_gt_0": _run_curve_cv(fams_pos_0, "raw_zero_asymptote"),
    }

    return {
        "n_multiscale_canonical_families": int(len(fdf)),
        "contraction_tests": contraction_tests,
        "univariate_kappa_all": univ_delta_kap,
        "univariate_kappa_positive_native": univ_pos_kap,
        "ols_confounder_adjusted_all_no_S0": ols_no_s0,
        "ols_confounder_adjusted_all_with_S0": ols_with_s0,
        "ols_confounder_adjusted_positive_native_no_S0": ols_pos_no_s0,
        "heldout_5fold_cv_curves": cv_results,
    }


# =============================================================================
# PART 9B: NEUROPIXELS CONFIRMATORY AUDIT
# =============================================================================
def _score_events_dual_configurable(
    times: np.ndarray,
    groups: list[tuple[int, ...]],
    ratio_key: str = "",
    candcap: int = 4000,
    dyads_only: bool = False,
) -> dict[str, Any]:
    """Configurable exact degree-k & legacy degree-1 scorer supporting CANDCAP and dyads-only audits."""
    if dyads_only:
        sel = [i for i, g in enumerate(groups) if len(g) == 2]
        times = times[sel]
        groups = [groups[i] for i in sel]
    if len(times) == 0:
        return dict(score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0, nodes=0, candidate_groups=0)
    tmin, tmax = float(times[0]), float(times[-1])
    if tmax <= tmin:
        return dict(score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0, nodes=0, candidate_groups=0)
    split = tmin + 0.6 * (tmax - tmin)
    train_mask = times <= split
    nts: dict[int, set[float]] = collections.defaultdict(set)
    for tt, g, m in zip(times, groups, train_mask):
        if m:
            ft = float(tt)
            for n in g:
                nts[n].add(ft)
    duration = split - tmin + 1.0
    models: dict[int, tuple[float, np.ndarray]] = {}
    for n, v in nts.items():
        arr = np.array(sorted(v), float)
        if len(arr) - 1 >= MIN_INTERVALS:
            mu = duration / len(arr)
            models[n] = (mu, piecewise_hazard_norm(np.diff(arr) / mu, np.array([(split - arr[-1]) / mu])))
    if len(models) < 2:
        return dict(score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0, nodes=len(models), candidate_groups=0)

    model_nodes = set(models)
    counts = collections.Counter(g for g, m in zip(groups, train_mask) if m)
    candidates = sorted(g for g in counts if set(g) <= model_nodes)
    if not candidates:
        return dict(score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0, nodes=len(models), candidate_groups=0)

    nodes = sorted(models)
    ni = {n: i for i, n in enumerate(nodes)}
    mu_arr = np.array([models[n][0] for n in nodes], float)
    rates = np.vstack([models[n][1] for n in nodes])
    byorder: dict[int, list[tuple[int, ...]]] = collections.defaultdict(list)
    for g in candidates:
        byorder[len(g)].append(g)

    state: dict[int, Any] = {}
    for k, gs in byorder.items():
        gi = {g: i for i, g in enumerate(gs)}
        lf = np.log(np.array([counts[g] for g in gs], float) + 0.5)
        if len(gs) <= candcap:
            rr, cc = [], []
            for i, g in enumerate(gs):
                rr.extend([i] * len(g))
                cc.extend(ni[n] for n in g)
            inc = sparse.csr_matrix((np.ones(len(rr)), (rr, cc)), shape=(len(gs), len(nodes)))
            state[k] = ("full", gs, gi, inc, lf, None)
        else:
            anchor: dict[int, list[tuple[int, ...]]] = collections.defaultdict(list)
            for g in gs:
                for n in g:
                    anchor[n].append(g)
            state[k] = ("anchor", gs, gi, None, lf, anchor)

    last = np.array([max(nts[n]) for n in nodes], float)
    test_idx = np.flatnonzero(~train_mask)
    bytime: dict[float, list[tuple[int, ...]]] = collections.defaultdict(list)
    for i in test_idx:
        bytime[float(times[i])].append(groups[i])

    sum_degk = 0.0
    sum_deg1 = 0.0
    scored = 0
    order3 = 0
    node_idx_arr = np.arange(len(nodes))

    for t, marks in sorted(bytime.items()):
        h = None
        logh = None
        for k, (mode, gs, gi, inc, lf, anchor) in state.items():
            true = collections.Counter(g for g in marks if len(g) == k and g in gi)
            if not true:
                continue
            if h is None:
                age = np.maximum(t - last, 0.0)
                h = np.clip(rates[node_idx_arr, piecewise_index(age / mu_arr)], 1e-6, 50.0)
                logh = np.log(h)
            if mode == "full":
                xp = np.asarray(inc @ logh).ravel()
                mean_h = np.maximum(np.asarray(inc @ h).ravel() / float(k), 1e-12)
                xa1 = np.log(mean_h)
                xak = float(k) * xa1
                lp = lf + xp - logsumexp(lf + xp)
                la1 = lf + xa1 - logsumexp(lf + xa1)
                lak = lf + xak - logsumexp(lf + xak)
                for g, c in true.items():
                    idx_g = gi[g]
                    sum_degk += float(lp[idx_g] - lak[idx_g]) * c
                    sum_deg1 += float(lp[idx_g] - la1[idx_g]) * c
                    scored += c
                    if k >= 3:
                        order3 += c
            else:
                for g, c in true.items():
                    choices = [(len(anchor[n]), n) for n in g if anchor.get(n)]
                    if not choices:
                        continue
                    an = min(choices)[1]
                    pool = anchor[an]
                    if len(pool) > 500:
                        seed = int(hashlib.sha256(f"{an}|{k}|{ratio_key}|{t}".encode()).hexdigest()[:12], 16) + SEED
                        r2 = np.random.default_rng(seed)
                        pool = [pool[i] for i in r2.choice(len(pool), 499, replace=False)]
                        if g not in pool:
                            pool.append(g)
                    ii = pool.index(g)
                    idx = [[ni[n] for n in q] for q in pool]
                    xp = np.array([logh[ix].sum() for ix in idx], float)
                    mean_h = np.maximum(np.array([h[ix].mean() for ix in idx], float), 1e-12)
                    xa1 = np.log(mean_h)
                    xak = float(k) * xa1
                    lfp = np.array([lf[gi[q]] for q in pool], float)
                    lp = lfp + xp - logsumexp(lfp + xp)
                    la1 = lfp + xa1 - logsumexp(lfp + xa1)
                    lak = lfp + xak - logsumexp(lfp + xak)
                    sum_degk += float(lp[ii] - lak[ii]) * c
                    sum_deg1 += float(lp[ii] - la1[ii]) * c
                    scored += c
                    if k >= 3:
                        order3 += c
        touched: set[int] = set()
        for g in marks:
            touched.update(g)
        ix = [ni[n] for n in touched if n in ni]
        if ix:
            last[ix] = t

    return dict(
        score_degk=float(sum_degk / scored) if scored else np.nan,
        score_deg1=float(sum_deg1 / scored) if scored else np.nan,
        scored=int(scored),
        order3_scored=int(order3),
        nodes=len(models),
        candidate_groups=len(candidates),
    )


def _inhomogeneous_poisson_surrogate(
    trains: dict[int, np.ndarray], rng: np.random.Generator, window_s: float = NEURAL_WINDOW_S, rate_bin_s: float = 10.0
) -> dict[int, np.ndarray]:
    """Surrogate C1: Independent inhomogeneous Poisson matching each neuron's slow firing-rate profile (no refractoriness)."""
    n_bins = max(int(round(window_s / rate_bin_s)), 1)
    edges = np.linspace(0.0, window_s, n_bins + 1)
    out: dict[int, np.ndarray] = {}
    for u, s in trains.items():
        counts, _ = np.histogram(s, bins=edges)
        # Draw independent uniform spike times inside each 10s rate bin (exact conditional inhom. Poisson given bin counts!)
        parts = []
        for bi, c in enumerate(counts):
            if c > 0:
                parts.append(rng.uniform(edges[bi], edges[bi + 1], size=int(c)))
        out[u] = np.sort(np.concatenate(parts)) if parts else np.array([], float)
    return out


def _inhomogeneous_renewal_surrogate(
    trains: dict[int, np.ndarray], rng: np.random.Generator, window_s: float = NEURAL_WINDOW_S, rate_bin_s: float = 10.0
) -> dict[int, np.ndarray]:
    """Surrogate C2: Independent inhomogeneous Gamma renewal matching each neuron's slow rate profile & ISI CV."""
    n_bins = max(int(round(window_s / rate_bin_s)), 1)
    edges = np.linspace(0.0, window_s, n_bins + 1)
    out: dict[int, np.ndarray] = {}
    for u, s in trains.items():
        if len(s) < 5:
            out[u] = s.copy()
            continue
        # Estimate cumulative operational time Lambda(t) from 10s firing-rate histogram (with tiny floor)
        counts, _ = np.histogram(s, bins=edges)
        lam_bins = np.maximum(counts.astype(float), 0.1)
        # Scale so total operational time equals total spike count N
        lam_bins *= len(s) / float(lam_bins.sum())
        cum_lam = np.concatenate([[0.0], np.cumsum(lam_bins)])
        total_op = float(cum_lam[-1])

        # Transform real spikes to operational time to estimate intrinsic renewal shape alpha = 1 / CV^2
        op_real = np.interp(s, edges, cum_lam)
        d_op = np.diff(op_real)
        d_op = d_op[d_op > 0]
        if len(d_op) >= 10:
            cv = float(np.std(d_op) / max(np.mean(d_op), 1e-12))
            alpha = float(np.clip(1.0 / max(cv * cv, 0.04), 0.15, 25.0))
        else:
            alpha = 1.0

        # Simulate stationary Gamma(shape=alpha, scale=1/alpha) renewal on [0, total_op]
        n_draw = int(max(len(s) * 1.4, len(s) + 50))
        gaps = rng.gamma(shape=alpha, scale=1.0 / alpha, size=n_draw)
        op_sim = np.cumsum(gaps)
        while op_sim[-1] < total_op:
            extra = rng.gamma(shape=alpha, scale=1.0 / alpha, size=max(len(s) // 2, 50))
            op_sim = np.concatenate([op_sim, op_sim[-1] + np.cumsum(extra)])
        op_sim = op_sim[op_sim < total_op]
        # Map back to physical clock time via inverse cumulative intensity
        out[u] = np.interp(op_sim, cum_lam, edges)
    return out


def _cofire_pairs_shifted(
    trains: dict[int, np.ndarray], width_s: float, phase_frac: float = 0.0
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Extract co-firing pairs at finest bin width with optional bin-origin phase offset."""
    offset = phase_frac * width_s
    bybin: dict[int, list[int]] = collections.defaultdict(list)
    for u in sorted(trains):
        s = trains[u]
        if len(s) == 0:
            continue
        bins = np.unique(np.floor((s + offset) / width_s).astype(np.int64))
        for bi in bins:
            bybin[int(bi)].append(u)
    ts, aa, bb = [], [], []
    for bi in sorted(bybin):
        us = bybin[bi]
        if len(us) < 2:
            continue
        t_val = (bi + 1) * width_s - offset
        for i in range(len(us)):
            for j in range(i + 1, len(us)):
                ts.append(t_val)
                aa.append(us[i])
                bb.append(us[j])
    return np.asarray(ts, float), np.asarray(aa, np.int64), np.asarray(bb, np.int64)


def _neural_cliques_shifted(
    ts: np.ndarray, a: np.ndarray, b: np.ndarray, width_s: float, phase_frac: float = 0.0, dyads_only: bool = False
) -> tuple[np.ndarray, list[tuple[int, ...]]]:
    if len(ts) == 0:
        return np.array([], float), []
    offset = phase_frac * width_s
    kb = np.floor((ts + offset) / width_s).astype(np.int64)
    bins: dict[int, set[tuple[int, int]]] = collections.defaultdict(set)
    for k_idx, u, v in zip(kb, a, b):
        iu, iv = int(u), int(v)
        bins[int(k_idx)].add((iu, iv) if iu < iv else (iv, iu))
    out_t, out_g = [], []
    for k_idx in sorted(bins):
        bt = (k_idx + 1) * width_s - offset
        if dyads_only:
            for e in sorted(bins[k_idx]):
                out_t.append(bt)
                out_g.append(e)
        else:
            G = nx.Graph()
            G.add_edges_from(bins[k_idx])
            for c in nx.find_cliques(G):
                if len(c) >= 2:
                    out_t.append(bt)
                    out_g.append(tuple(sorted(c)))
    return np.asarray(out_t, float), out_g


def _neural_confirmatory_worker(args_tuple: tuple[str, str]) -> dict[str, Any]:
    eid, ibl_root = args_tuple
    d = Path(ibl_root) / eid / "alf"
    probes = sorted(glob.glob(str(d / "probe*" / "pykilosort")))
    if not probes:
        return {"eid": eid, "status": "missing_probe"}
    p = Path(probes[0])
    st = np.asarray(np.load(p / "spikes.times.npy", mmap_mode="r"))
    sc = np.asarray(np.load(p / "spikes.clusters.npy", mmap_mode="r"))
    met = pd.read_parquet(p / "clusters.metrics.pqt")
    good = met[(met.presence_ratio > 0.9) & (met.contamination < 0.1) & (met.spike_count > 2000)]
    if "noise_cutoff" in met.columns:
        good = good[good.noise_cutoff < 20]

    rng_sel = np.random.default_rng(NEURAL_SEED)
    t0 = float(st.min()) + 300.0
    t1 = t0 + NEURAL_WINDOW_S
    m = (st >= t0) & (st < t1)
    t_sub, c_sub = st[m], sc[m]
    trains: dict[int, np.ndarray] = {}
    for u in good.cluster_id.to_numpy():
        s = t_sub[c_sub == u]
        rate = len(s) / NEURAL_WINDOW_S
        if 1.0 <= rate <= 20.0 and len(s) >= 1200:
            trains[int(u)] = s - t0
    keys = sorted(trains)
    if len(keys) > NEURAL_N_UNITS:
        keys = sorted(rng_sel.choice(keys, NEURAL_N_UNITS, replace=False).tolist())
    trains = {k: trains[k] for k in keys}
    if len(trains) < 12:
        return {"eid": eid, "status": f"too_few_units:{len(trains)}"}

    # Build 5 main variants
    variants = [
        ("real", trains),
        ("surrogate_A_isi", _isi_shuffle(trains, np.random.default_rng(NEURAL_SEED + 1))),
        ("surrogate_B_rate", _rate_preserving_shuffle(trains, np.random.default_rng(NEURAL_SEED + 2))),
        ("surrogate_C1_inhom_poisson", _inhomogeneous_poisson_surrogate(trains, np.random.default_rng(NEURAL_SEED + 3))),
        ("surrogate_C2_rate_renewal", _inhomogeneous_renewal_surrogate(trains, np.random.default_rng(NEURAL_SEED + 4))),
    ]

    curve_rows: list[dict[str, Any]] = []
    sess_summary: dict[str, Any] = {"eid": eid, "status": "ok", "n_units": len(trains)}

    # 1. Primary 8-bin curves across all 5 variants
    cached_pairs: dict[str, tuple[np.ndarray, np.ndarray, np.ndarray]] = {}
    for kind, tr in variants:
        ts, a, b = _cofire_pairs_shifted(tr, NEURAL_BINS_MS[0] / 1000.0, phase_frac=0.0)
        cached_pairs[kind] = (ts, a, b)
        res = []
        for w in NEURAL_BINS_MS:
            tt, gg = _neural_cliques_shifted(ts, a, b, w / 1000.0, phase_frac=0.0, dyads_only=False)
            if len(tt) < 300:
                q = dict(score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0)
            else:
                q = _score_events_dual_configurable(tt, gg, ratio_key=str(w), candcap=4000, dyads_only=False)
            row = dict(
                eid=eid,
                analysis="primary",
                kind=kind,
                bin_ms=w,
                phase_frac=0.0,
                candcap=4000,
                dyads_only=False,
                events=len(tt),
                score_degk=q["score_degk"],
                score_deg1=q["score_deg1"],
                scored=q["scored"],
                order3_scored=q["order3_scored"],
            )
            res.append(row)
            curve_rows.append(row)
        cx, cens = _crossover_ms(res, "score_degk")
        sess_summary[f"{kind}_cross_ms"] = cx
        sess_summary[f"{kind}_censored"] = bool(cens)

    # 2. Bin-origin phase-shift sensitivity on real & surrogate_B_rate (offsets 0.25, 0.50, 0.75)
    for phase in (0.25, 0.50, 0.75):
        for kind, tr in [("real", trains), ("surrogate_B_rate", dict(variants)[("surrogate_B_rate")])]:
            ts_p, a_p, b_p = _cofire_pairs_shifted(tr, NEURAL_BINS_MS[0] / 1000.0, phase_frac=phase)
            res_p = []
            for w in NEURAL_BINS_MS:
                tt, gg = _neural_cliques_shifted(ts_p, a_p, b_p, w / 1000.0, phase_frac=phase, dyads_only=False)
                if len(tt) < 300:
                    q = dict(score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0)
                else:
                    q = _score_events_dual_configurable(tt, gg, ratio_key=f"{w}_p{phase}", candcap=4000, dyads_only=False)
                row = dict(
                    eid=eid,
                    analysis=f"phase_{phase:.2f}",
                    kind=kind,
                    bin_ms=w,
                    phase_frac=phase,
                    candcap=4000,
                    dyads_only=False,
                    events=len(tt),
                    score_degk=q["score_degk"],
                    score_deg1=q["score_deg1"],
                    scored=q["scored"],
                    order3_scored=q["order3_scored"],
                )
                res_p.append(row)
                curve_rows.append(row)
            cx_p, _ = _crossover_ms(res_p, "score_degk")
            sess_summary[f"{kind}_phase{int(phase*100)}_cross_ms"] = cx_p

    # 3. Candidate-group definition sensitivity on real & surrogate_B_rate:
    #    (a) CANDCAP = 1000 cliques, (b) dyads-only (k == 2 without clique lifting)
    for mode_tag, cap_val, d_only in [("candcap_1000", 1000, False), ("dyads_only", 4000, True)]:
        for kind in ("real", "surrogate_B_rate"):
            ts, a, b = cached_pairs[kind]
            res_m = []
            for w in NEURAL_BINS_MS:
                tt, gg = _neural_cliques_shifted(ts, a, b, w / 1000.0, phase_frac=0.0, dyads_only=d_only)
                if len(tt) < 300:
                    q = dict(score_degk=np.nan, score_deg1=np.nan, scored=0, order3_scored=0)
                else:
                    q = _score_events_dual_configurable(tt, gg, ratio_key=f"{w}_{mode_tag}", candcap=cap_val, dyads_only=d_only)
                row = dict(
                    eid=eid,
                    analysis=mode_tag,
                    kind=kind,
                    bin_ms=w,
                    phase_frac=0.0,
                    candcap=cap_val,
                    dyads_only=d_only,
                    events=len(tt),
                    score_degk=q["score_degk"],
                    score_deg1=q["score_deg1"],
                    scored=q["scored"],
                    order3_scored=q["order3_scored"],
                )
                res_m.append(row)
                curve_rows.append(row)
            cx_m, _ = _crossover_ms(res_m, "score_degk")
            sess_summary[f"{kind}_{mode_tag}_cross_ms"] = cx_m

    return {"session": sess_summary, "curves": curve_rows}


def _holm_bonferroni(pvals: list[float]) -> list[float]:
    m = len(pvals)
    indexed = sorted(enumerate(pvals), key=lambda kv: (1.0 if not np.isfinite(kv[1]) else kv[1]))
    adj = [float("nan")] * m
    running_max = 0.0
    for rank, (orig_i, pv) in enumerate(indexed):
        if not np.isfinite(pv):
            adj[orig_i] = float("nan")
            continue
        val = min(1.0, pv * (m - rank))
        running_max = max(running_max, val)
        adj[orig_i] = running_max
    return adj


def _simultaneous_contrast_table(
    unit_wide_real: pd.DataFrame,
    unit_wide_surr: pd.DataFrame,
    bins: list[int],
    n_boot: int = 4000,
    seed: int = SEED,
) -> dict[str, Any]:
    """Compute pointwise + Holm-Bonferroni + simultaneous 95% max-t bootstrap bands across all 8 bins."""
    common_units = sorted(set(unit_wide_real.index) & set(unit_wide_surr.index))
    M_real = unit_wide_real.loc[common_units, bins].to_numpy(dtype=float)
    M_surr = unit_wide_surr.loc[common_units, bins].to_numpy(dtype=float)
    D = M_real - M_surr  # shape (N_units, 8)
    n_u = D.shape[0]

    means = np.nanmean(D, axis=0)
    medians = np.nanmedian(D, axis=0)
    ses = np.array([
        float(np.nanstd(D[:, j], ddof=1) / math.sqrt(max(int(np.sum(np.isfinite(D[:, j]))), 1)))
        for j in range(len(bins))
    ])

    raw_wilc_p = []
    raw_t_p = []
    for j in range(len(bins)):
        dj = D[:, j]
        dj = dj[np.isfinite(dj)]
        raw_wilc_p.append(float(stats.wilcoxon(dj).pvalue) if len(dj) >= 6 and np.any(dj != 0) else float("nan"))
        raw_t_p.append(float(stats.ttest_1samp(dj, 0.0).pvalue) if len(dj) >= 3 else float("nan"))
    holm_wilc = _holm_bonferroni(raw_wilc_p)
    holm_t = _holm_bonferroni(raw_t_p)

    # Cluster bootstrap over units (animals or sessions) for pointwise & simultaneous max-t bands
    rng = np.random.default_rng(seed)
    boot_means = np.empty((n_boot, len(bins)), dtype=float)
    boot_max_t = np.empty(n_boot, dtype=float)
    for b in range(n_boot):
        idx = rng.integers(0, n_u, size=n_u)
        Db = D[idx]
        mb = np.nanmean(Db, axis=0)
        boot_means[b] = mb
        # Studentized max-t using full-sample SE (or bootstrap SE floor)
        t_vec = np.abs(mb - means) / np.maximum(ses, 1e-9)
        boot_max_t[b] = float(np.nanmax(t_vec))

    c_simul_95 = float(np.quantile(boot_max_t, 0.95))
    pt_lo = np.nanquantile(boot_means, 0.025, axis=0)
    pt_hi = np.nanquantile(boot_means, 0.975, axis=0)
    sim_lo = means - c_simul_95 * ses
    sim_hi = means + c_simul_95 * ses

    # Simultaneous min-p / max-t global omnibus p-value across all 8 bins
    obs_max_t = float(np.nanmax(np.abs(means) / np.maximum(ses, 1e-9)))
    # Sign-flip Rademacher permutation for exact global max-t p-value
    perm_max_t = np.empty(n_boot, dtype=float)
    for b in range(n_boot):
        signs = rng.choice([-1.0, 1.0], size=(n_u, 1))
        Dp = D * signs
        mp_v = np.nanmean(Dp, axis=0)
        sp_v = np.nanstd(Dp, axis=0, ddof=1) / math.sqrt(max(n_u, 1))
        perm_max_t[b] = float(np.nanmax(np.abs(mp_v) / np.maximum(sp_v, 1e-9)))
    omnibus_max_t_p = float((1 + np.sum(perm_max_t >= obs_max_t)) / (n_boot + 1))

    rows = []
    for j, w in enumerate(bins):
        dj = D[:, j]
        dj = dj[np.isfinite(dj)]
        rows.append({
            "bin_ms": int(w),
            "n_units": int(len(dj)),
            "real_mean": float(np.nanmean(M_real[:, j])),
            "real_median": float(np.nanmedian(M_real[:, j])),
            "surr_mean": float(np.nanmean(M_surr[:, j])),
            "surr_median": float(np.nanmedian(M_surr[:, j])),
            "diff_mean": float(means[j]),
            "diff_median": float(medians[j]),
            "diff_se": float(ses[j]),
            "pointwise_ci95_lo": float(pt_lo[j]),
            "pointwise_ci95_hi": float(pt_hi[j]),
            "simul_maxt_ci95_lo": float(sim_lo[j]),
            "simul_maxt_ci95_hi": float(sim_hi[j]),
            "simul_excludes_zero": bool(sim_lo[j] > 0.0 or sim_hi[j] < 0.0),
            "raw_wilcoxon_p": float(raw_wilc_p[j]),
            "holm_wilcoxon_p": float(holm_wilc[j]),
            "raw_t_p": float(raw_t_p[j]),
            "holm_t_p": float(holm_t[j]),
            "frac_real_gt_surr": float(np.mean(dj > 0.0)) if len(dj) else float("nan"),
        })
    return {
        "n_units": int(n_u),
        "simul_max_t_crit_95": c_simul_95,
        "obs_max_t_stat": obs_max_t,
        "omnibus_rademacher_max_t_p": omnibus_max_t_p,
        "n_bins_holm_wilcoxon_lt_0p05": int(sum(1 for r in rows if np.isfinite(r["holm_wilcoxon_p"]) and r["holm_wilcoxon_p"] < 0.05)),
        "n_bins_simul_band_excludes_zero": int(sum(1 for r in rows if r["simul_excludes_zero"])),
        "by_bin": rows,
    }


def run_part_9b_neuropixels(data_dir: Path, ibl_dir: Path, workers: int) -> tuple[pd.DataFrame, dict[str, Any]]:
    ns_df = pd.read_csv(data_dir / "neural_shift_sessions.csv")
    meta_df = pd.read_csv(data_dir / "ibl_neuropixels_session_metadata.csv")
    eids = sorted(ns_df["eid"].unique().tolist())

    print(f"[Task 9B] Computing 5 variants + 3 phase shifts + 2 candidate definitions across {len(eids)} Neuropixels sessions...", flush=True)
    ctx = mp.get_context("spawn")
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(eids)), mp_context=ctx) as ex:
        results = list(ex.map(_neural_confirmatory_worker, [(e, str(ibl_dir)) for e in eids]))

    sess_rows = []
    curve_rows = []
    for res in results:
        if "session" in res:
            sess_rows.append(res["session"])
            curve_rows.extend(res["curves"])
        else:
            sess_rows.append(res)

    sess_df = pd.DataFrame(sess_rows).merge(meta_df[["eid", "subject", "lab"]], on="eid", how="left")
    curves_df = pd.DataFrame(curve_rows).merge(meta_df[["eid", "subject", "lab"]], on="eid", how="left")

    ok_sess = sess_df[sess_df["status"] == "ok"].copy()
    n_sessions = int(len(ok_sess))
    n_animals = int(ok_sess["subject"].nunique())
    n_labs = int(ok_sess["lab"].nunique())
    dup_animals = ok_sess["subject"].value_counts()
    repeated_animals = {str(k): int(v) for k, v in dup_animals[dup_animals > 1].items()}

    # Primary curves: build session-level and animal-level wide matrices (index = unit, cols = NEURAL_BINS_MS)
    prim = curves_df[curves_df["analysis"] == "primary"].copy()

    def _wide(df_sub: pd.DataFrame, kind: str, unit_col: str) -> pd.DataFrame:
        sub = df_sub[df_sub["kind"] == kind]
        piv = sub.pivot_table(index=unit_col, columns="bin_ms", values="score_degk", aggfunc="mean")
        for b in NEURAL_BINS_MS:
            if b not in piv.columns:
                piv[b] = np.nan
        return piv[NEURAL_BINS_MS]

    # Summary profile per variant (animal-clustered & session-level)
    variant_profiles: dict[str, Any] = {}
    for kind in [
        "real",
        "surrogate_A_isi",
        "surrogate_B_rate",
        "surrogate_C1_inhom_poisson",
        "surrogate_C2_rate_renewal",
    ]:
        w_sess = _wide(prim, kind, "eid")
        w_anim = _wide(prim, kind, "subject")
        # Crossover statistics at session and animal levels
        s_cross = ok_sess[f"{kind}_cross_ms"].dropna().values
        a_cross = ok_sess.groupby("subject")[f"{kind}_cross_ms"].mean().dropna().values
        n_s_cross = int(((w_sess[2] > 0) & (w_sess[500] <= 0)).sum())
        n_a_cross = int(((w_anim[2] > 0) & (w_anim[500] <= 0)).sum())
        variant_profiles[kind] = {
            "session_n_crossing_pos_to_neg": n_s_cross,
            "animal_n_crossing_pos_to_neg": n_a_cross,
            "session_cross_ms_median": float(np.median(s_cross)) if len(s_cross) else float("nan"),
            "animal_cross_ms_boot": _boot_median_mean_ci(a_cross),
            "animal_curve_by_bin": {
                str(b): {
                    "mean": float(np.nanmean(w_anim[b])),
                    "median": float(np.nanmedian(w_anim[b])),
                    "iqr_lo": float(np.nanquantile(w_anim[b], 0.25)),
                    "iqr_hi": float(np.nanquantile(w_anim[b], 0.75)),
                }
                for b in NEURAL_BINS_MS
            },
        }

    # Contrasts: Real minus each surrogate (at BOTH animal level and session level)
    contrasts_animal: dict[str, Any] = {}
    contrasts_session: dict[str, Any] = {}
    real_anim_w = _wide(prim, "real", "subject")
    real_sess_w = _wide(prim, "real", "eid")
    for surr in [
        "surrogate_A_isi",
        "surrogate_B_rate",
        "surrogate_C1_inhom_poisson",
        "surrogate_C2_rate_renewal",
    ]:
        contrasts_animal[f"real_minus_{surr}"] = _simultaneous_contrast_table(
            real_anim_w, _wide(prim, surr, "subject"), NEURAL_BINS_MS, n_boot=4000, seed=SEED + 10
        )
        contrasts_session[f"real_minus_{surr}"] = _simultaneous_contrast_table(
            real_sess_w, _wide(prim, surr, "eid"), NEURAL_BINS_MS, n_boot=4000, seed=SEED + 20
        )
    # Also direct contrast Surrogate B (rate + refractoriness) vs Surrogate C1 (inhom Poisson, no refractoriness)
    contrasts_animal["surrogate_B_rate_minus_surrogate_C1_inhom_poisson"] = _simultaneous_contrast_table(
        _wide(prim, "surrogate_B_rate", "subject"),
        _wide(prim, "surrogate_C1_inhom_poisson", "subject"),
        NEURAL_BINS_MS,
        n_boot=4000,
        seed=SEED + 30,
    )

    # Crossover shifts log2(w_surr / w_real) at animal & session levels
    crossover_shifts: dict[str, Any] = {}
    for surr in ["surrogate_A_isi", "surrogate_B_rate", "surrogate_C1_inhom_poisson", "surrogate_C2_rate_renewal"]:
        s_sh = np.log2(ok_sess[f"{surr}_cross_ms"] / ok_sess["real_cross_ms"]).replace([np.inf, -np.inf], np.nan).dropna()
        # Animal-level mean log2 shift
        ok_tmp = ok_sess.copy()
        ok_tmp["sh"] = np.log2(ok_tmp[f"{surr}_cross_ms"] / ok_tmp["real_cross_ms"])
        a_sh = ok_tmp.groupby("subject")["sh"].mean().replace([np.inf, -np.inf], np.nan).dropna()
        crossover_shifts[surr] = {
            "session_median_log2": float(s_sh.median()) if len(s_sh) else float("nan"),
            "session_wilcoxon_p": float(stats.wilcoxon(s_sh.values).pvalue) if len(s_sh) >= 6 else float("nan"),
            "animal_boot": _boot_median_mean_ci(a_sh.values),
            "animal_wilcoxon_p": float(stats.wilcoxon(a_sh.values).pvalue) if len(a_sh) >= 6 else float("nan"),
            "animal_frac_surr_gt_real": float(np.mean(a_sh.values > 0)) if len(a_sh) else float("nan"),
        }

    # Phase-shift sensitivity summary (offsets 0.00, 0.25, 0.50, 0.75)
    phase_sens: dict[str, Any] = {}
    for ana, label in [
        ("primary", "phase_0.00"),
        ("phase_0.25", "phase_0.25"),
        ("phase_0.50", "phase_0.50"),
        ("phase_0.75", "phase_0.75"),
    ]:
        sub = curves_df[curves_df["analysis"] == ana]
        wr = _wide(sub, "real", "subject")
        wb = _wide(sub, "surrogate_B_rate", "subject")
        ct = _simultaneous_contrast_table(wr, wb, NEURAL_BINS_MS, n_boot=2000, seed=SEED + 50)
        col_r = "real_cross_ms" if ana == "primary" else f"real_phase{int(float(label.split('_')[1])*100)}_cross_ms"
        col_b = "surrogate_B_rate_cross_ms" if ana == "primary" else f"surrogate_B_rate_phase{int(float(label.split('_')[1])*100)}_cross_ms"
        sh_a = ok_sess.assign(sh=np.log2(ok_sess[col_b] / ok_sess[col_r])).groupby("subject")["sh"].mean().dropna()
        phase_sens[label] = {
            "real_2ms_animal_median": float(np.nanmedian(wr[2])),
            "real_500ms_animal_median": float(np.nanmedian(wr[500])),
            "real_animal_cross_ms_median": float(ok_sess.groupby("subject")[col_r].mean().median()),
            "surrB_animal_cross_ms_median": float(ok_sess.groupby("subject")[col_b].mean().median()),
            "shift_log2_surrB_vs_real_animal_median": float(sh_a.median()),
            "shift_wilcoxon_p_animal": float(stats.wilcoxon(sh_a.values).pvalue) if len(sh_a) >= 6 else float("nan"),
            "omnibus_max_t_p_real_minus_surrB": ct["omnibus_rademacher_max_t_p"],
            "n_bins_holm_lt_0p05": ct["n_bins_holm_wilcoxon_lt_0p05"],
            "n_bins_simul_excludes_zero": ct["n_bins_simul_band_excludes_zero"],
        }

    # Candidate-group definition sensitivity summary
    cand_sens: dict[str, Any] = {}
    for ana, col_suffix in [
        ("primary", ""),
        ("candcap_1000", "_candcap_1000"),
        ("dyads_only", "_dyads_only"),
    ]:
        sub = curves_df[curves_df["analysis"] == ana]
        wr = _wide(sub, "real", "subject")
        wb = _wide(sub, "surrogate_B_rate", "subject")
        ct = _simultaneous_contrast_table(wr, wb, NEURAL_BINS_MS, n_boot=2000, seed=SEED + 70)
        col_r = f"real{col_suffix}_cross_ms"
        col_b = f"surrogate_B_rate{col_suffix}_cross_ms"
        sh_a = ok_sess.assign(sh=np.log2(ok_sess[col_b] / ok_sess[col_r])).groupby("subject")["sh"].mean().dropna()
        cand_sens[ana] = {
            "real_2ms_animal_median": float(np.nanmedian(wr[2])),
            "real_500ms_animal_median": float(np.nanmedian(wr[500])),
            "real_animal_cross_ms_median": float(ok_sess.groupby("subject")[col_r].mean().median()),
            "surrB_animal_cross_ms_median": float(ok_sess.groupby("subject")[col_b].mean().median()),
            "shift_log2_surrB_vs_real_animal_median": float(sh_a.median()),
            "shift_wilcoxon_p_animal": float(stats.wilcoxon(sh_a.values).pvalue) if len(sh_a) >= 6 else float("nan"),
            "omnibus_max_t_p_real_minus_surrB": ct["omnibus_rademacher_max_t_p"],
            "n_bins_holm_lt_0p05": ct["n_bins_holm_wilcoxon_lt_0p05"],
            "n_bins_simul_excludes_zero": ct["n_bins_simul_band_excludes_zero"],
        }

    summary = {
        "n_sessions_valid": n_sessions,
        "n_unique_animals": n_animals,
        "n_unique_labs": n_labs,
        "repeated_animals": repeated_animals,
        "variant_profiles": variant_profiles,
        "crossover_shifts_log2": crossover_shifts,
        "contrasts_animal_clustered": contrasts_animal,
        "contrasts_session_level": contrasts_session,
        "bin_origin_phase_sensitivity": phase_sens,
        "candidate_group_definition_sensitivity": cand_sens,
    }
    return curves_df, summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Final Validation Task 9: Coarsening & Neuropixels Confirmatory Audits.")
    parser.add_argument("--ibl-dir", type=Path, default=Path("/tmp/ibl_neuropixels_reconcile"))
    parser.add_argument("--workers", type=int, default=16)
    args = parser.parse_args()
    data_dir = REPO_ROOT / "data"
    t0 = time.time()

    print("[V5] Running Part 9A (Atlas degree-k coarsening confirmatory audit)...", flush=True)
    res_9a = run_part_9a_coarsening(data_dir)
    with open(data_dir / "val9_coarsening_confirmatory.json", "w") as f:
        json.dump(res_9a, f, indent=2)
    print(f"[V5] Part 9A complete ({time.time()-t0:.1f}s)!", flush=True)

    print("[V5] Running Part 9B (Neuropixels animal-clustered + Surr C + max-t bands + phase/cand sensitivity)...", flush=True)
    curves_df, res_9b = run_part_9b_neuropixels(data_dir, args.ibl_dir, args.workers)
    curves_df.to_csv(data_dir / "val9_neuropixels_confirmatory_curves.csv", index=False)
    with open(data_dir / "val9_neuropixels_confirmatory.json", "w") as f:
        json.dump(res_9b, f, indent=2)
    print(f"[V5] ALL DONE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
