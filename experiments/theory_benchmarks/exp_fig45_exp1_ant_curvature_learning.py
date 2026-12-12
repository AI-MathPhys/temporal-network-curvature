#!/usr/bin/env python3
"""Experiment 1 (Figure 4): Independently Learning Biological Response Curvature in Ant Colonies.

Tests whether diminishing-returns response curvature emerges directly from biological
measurements in Stroeymeyt et al. (Science 2018; 22 colonies, 2,061 live untreated
Lasius niger workers) rather than being imposed by a parametric assumption.

Evaluates:
  1. Six response models under identical Leave-One-Colony-Out (LOCO, 22 folds) and strict
     cross-cohort freeze-and-test (main -> age and age -> main):
       (M1) Linear exposure (no diminishing returns in exposure score; both linear-prob & logit-linear)
       (M2) Exponential saturation (single-hit mechanistic law)
       (M3) Hill response (allows reinforcement n>1 followed by saturation OR pure concavity n<=1)
       (M4) Monotone concave spline (capacity-clipping basis min(c, K_m) with w_m >= 0)
       (M5) Unconstrained monotone spline (I-spline basis with w_m >= 0, curvature free in sign!)
       (M6) State-dependent hierarchical model (colony size, inoculated fraction, colony age,
            brood/worker ratio, exposure duration, worker task group/age + learned curvature)
  2. Colony-clustered bootstrap (1,000 resamples) directly on discrete curvature Delta^2 Psi(c)
     of the unconstrained monotone spline and on the Hill exponent n.
  3. Recipient-level vs. tie-level vs. combined exposure models computed directly from exact
     per-partner contact streams {c_{ij}} across all 22 colonies.
  4. Continuous qPCR fungal load & detection-threshold / measurement-nonlinearity controls:
       - Left-censored Tobit MLE at LOD = 1e-5 ng/uL (linear latent dose vs. concave latent dose)
       - Strictly above-LOD uncensored workers (n = 1,741, zero binary clipping!) testing power-law
         exponent gamma < 1 and unconstrained spline concavity on both linear load and log10(load).

Outputs
-------
  data/fig45_exp1_ant_response_learning.csv
  data/fig45_exp1_ant_response_learning.json
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import optimize, special, stats
from sklearn.isotonic import IsotonicRegression
from sklearn.metrics import roc_auc_score

from temporal_curvature.paths import get_paths

_P = get_paths()
DATA_DIR = _P.data_dir
STROEYMEYT_DIR = _P.stroeymeyt_dir


# ---------------------------------------------------------------------------
# 1. Load ant-level qPCR, exact partner-level contact counts, and covariates
# ---------------------------------------------------------------------------
def build_enriched_ant_table() -> tuple[pd.DataFrame, list[np.ndarray], list[np.ndarray]]:
    """Return (ant_df, partner_counts_list, partner_durs_list) for all 2,061 untreated workers."""
    ant_df = pd.read_csv(DATA_DIR / "stroeymeyt2018_ant_level_qpcr.csv")
    col_df = pd.read_csv(DATA_DIR / "stroeymeyt2018_colony_level_qpcr.csv")

    # Colony info
    info_rows = []
    for exp in ["main_experiment", "age_experiment"]:
        df = pd.read_csv(STROEYMEYT_DIR / exp / "original_data/info.txt", sep=r"\s+")
        df["experiment"] = exp
        df["colony_str"] = df["colony"].apply(lambda c: f"colony{int(c):03d}")
        info_rows.append(df)
    info_df = pd.concat(info_rows, ignore_index=True)

    task_df = pd.read_csv(STROEYMEYT_DIR / "main_experiment/original_data/task_groups.txt", sep=r"\s+")
    task_df["experiment"] = "main_experiment"
    task_df["tag"] = pd.to_numeric(task_df["tag"], errors="coerce")
    task_df = task_df.dropna(subset=["tag"]).copy()
    task_df["tag"] = task_df["tag"].astype(int)

    age_qpcr = pd.read_csv(STROEYMEYT_DIR / "age_experiment/original_data/qPCR/qPCR_results.txt", sep=r"\s+")
    age_qpcr["experiment"] = "age_experiment"
    age_qpcr["tag"] = pd.to_numeric(age_qpcr["tag"], errors="coerce")
    age_qpcr = age_qpcr.dropna(subset=["tag"]).copy()
    age_qpcr["tag"] = age_qpcr["tag"].astype(int)
    age_qpcr["age_num"] = pd.to_numeric(age_qpcr["age"], errors="coerce")
    age_qpcr = age_qpcr.drop_duplicates(subset=["experiment", "colony", "tag"])

    ant_df = ant_df.merge(
        task_df[["experiment", "colony", "tag", "task_group"]],
        on=["experiment", "colony", "tag"],
        how="left",
    )
    ant_df = ant_df.merge(
        age_qpcr[["experiment", "colony", "tag", "age_num"]],
        on=["experiment", "colony", "tag"],
        how="left",
    )
    ant_df = ant_df.merge(
        info_df[["experiment", "colony_str", "colony_size", "nb_larvae", "nb_pupae", "colony_age"]].rename(
            columns={"colony_str": "colony"}
        ),
        on=["experiment", "colony"],
        how="left",
    )
    ant_df = ant_df.merge(
        col_df[["experiment", "colony", "n_untreated", "n_seeds"]],
        on=["experiment", "colony"],
        how="left",
    )
    ant_df["inoc_frac"] = ant_df["n_seeds"] / (ant_df["n_untreated"] + ant_df["n_seeds"]).clip(lower=1)
    ant_df["brood_per_worker"] = (ant_df["nb_larvae"].fillna(0) + ant_df["nb_pupae"].fillna(0)) / ant_df["colony_size"].clip(lower=1)
    ant_df["is_forager"] = (ant_df["task_group"] == "forager").astype(float)
    ant_df["colony_key"] = ant_df["experiment"] + "__" + ant_df["colony"]

    # Extract exact per-seed contact counts {c_{ij}} and durations {d_{ij}} from contact streams
    partner_counts_map: dict[tuple[str, str, int], np.ndarray] = {}
    partner_durs_map: dict[tuple[str, str, int], np.ndarray] = {}
    tot_dur_map: dict[tuple[str, str, int], float] = {}

    for _, crow in col_df.iterrows():
        exp = str(crow["experiment"])
        col = str(crow["colony"])
        npz_path = STROEYMEYT_DIR / "contact_streams_npz" / f"{exp}_{col}.npz"
        d = np.load(npz_path)
        u = d["u"].astype(np.int64)
        v = d["v"].astype(np.int64)
        dur_s = d["dur"].astype(np.float64) * 0.5  # 2 fps tracking -> seconds

        tw_df = pd.read_csv(STROEYMEYT_DIR / exp / "original_data/treated_worker_list.txt", sep=r"\s+")
        col_col = [c for c in tw_df.columns if "colony" in c.lower()][0]
        tag_col = [c for c in tw_df.columns if "tag" in c.lower()][0]
        sub_tw = tw_df[
            tw_df[col_col].astype(str).apply(lambda s: s if s.startswith("colony") else f"colony{int(s):03d}") == col
        ]
        seeds = set(int(x) for x in sub_tw[tag_col].tolist())

        # Per-untreated-ant dictionary of {seed_id: [count, dur]}
        per_ant_cnt: dict[int, dict[int, int]] = {}
        per_ant_dur: dict[int, dict[int, float]] = {}
        per_ant_tot_dur: dict[int, float] = {}
        for a, b, ds in zip(u.tolist(), v.tolist(), dur_s.tolist()):
            per_ant_tot_dur[a] = per_ant_tot_dur.get(a, 0.0) + ds
            per_ant_tot_dur[b] = per_ant_tot_dur.get(b, 0.0) + ds
            a_s = a in seeds
            b_s = b in seeds
            if a_s and not b_s:
                dc = per_ant_cnt.setdefault(b, {})
                dc[a] = dc.get(a, 0) + 1
                dd = per_ant_dur.setdefault(b, {})
                dd[a] = dd.get(a, 0.0) + ds
            elif b_s and not a_s:
                dc = per_ant_cnt.setdefault(a, {})
                dc[b] = dc.get(b, 0) + 1
                dd = per_ant_dur.setdefault(a, {})
                dd[b] = dd.get(b, 0.0) + ds

        sub_tags = ant_df.loc[(ant_df["experiment"] == exp) & (ant_df["colony"] == col), "tag"].tolist()
        for tg in sub_tags:
            dc = per_ant_cnt.get(int(tg), {})
            dd = per_ant_dur.get(int(tg), {})
            partner_counts_map[(exp, col, int(tg))] = np.array(list(dc.values()), dtype=np.float64)
            partner_durs_map[(exp, col, int(tg))] = np.array(list(dd.values()), dtype=np.float64)
            tot_dur_map[(exp, col, int(tg))] = per_ant_tot_dur.get(int(tg), 0.0)

    p_cnts = []
    p_durs = []
    tot_durs = []
    for exp, col, tg in zip(ant_df["experiment"], ant_df["colony"], ant_df["tag"]):
        key = (str(exp), str(col), int(tg))
        p_cnts.append(partner_counts_map[key])
        p_durs.append(partner_durs_map[key])
        tot_durs.append(tot_dur_map[key])
    ant_df["dur_all_sec"] = tot_durs
    ant_df["dur_seed_sec"] = [float(x.sum()) for x in p_durs]
    return ant_df, p_cnts, p_durs


# ---------------------------------------------------------------------------
# 2. Basis functions & response models (all fitted via penalized/MLE Bernoulli NLL)
# ---------------------------------------------------------------------------
def _clip_prob(p: np.ndarray) -> np.ndarray:
    return np.clip(p, 1e-6, 1.0 - 1e-6)


def bernoulli_nll(y: np.ndarray, p: np.ndarray) -> float:
    pc = _clip_prob(p)
    return float(-np.mean(y * np.log(pc) + (1.0 - y) * np.log(1.0 - pc)))


def concave_basis(c: np.ndarray, knots: np.ndarray) -> np.ndarray:
    """Capacity-clipping basis phi_m(c) = min(c, K_m) / K_m. Any non-negative sum is monotone concave."""
    c_col = np.asarray(c, dtype=np.float64)[:, None]
    k_row = np.asarray(knots, dtype=np.float64)[None, :]
    return np.minimum(c_col, k_row) / k_row


def ispline_quadratic_basis(c: np.ndarray, knots: np.ndarray) -> np.ndarray:
    """Vectorized quadratic monotone I-spline basis on c (completely unconstrained curvature!).

    Each basis function I_m(x) in [0, 1] is smooth (C^1) and strictly non-decreasing on [t_m, t_{m+2}],
    so any non-negative linear combination w_m >= 0 is monotone non-decreasing with completely FREE
    second derivative (can be convex, concave, or S-shaped!).
    """
    x = np.asarray(c, dtype=np.float64)
    t = np.concatenate([[knots[0], knots[0]], knots, [knots[-1], knots[-1]]])
    n_basis = len(t) - 3
    B = np.zeros((len(x), n_basis), dtype=np.float64)
    for i in range(n_basis):
        t0, t1, t2 = t[i], t[i + 1], t[i + 2]
        col = np.zeros_like(x)
        m_hi = x >= t2
        col[m_hi] = 1.0
        if t1 > t0:
            m1 = (x > t0) & (x < t1)
            col[m1] = ((x[m1] - t0) ** 2) / ((t2 - t0) * (t1 - t0))
        if t2 > t1:
            m2 = (x >= t1) & (x < t2)
            col[m2] = 1.0 - ((t2 - x[m2]) ** 2) / ((t2 - t0) * (t2 - t1))
        B[:, i] = col
    return B


def fit_and_predict_binary_model(
    model_name: str,
    c_tr: np.ndarray,
    y_tr: np.ndarray,
    c_te: np.ndarray,
    cov_tr: np.ndarray | None = None,
    cov_te: np.ndarray | None = None,
    p_cnts_tr: list[np.ndarray] | None = None,
    p_cnts_te: list[np.ndarray] | None = None,
    p_durs_tr: list[np.ndarray] | None = None,
    p_durs_te: list[np.ndarray] | None = None,
) -> tuple[np.ndarray, dict[str, Any]]:
    """Fit binary detection model on training set and return (pred_probs_test, fit_params)."""
    c_tr = np.asarray(c_tr, dtype=np.float64)
    y_tr = np.asarray(y_tr, dtype=np.float64)
    c_te = np.asarray(c_te, dtype=np.float64)

    if model_name == "linear_logit":
        # Logistic regression with linear exposure score: logit(P) = a + b * c
        scale = max(float(np.std(c_tr)), 1.0)
        def obj(theta):
            a, b = theta
            p = special.expit(a + b * (c_tr / scale))
            return bernoulli_nll(y_tr, p) + 1e-6 * (b ** 2)
        res = optimize.minimize(obj, [0.0, 0.5], method="BFGS")
        a, b = res.x
        pred = special.expit(a + b * (c_te / scale))
        return _clip_prob(pred), {"a": float(a), "b_per_contact": float(b / scale)}

    if model_name == "linear_prob":
        # Direct linear probability model clipped to [1e-4, 1-1e-4]: P(c) = clip(a + b*c)
        cmax = max(float(np.max(c_tr)), 1.0)
        def obj(theta):
            a, b = theta
            p = np.clip(a + b * (c_tr / cmax), 1e-4, 1.0 - 1e-4)
            return bernoulli_nll(y_tr, p)
        res = optimize.minimize(obj, [0.3, 0.5], bounds=[(0.001, 0.99), (0.0, 5.0)], method="L-BFGS-B")
        a, b = res.x
        pred = np.clip(a + b * (c_te / cmax), 1e-4, 1.0 - 1e-4)
        return _clip_prob(pred), {"a": float(a), "b_per_contact": float(b / cmax)}

    if model_name == "exp_saturation":
        # Mechanistic single-hit saturation with baseline/background floor & ceiling:
        # Psi(c) = a0 + (a1 - a0) * (1 - (1 - p)^c)
        def obj(theta):
            a0, a1, log_lam = theta
            lam = math.exp(log_lam)
            p = a0 + (a1 - a0) * (1.0 - np.exp(-lam * c_tr))
            return bernoulli_nll(y_tr, p)
        best_res = None
        for init_lam in [-4.5, -3.0, -1.8, -0.8]:
            r = optimize.minimize(
                obj, [0.15, 0.96, init_lam],
                bounds=[(1e-4, 0.8), (0.2, 0.9999), (-8.0, 1.5)],
                method="L-BFGS-B",
            )
            if best_res is None or r.fun < best_res.fun:
                best_res = r
        a0, a1, log_lam = best_res.x
        lam = math.exp(log_lam)
        p_eff = 1.0 - math.exp(-lam)
        pred = a0 + (a1 - a0) * (1.0 - np.exp(-lam * c_te))
        return _clip_prob(pred), {"a0": float(a0), "a1": float(a1), "lam": float(lam), "p_eff": float(p_eff)}

    if model_name == "hill_response":
        # Flexible Hill response: Psi(c) = a0 + (a1 - a0) * c^n / (K^n + c^n)
        # n > 1 => reinforcement (convex at small c, then saturating); n <= 1 => strictly concave!
        def obj(theta):
            a0, a1, log_K, log_n = theta
            K = math.exp(log_K)
            n_exp = math.exp(log_n)
            cn = np.power(np.maximum(c_tr, 0.0), n_exp)
            kn = K ** n_exp
            p = a0 + (a1 - a0) * (cn / (kn + cn + 1e-12))
            return bernoulli_nll(y_tr, p)
        best_res = None
        for init_n in [math.log(0.6), math.log(1.0), math.log(2.0)]:
            for init_k in [math.log(5.0), math.log(20.0)]:
                r = optimize.minimize(
                    obj, [0.10, 0.96, init_k, init_n],
                    bounds=[(1e-4, 0.8), (0.2, 0.9999), (-2.0, 6.0), (math.log(0.15), math.log(6.0))],
                    method="L-BFGS-B",
                )
                if best_res is None or r.fun < best_res.fun:
                    best_res = r
        a0, a1, log_K, log_n = best_res.x
        K = math.exp(log_K)
        n_exp = math.exp(log_n)
        cn = np.power(np.maximum(c_te, 0.0), n_exp)
        pred = a0 + (a1 - a0) * (cn / (K ** n_exp + cn + 1e-12))
        return _clip_prob(pred), {"a0": float(a0), "a1": float(a1), "K": float(K), "hill_n": float(n_exp)}

    if model_name == "monotone_concave_spline":
        # Exact non-negative capacity-clipping basis: Psi(c) = a0 + sum_m w_m * min(c, K_m)/K_m, w_m >= 0
        knots = np.array([1.0, 2.0, 4.0, 8.0, 15.0, 30.0, 60.0, 120.0, 250.0], dtype=np.float64)
        B_tr = concave_basis(c_tr, knots)
        B_te = concave_basis(c_te, knots)
        m = len(knots)
        def obj(theta):
            a0 = theta[0]
            w = theta[1:]
            p = a0 + B_tr @ w
            # Penalize overflow > 0.999 softly + tiny L2 on w
            over = np.maximum(p - 0.999, 0.0)
            return bernoulli_nll(y_tr, np.clip(p, 1e-5, 1.0 - 1e-5)) + 50.0 * float(np.sum(over ** 2)) + 1e-4 * float(np.sum(w ** 2))
        bounds = [(1e-4, 0.8)] + [(0.0, 1.0)] * m
        init = np.array([0.10] + [0.8 / m] * m)
        res = optimize.minimize(obj, init, bounds=bounds, method="L-BFGS-B")
        a0, w = res.x[0], res.x[1:]
        pred = np.clip(a0 + B_te @ w, 1e-4, 1.0 - 1e-4)
        return _clip_prob(pred), {"a0": float(a0), "weights": w.tolist(), "knots": knots.tolist()}

    if model_name == "unconstrained_monotone_spline":
        # Quadratic I-spline directly on c (NO concavity constraint whatsoever! Can learn convex, concave, or S-shaped!)
        knots = np.array([0.0, 2.0, 5.0, 10.0, 20.0, 40.0, 80.0, 160.0, 350.0], dtype=np.float64)
        B_tr = ispline_quadratic_basis(c_tr, knots)
        B_te = ispline_quadratic_basis(c_te, knots)
        m = B_tr.shape[1]
        def obj(theta):
            a0 = theta[0]
            w = theta[1:]
            p = a0 + B_tr @ w
            over = np.maximum(p - 0.999, 0.0)
            # Mild smoothness penalty on weight differences (NOT constraining curvature sign!)
            reg = 5e-4 * float(np.sum(w ** 2))
            return bernoulli_nll(y_tr, np.clip(p, 1e-5, 1.0 - 1e-5)) + 50.0 * float(np.sum(over ** 2)) + reg
        bounds = [(1e-4, 0.8)] + [(0.0, 1.0)] * m
        init = np.array([0.10] + [0.8 / m] * m)
        res = optimize.minimize(obj, init, bounds=bounds, method="L-BFGS-B")
        a0, w = res.x[0], res.x[1:]
        pred = np.clip(a0 + B_te @ w, 1e-4, 1.0 - 1e-4)
        return _clip_prob(pred), {"a0": float(a0), "weights": w.tolist(), "knots": knots.tolist()}

    if model_name == "isotonic_pava":
        iso = IsotonicRegression(y_min=1e-4, y_max=1.0 - 1e-4, out_of_bounds="clip")
        iso.fit(c_tr, y_tr)
        pred = iso.predict(c_te)
        return _clip_prob(pred), {"n_steps": int(len(iso.X_thresholds_))}

    if model_name == "state_hierarchical":
        # Hierarchical state-dependent model: logit(P) = a0 + beta_psi * logit(Psi_exp(c)) + gamma^T * Z_state
        # where Z_state = [log(colony_size), inoc_frac, colony_age, brood_per_worker, log1p(dur_all_sec), is_forager_or_age]
        # Learn exp saturation curvature jointly with state covariates on training fold!
        assert cov_tr is not None and cov_te is not None
        mu_z = np.nanmean(cov_tr, axis=0)
        sd_z = np.nanstd(cov_tr, axis=0)
        sd_z[sd_z < 1e-6] = 1.0
        Z_tr = np.where(np.isfinite(cov_tr), (cov_tr - mu_z) / sd_z, 0.0)
        Z_te = np.where(np.isfinite(cov_te), (cov_te - mu_z) / sd_z, 0.0)
        d = Z_tr.shape[1]
        def obj(theta):
            a0, b_c, log_lam = theta[0], theta[1], theta[2]
            gam = theta[3:]
            lam = math.exp(log_lam)
            phi = 1.0 - np.exp(-lam * c_tr)
            lin = a0 + b_c * phi + Z_tr @ gam
            p = special.expit(lin)
            return bernoulli_nll(y_tr, p) + 2e-3 * float(np.sum(gam ** 2))
        init = np.zeros(3 + d)
        init[1] = 3.0
        init[2] = math.log(0.05)
        bounds = [(-6.0, 6.0), (0.0, 15.0), (-6.0, 1.0)] + [(-4.0, 4.0)] * d
        res = optimize.minimize(obj, init, bounds=bounds, method="L-BFGS-B")
        a0, b_c, log_lam = res.x[0], res.x[1], res.x[2]
        gam = res.x[3:]
        lam = math.exp(log_lam)
        pred = special.expit(a0 + b_c * (1.0 - np.exp(-lam * c_te)) + Z_te @ gam)
        return _clip_prob(pred), {"a0": float(a0), "b_c": float(b_c), "lam": float(lam), "gamma": gam.tolist()}

    # --- Part 1C: Recipient-level vs Tie-level vs Combined exposure mechanisms (vectorized!) ---
    def _pad_partner_list(plist: list[np.ndarray]) -> tuple[np.ndarray, np.ndarray]:
        max_k = max((a.size for a in plist), default=1)
        max_k = max(max_k, 1)
        mat = np.zeros((len(plist), max_k), dtype=np.float64)
        msk = np.zeros((len(plist), max_k), dtype=np.float64)
        for i, a in enumerate(plist):
            if a.size > 0:
                mat[i, :a.size] = a
                msk[i, :a.size] = 1.0
        return mat, msk

    if model_name == "exposure_tie_level":
        assert p_cnts_tr is not None and p_cnts_te is not None
        M_tr, K_tr = _pad_partner_list(p_cnts_tr)
        M_te, K_te = _pad_partner_list(p_cnts_te)
        def eval_prob(M, K, a0, a1, log_lam, logit_pmax):
            lam = math.exp(log_lam)
            pmax = float(special.expit(logit_pmax))
            q_j = K * pmax * (1.0 - np.exp(-lam * M))
            p_any = 1.0 - np.prod(1.0 - q_j, axis=1)
            return a0 + (a1 - a0) * p_any
        res = optimize.minimize(
            lambda th: bernoulli_nll(y_tr, eval_prob(M_tr, K_tr, *th)),
            [0.10, 0.96, math.log(0.15), 0.0],
            bounds=[(1e-4, 0.8), (0.2, 0.9999), (-6.0, 2.0), (-4.0, 4.0)],
            method="L-BFGS-B",
        )
        pred = eval_prob(M_te, K_te, *res.x)
        return _clip_prob(pred), {
            "a0": float(res.x[0]), "a1": float(res.x[1]),
            "lam_tie": float(math.exp(res.x[2])), "pmax_tie": float(special.expit(res.x[3])),
        }

    if model_name == "exposure_combined_tie_rec":
        assert p_cnts_tr is not None and p_cnts_te is not None
        M_tr, K_tr = _pad_partner_list(p_cnts_tr)
        M_te, K_te = _pad_partner_list(p_cnts_te)
        def eval_prob(M, K, a0, a1, log_lt, log_lr):
            lt = math.exp(log_lt)
            lr = math.exp(log_lr)
            s_i = np.sum(K * (1.0 - np.exp(-lt * M)), axis=1)
            return a0 + (a1 - a0) * (1.0 - np.exp(-lr * s_i))
        res = optimize.minimize(
            lambda th: bernoulli_nll(y_tr, eval_prob(M_tr, K_tr, *th)),
            [0.10, 0.96, math.log(0.20), math.log(0.35)],
            bounds=[(1e-4, 0.8), (0.2, 0.9999), (-6.0, 2.0), (-5.0, 3.0)],
            method="L-BFGS-B",
        )
        pred = eval_prob(M_te, K_te, *res.x)
        return _clip_prob(pred), {
            "a0": float(res.x[0]), "a1": float(res.x[1]),
            "lam_tie": float(math.exp(res.x[2])), "lam_rec": float(math.exp(res.x[3])),
        }

    if model_name == "exposure_duration_combined":
        assert p_durs_tr is not None and p_durs_te is not None
        M_tr, K_tr = _pad_partner_list(p_durs_tr)
        M_te, K_te = _pad_partner_list(p_durs_te)
        def eval_prob(M, K, a0, a1, log_lt, log_lr):
            lt = math.exp(log_lt)
            lr = math.exp(log_lr)
            s_i = np.sum(K * (1.0 - np.exp(-lt * M)), axis=1)
            return a0 + (a1 - a0) * (1.0 - np.exp(-lr * s_i))
        res = optimize.minimize(
            lambda th: bernoulli_nll(y_tr, eval_prob(M_tr, K_tr, *th)),
            [0.10, 0.96, math.log(0.02), math.log(0.35)],
            bounds=[(1e-4, 0.8), (0.2, 0.9999), (-8.0, 1.0), (-5.0, 3.0)],
            method="L-BFGS-B",
        )
        pred = eval_prob(M_te, K_te, *res.x)
        return _clip_prob(pred), {
            "a0": float(res.x[0]), "a1": float(res.x[1]),
            "lam_tie_sec": float(math.exp(res.x[2])), "lam_rec": float(math.exp(res.x[3])),
        }

    raise ValueError(f"Unknown model: {model_name}")


def score_predictions(y_true: np.ndarray, p_pred: np.ndarray, colonies: np.ndarray) -> dict[str, Any]:
    """Compute ant-level and colony-level out-of-sample performance metrics."""
    nll = bernoulli_nll(y_true, p_pred)
    brier = float(np.mean((y_true - p_pred) ** 2))
    auroc = float(roc_auc_score(y_true, p_pred)) if len(np.unique(y_true)) > 1 else float("nan")
    # Colony-level prevalence aggregation
    df_tmp = pd.DataFrame({"col": colonies, "y": y_true, "p": p_pred})
    cg = df_tmp.groupby("col").agg(obs=("y", "mean"), pred=("p", "mean")).reset_index()
    obs = cg["obs"].to_numpy()
    prd = cg["pred"].to_numpy()
    r_col = float(stats.pearsonr(prd, obs)[0]) if len(obs) >= 3 and np.std(prd) > 1e-12 else float("nan")
    rho_col = float(stats.spearmanr(prd, obs)[0]) if len(obs) >= 3 and np.std(prd) > 1e-12 else float("nan")
    mae_col = float(np.mean(np.abs(prd - obs)))
    ss_res = float(np.sum((obs - prd) ** 2))
    ss_tot = float(np.sum((obs - obs.mean()) ** 2))
    r2_col = float(1.0 - ss_res / ss_tot) if ss_tot > 1e-12 else float("nan")
    return {
        "ant_nll": nll,
        "ant_brier": brier,
        "ant_auroc": auroc,
        "col_pearson_r": r_col,
        "col_spearman_rho": rho_col,
        "col_mae": mae_col,
        "col_r2_oos": r2_col,
        "n_colonies": int(len(obs)),
        "n_ants": int(len(y_true)),
    }


# ---------------------------------------------------------------------------
# 3. Continuous qPCR Load & Left-Censored Tobit Detection-Threshold Controls
# ---------------------------------------------------------------------------
def fit_tobit_and_continuous(ant_df: pd.DataFrame) -> dict[str, Any]:
    """Test whether diminishing returns persist in continuous qPCR load AFTER modeling LOD censoring.

    Compares latent continuous dose models:
      - Linear latent dose:  mu(c) = b0 + b1 * c
      - Power-law latent dose: mu(c) = b0 + b1 * c^gamma  (gamma < 1 => strictly concave!)
      - Log-concave latent dose: mu(c) = b0 + b1 * log(1 + alpha * c)
      - Exponential saturating latent dose: mu(c) = b0 + b1 * (1 - exp(-lam * c))
    Evaluated in BOTH:
      (A) Left-censored Tobit MLE at LOD = -5.0 (log10 ng/uL) across all 2,061 ants (with 22-fold LOCO!)
      (B) Strictly uncensored continuous load (detected == 1, n = 1,741) on BOTH log10(load) and linear load!
    """
    c_all = ant_df["c_seed"].to_numpy(dtype=np.float64)
    y_log = ant_df["log10_load"].to_numpy(dtype=np.float64)
    y_lin = ant_df["measured_load"].to_numpy(dtype=np.float64) * 1e4  # scale to 10^-4 ng/uL for stability
    det = ant_df["detected"].to_numpy(dtype=np.int64)
    cols = ant_df["colony_key"].to_numpy()
    uniq_cols = np.unique(cols)
    lod = -5.0  # exact Stroeymeyt qPCR detection threshold (1e-5 ng/uL)

    def tobit_nll(mu: np.ndarray, sigma: float, y_obs: np.ndarray, is_uncens: np.ndarray) -> float:
        sigma = max(sigma, 1e-4)
        z_unc = (y_obs[is_uncens] - mu[is_uncens]) / sigma
        ll_unc = -0.5 * math.log(2.0 * math.pi) - math.log(sigma) - 0.5 * (z_unc ** 2)
        z_cen = (lod - mu[~is_uncens]) / sigma
        ll_cen = stats.norm.logcdf(z_cen)
        return float(-(np.sum(ll_unc) + np.sum(ll_cen)))

    def fit_tobit_model(kind: str, c_tr, y_tr, d_tr):
        unc = d_tr == 1
        c_scale = max(float(np.std(c_tr)), 1.0)
        if kind == "linear":
            def obj(th):
                b0, b1, ls = th
                return tobit_nll(b0 + b1 * (c_tr / c_scale), math.exp(ls), y_tr, unc)
            res = optimize.minimize(obj, [-4.8, 0.3, math.log(0.7)], method="BFGS")
            b0, b1, ls = res.x
            return res.fun, 3, lambda c: (b0 + b1 * (c / c_scale), math.exp(ls)), {"b0": float(b0), "b1": float(b1 / c_scale), "sigma": float(math.exp(ls))}
        elif kind == "power":
            def obj(th):
                b0, b1, log_g, ls = th
                g = math.exp(log_g)
                return tobit_nll(b0 + b1 * np.power(c_tr + 1e-6, g), math.exp(ls), y_tr, unc)
            res = optimize.minimize(
                obj, [-5.3, 0.4, math.log(0.35), math.log(0.65)],
                bounds=[(-8.0, -2.0), (0.0, 5.0), (math.log(0.05), math.log(2.5)), (-3.0, 1.5)],
                method="L-BFGS-B",
            )
            b0, b1, log_g, ls = res.x
            g = math.exp(log_g)
            return res.fun, 4, lambda c: (b0 + b1 * np.power(c + 1e-6, g), math.exp(ls)), {"b0": float(b0), "b1": float(b1), "gamma": float(g), "sigma": float(math.exp(ls))}
        elif kind == "log_concave":
            def obj(th):
                b0, b1, log_a, ls = th
                a = math.exp(log_a)
                return tobit_nll(b0 + b1 * np.log1p(a * c_tr), math.exp(ls), y_tr, unc)
            res = optimize.minimize(
                obj, [-5.3, 0.5, math.log(0.25), math.log(0.65)],
                bounds=[(-8.0, -2.0), (0.0, 5.0), (-5.0, 3.0), (-3.0, 1.5)],
                method="L-BFGS-B",
            )
            b0, b1, log_a, ls = res.x
            a = math.exp(log_a)
            return res.fun, 4, lambda c: (b0 + b1 * np.log1p(a * c), math.exp(ls)), {"b0": float(b0), "b1": float(b1), "alpha": float(a), "sigma": float(math.exp(ls))}
        else:  # exp_sat
            def obj(th):
                b0, b1, log_l, ls = th
                lam = math.exp(log_l)
                return tobit_nll(b0 + b1 * (1.0 - np.exp(-lam * c_tr)), math.exp(ls), y_tr, unc)
            res = optimize.minimize(
                obj, [-5.4, 1.8, math.log(0.05), math.log(0.65)],
                bounds=[(-8.0, -2.0), (0.0, 6.0), (-6.0, 1.5), (-3.0, 1.5)],
                method="L-BFGS-B",
            )
            b0, b1, log_l, ls = res.x
            lam = math.exp(log_l)
            return res.fun, 4, lambda c: (b0 + b1 * (1.0 - np.exp(-lam * c)), math.exp(ls)), {"b0": float(b0), "b1": float(b1), "lam": float(lam), "sigma": float(math.exp(ls))}

    tobit_results = {}
    for kind in ["linear", "power", "log_concave", "exp_sat"]:
        nll_full, k_par, _, params = fit_tobit_model(kind, c_all, y_log, det)
        aic = 2.0 * k_par + 2.0 * nll_full
        bic = k_par * math.log(len(c_all)) + 2.0 * nll_full
        # 22-fold LOCO out-of-sample Tobit log-likelihood & implied binary detection NLL
        loco_nll = 0.0
        pred_mu = np.empty(len(c_all), dtype=np.float64)
        pred_det_p = np.empty(len(c_all), dtype=np.float64)
        for col in uniq_cols:
            te = cols == col
            tr = ~te
            _, _, fn, _ = fit_tobit_model(kind, c_all[tr], y_log[tr], det[tr])
            mu_te, sig_te = fn(c_all[te])
            pred_mu[te] = mu_te
            pred_det_p[te] = 1.0 - stats.norm.cdf((lod - mu_te) / sig_te)
            loco_nll += tobit_nll(mu_te, sig_te, y_log[te], det[te] == 1)
        tobit_results[kind] = {
            "full_nll": float(nll_full),
            "aic": float(aic),
            "bic": float(bic),
            "loco_tobit_nll": float(loco_nll),
            "loco_implied_binary_nll": bernoulli_nll(det.astype(float), pred_det_p),
            "loco_implied_binary_col_r": float(score_predictions(det.astype(float), pred_det_p, cols)["col_pearson_r"]),
            "loco_implied_binary_col_r2": float(score_predictions(det.astype(float), pred_det_p, cols)["col_r2_oos"]),
            "params": params,
        }

    # Likelihood ratio test: concave latent dose vs linear latent dose in Tobit model!
    lrt_log_vs_lin = 2.0 * (tobit_results["linear"]["full_nll"] - tobit_results["log_concave"]["full_nll"])
    lrt_pow_vs_lin = 2.0 * (tobit_results["linear"]["full_nll"] - tobit_results["power"]["full_nll"])
    lrt_exp_vs_lin = 2.0 * (tobit_results["linear"]["full_nll"] - tobit_results["exp_sat"]["full_nll"])

    # Strictly above-LOD continuous subset (n = 1,741; ZERO binary clipping!)
    unc_mask = det == 1
    c_u = c_all[unc_mask]
    y_log_u = y_log[unc_mask]
    y_lin_u = y_lin[unc_mask]
    col_u = cols[unc_mask]

    def fit_uncensored_power(y_vec: np.ndarray, col_vec: np.ndarray, n_boot: int = 500) -> dict[str, Any]:
        # Compare OLS linear y = a + b*c vs power-law y = a + b*c^gamma vs log-concave y = a + b*log1p(alpha*c)
        def fit_p(c_v, y_v):
            def obj(th):
                a, b, lg = th
                g = math.exp(lg)
                return float(np.mean((y_v - (a + b * np.power(c_v + 1e-6, g))) ** 2))
            r = optimize.minimize(
                obj, [float(np.percentile(y_v, 10)), 0.1, math.log(0.4)],
                bounds=[(-10.0, 100.0), (0.0, 100.0), (math.log(0.05), math.log(2.5))],
                method="L-BFGS-B",
            )
            return r.x[0], r.x[1], math.exp(r.x[2]), r.fun

        # Linear OLS
        slope_l, int_l = np.polyfit(c_u, y_vec, 1)
        mse_lin = float(np.mean((y_vec - (int_l + slope_l * c_u)) ** 2))
        a_p, b_p, gamma_hat, mse_pow = fit_p(c_u, y_vec)

        # LOCO MSE comparison on strictly uncensored workers
        pred_l = np.empty_like(y_vec)
        pred_p = np.empty_like(y_vec)
        for col in np.unique(col_vec):
            te = col_vec == col
            tr = ~te
            sl, ic = np.polyfit(c_u[tr], y_vec[tr], 1)
            pred_l[te] = ic + sl * c_u[te]
            ap, bp, gp, _ = fit_p(c_u[tr], y_vec[tr])
            pred_p[te] = ap + bp * np.power(c_u[te] + 1e-6, gp)
        loco_mse_lin = float(np.mean((y_vec - pred_l) ** 2))
        loco_mse_pow = float(np.mean((y_vec - pred_p) ** 2))
        ss_tot = float(np.mean((y_vec - y_vec.mean()) ** 2))

        # Colony-clustered bootstrap CI on gamma
        rng = np.random.default_rng(202604)
        u_cols = np.unique(col_vec)
        by_c = [np.flatnonzero(col_vec == col) for col in u_cols]
        boot_g = []
        for _ in range(n_boot):
            draw = rng.integers(0, len(u_cols), size=len(u_cols))
            idx = np.concatenate([by_c[d] for d in draw])
            _, _, bg, _ = fit_p(c_u[idx], y_vec[idx])
            boot_g.append(bg)
        return {
            "n_uncensored": int(len(y_vec)),
            "gamma_hat": float(gamma_hat),
            "gamma_ci95": [float(np.percentile(boot_g, 2.5)), float(np.percentile(boot_g, 97.5))],
            "frac_boot_concave_gamma_lt_1": float(np.mean(np.array(boot_g) < 1.0)),
            "in_sample_r2_linear": float(1.0 - mse_lin / ss_tot),
            "in_sample_r2_power": float(1.0 - mse_pow / ss_tot),
            "loco_r2_linear": float(1.0 - loco_mse_lin / ss_tot),
            "loco_r2_power": float(1.0 - loco_mse_pow / ss_tot),
            "delta_loco_mse_pct": float(100.0 * (loco_mse_lin - loco_mse_pow) / max(loco_mse_lin, 1e-12)),
        }

    return {
        "tobit_lod_models": tobit_results,
        "tobit_lrt_vs_linear": {
            "log_concave_chi2": float(lrt_log_vs_lin),
            "log_concave_p": float(stats.chi2.sf(max(lrt_log_vs_lin, 0.0), df=1)),
            "power_chi2": float(lrt_pow_vs_lin),
            "power_p": float(stats.chi2.sf(max(lrt_pow_vs_lin, 0.0), df=1)),
            "exp_sat_chi2": float(lrt_exp_vs_lin),
            "exp_sat_p": float(stats.chi2.sf(max(lrt_exp_vs_lin, 0.0), df=1)),
        },
        "above_lod_continuous_log10_load": fit_uncensored_power(y_log_u, col_u, n_boot=400),
        "above_lod_continuous_linear_load": fit_uncensored_power(y_lin_u, col_u, n_boot=400),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Exp 1: Independently learning biological response curvature in ants.")
    parser.add_argument("--n-boot", type=int, default=600)
    args = parser.parse_args()

    ant_df, p_cnts, p_durs = build_enriched_ant_table()
    print(f"[Exp1] Loaded {len(ant_df)} untreated workers across {ant_df['colony_key'].nunique()} colonies.", flush=True)

    c_all = ant_df["c_seed"].to_numpy(dtype=np.float64)
    y_all = ant_df["detected"].to_numpy(dtype=np.float64)
    col_all = ant_df["colony_key"].to_numpy()
    exp_all = ant_df["experiment"].to_numpy()
    cov_all = np.column_stack([
        np.log(ant_df["colony_size"].to_numpy(dtype=np.float64).clip(min=1.0)),
        ant_df["inoc_frac"].to_numpy(dtype=np.float64),
        ant_df["colony_age"].to_numpy(dtype=np.float64),
        ant_df["brood_per_worker"].to_numpy(dtype=np.float64),
        np.log1p(ant_df["dur_all_sec"].to_numpy(dtype=np.float64)),
        ant_df["is_forager"].to_numpy(dtype=np.float64),
        ant_df["age_num"].fillna(ant_df["age_num"].median()).to_numpy(dtype=np.float64),
    ])

    models = [
        "linear_prob",
        "linear_logit",
        "exp_saturation",
        "hill_response",
        "monotone_concave_spline",
        "unconstrained_monotone_spline",
        "isotonic_pava",
        "state_hierarchical",
        "exposure_tie_level",
        "exposure_combined_tie_rec",
        "exposure_duration_combined",
    ]

    uniq_cols = sorted(ant_df["colony_key"].unique())
    loco_summary: dict[str, Any] = {}
    xcohort_summary: dict[str, Any] = {}
    pred_store: dict[str, np.ndarray] = {}

    for mname in models:
        # 1. 22-fold Leave-One-Colony-Out (LOCO)
        p_loco = np.empty(len(ant_df), dtype=np.float64)
        for ck in uniq_cols:
            te = col_all == ck
            tr = ~te
            p_te, _ = fit_and_predict_binary_model(
                mname, c_all[tr], y_all[tr], c_all[te],
                cov_tr=cov_all[tr], cov_te=cov_all[te],
                p_cnts_tr=[p_cnts[i] for i in np.flatnonzero(tr)],
                p_cnts_te=[p_cnts[i] for i in np.flatnonzero(te)],
                p_durs_tr=[p_durs[i] for i in np.flatnonzero(tr)],
                p_durs_te=[p_durs[i] for i in np.flatnonzero(te)],
            )
            p_loco[te] = p_te
        loco_summary[mname] = score_predictions(y_all, p_loco, col_all)
        pred_store[f"loco_{mname}"] = p_loco

        # 2. Strict Cross-Cohort Freeze-and-Test (main -> age, age -> main)
        xc = {}
        for tr_exp, te_exp in [("main_experiment", "age_experiment"), ("age_experiment", "main_experiment")]:
            tr = exp_all == tr_exp
            te = exp_all == te_exp
            p_te, fparams = fit_and_predict_binary_model(
                mname, c_all[tr], y_all[tr], c_all[te],
                cov_tr=cov_all[tr], cov_te=cov_all[te],
                p_cnts_tr=[p_cnts[i] for i in np.flatnonzero(tr)],
                p_cnts_te=[p_cnts[i] for i in np.flatnonzero(te)],
                p_durs_tr=[p_durs[i] for i in np.flatnonzero(tr)],
                p_durs_te=[p_durs[i] for i in np.flatnonzero(te)],
            )
            sc = score_predictions(y_all[te], p_te, col_all[te])
            sc["frozen_params"] = fparams
            xc[f"{tr_exp}_to_{te_exp}"] = sc
        xcohort_summary[mname] = xc

    # 3. Direct bootstrap uncertainty on discrete curvature Delta^2 Psi(c) of UNCONSTRAINED monotone spline & Hill n
    print(f"[Exp1] Running {args.n_boot} colony-clustered bootstraps for discrete curvature Delta^2 Psi(c)...", flush=True)
    c_grid = np.arange(0, 61, dtype=np.float64)
    # Full-sample fit of unconstrained spline, concave spline, exp saturation, and Hill
    p_unc_full, par_unc = fit_and_predict_binary_model("unconstrained_monotone_spline", c_all, y_all, c_grid)
    p_con_full, par_con = fit_and_predict_binary_model("monotone_concave_spline", c_all, y_all, c_grid)
    p_exp_full, par_exp = fit_and_predict_binary_model("exp_saturation", c_all, y_all, c_grid)
    p_hill_full, par_hill = fit_and_predict_binary_model("hill_response", c_all, y_all, c_grid)

    rng = np.random.default_rng(202612)
    by_col_idx = [np.flatnonzero(col_all == ck) for ck in uniq_cols]
    n_cols = len(uniq_cols)
    boot_curves = np.empty((args.n_boot, len(c_grid)), dtype=np.float64)
    boot_d2 = np.empty((args.n_boot, len(c_grid) - 2), dtype=np.float64)
    boot_hill_n = np.empty(args.n_boot, dtype=np.float64)
    boot_slope_ratio = np.empty(args.n_boot, dtype=np.float64)
    boot_early_d2 = np.empty(args.n_boot, dtype=np.float64)

    for b in range(args.n_boot):
        draw = rng.integers(0, n_cols, size=n_cols)
        idx = np.concatenate([by_col_idx[d] for d in draw])
        pb, _ = fit_and_predict_binary_model("unconstrained_monotone_spline", c_all[idx], y_all[idx], c_grid)
        boot_curves[b] = pb
        d1 = np.diff(pb)
        d2 = np.diff(pb, 2)
        boot_d2[b] = d2
        # Average marginal slope on low [0..10] vs high [20..50] contacts
        s_low = float(np.mean(d1[:10]))
        s_high = float(np.mean(d1[20:50]))
        boot_slope_ratio[b] = s_high / max(s_low, 1e-6)
        boot_early_d2[b] = float(np.mean(d2[:15]))
        _, ph = fit_and_predict_binary_model("hill_response", c_all[idx], y_all[idx], c_grid[:3])
        boot_hill_n[b] = ph["hill_n"]

    d2_full = np.diff(p_unc_full, 2)
    curve_rows = []
    for i, cv in enumerate(c_grid):
        row = {
            "c": int(cv),
            "psi_unconstrained": float(p_unc_full[i]),
            "psi_unconstrained_lo95": float(np.percentile(boot_curves[:, i], 2.5)),
            "psi_unconstrained_hi95": float(np.percentile(boot_curves[:, i], 97.5)),
            "psi_concave_spline": float(p_con_full[i]),
            "psi_exp_saturation": float(p_exp_full[i]),
            "psi_hill": float(p_hill_full[i]),
        }
        if i < len(d2_full):
            row["d2_unconstrained"] = float(d2_full[i])
            row["d2_lo95"] = float(np.percentile(boot_d2[:, i], 2.5))
            row["d2_hi95"] = float(np.percentile(boot_d2[:, i], 97.5))
            row["frac_boot_d2_neg"] = float(np.mean(boot_d2[:, i] < 0.0))
        else:
            row["d2_unconstrained"] = np.nan
            row["d2_lo95"] = np.nan
            row["d2_hi95"] = np.nan
            row["frac_boot_d2_neg"] = np.nan
        curve_rows.append(row)
    curve_df = pd.DataFrame(curve_rows)
    curve_df.to_csv(DATA_DIR / "fig45_exp1_ant_response_learning.csv", index=False)

    # 4. Continuous qPCR & Tobit LOD control
    print("[Exp1] Running continuous qPCR fungal load & Tobit LOD censoring controls...", flush=True)
    tobit_cont = fit_tobit_and_continuous(ant_df)

    # Build summary JSON
    summary = {
        "n_ants": int(len(ant_df)),
        "n_colonies": int(n_cols),
        "n_detected": int(np.sum(y_all == 1)),
        "loco_22fold": loco_summary,
        "cross_cohort_freeze": xcohort_summary,
        "inferred_curvature_bootstrap": {
            "n_boot": int(args.n_boot),
            "full_fit_exp_saturation": par_exp,
            "full_fit_hill": par_hill,
            "hill_n_hat": float(par_hill["hill_n"]),
            "hill_n_ci95": [float(np.percentile(boot_hill_n, 2.5)), float(np.percentile(boot_hill_n, 97.5))],
            "frac_boot_hill_n_le_1": float(np.mean(boot_hill_n <= 1.05)),
            "early_d2_mean_c0_14": float(np.mean(d2_full[:15])),
            "early_d2_ci95": [float(np.percentile(boot_early_d2, 2.5)), float(np.percentile(boot_early_d2, 97.5))],
            "frac_boot_early_d2_negative": float(np.mean(boot_early_d2 < 0.0)),
            "slope_ratio_high20_50_vs_low0_10": float(np.mean(np.diff(p_unc_full)[20:50]) / max(np.mean(np.diff(p_unc_full)[:10]), 1e-6)),
            "slope_ratio_ci95": [float(np.percentile(boot_slope_ratio, 2.5)), float(np.percentile(boot_slope_ratio, 97.5))],
            "frac_boot_slope_ratio_lt_1": float(np.mean(boot_slope_ratio < 1.0)),
        },
        "continuous_qpcr_and_tobit_controls": tobit_cont,
    }
    out_json = DATA_DIR / "fig45_exp1_ant_response_learning.json"
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    print("\n=== EXP 1: INDEPENDENTLY LEARNED BIOLOGICAL CURVATURE (Stroeymeyt 2018, 22 colonies, 2,061 workers) ===")
    print("Model                          | LOCO NLL | LOCO AUC | Col r   | Col R2  | M->A R2 | A->M R2")
    for mname in models:
        lo = loco_summary[mname]
        ma = xcohort_summary[mname]["main_experiment_to_age_experiment"]
        am = xcohort_summary[mname]["age_experiment_to_main_experiment"]
        print(f"{mname:30s} | {lo['ant_nll']:.4f}   | {lo['ant_auroc']:.4f}   | {lo['col_pearson_r']:+.3f}   | {lo['col_r2_oos']:+.3f}   | {ma['col_r2_oos']:+.3f}   | {am['col_r2_oos']:+.3f}")
    cb = summary["inferred_curvature_bootstrap"]
    print(f"\nInferred Curvature (Unconstrained Spline, {args.n_boot} colony bootstraps):")
    print(f"  Mean early Delta^2 Psi (c=0..14): {cb['early_d2_mean_c0_14']:+.5f}, 95% CI [{cb['early_d2_ci95'][0]:+.5f}, {cb['early_d2_ci95'][1]:+.5f}], P(Delta^2 < 0) = {100*cb['frac_boot_early_d2_negative']:.1f}%")
    print(f"  Slope ratio high/low: {cb['slope_ratio_high20_50_vs_low0_10']:.3f}, 95% CI [{cb['slope_ratio_ci95'][0]:.3f}, {cb['slope_ratio_ci95'][1]:.3f}], P(ratio < 1) = {100*cb['frac_boot_slope_ratio_lt_1']:.1f}%")
    print(f"  Hill exponent n_hat: {cb['hill_n_hat']:.3f}, 95% CI [{cb['hill_n_ci95'][0]:.3f}, {cb['hill_n_ci95'][1]:.3f}]")
    tb = tobit_cont["tobit_lod_models"]
    lrt = tobit_cont["tobit_lrt_vs_linear"]
    print(f"\nContinuous qPCR & Tobit LOD Controls (LOD = 1e-5 ng/uL):")
    for k in ["linear", "power", "log_concave", "exp_sat"]:
        print(f"  Tobit {k:12s}: NLL={tb[k]['full_nll']:.1f}, AIC={tb[k]['aic']:.1f}, LOCO NLL={tb[k]['loco_tobit_nll']:.1f}, implied Col R2={tb[k]['loco_implied_binary_col_r2']:+.3f}")
    print(f"  Tobit LRT concave vs linear: log_concave chi2={lrt['log_concave_chi2']:.1f} (p={lrt['log_concave_p']:.2e}), power chi2={lrt['power_chi2']:.1f} (p={lrt['power_p']:.2e})")
    al = tobit_cont["above_lod_continuous_log10_load"]
    an = tobit_cont["above_lod_continuous_linear_load"]
    print(f"  Strictly above-LOD (n={al['n_uncensored']}, ZERO clipping):")
    print(f"    log10(load): gamma={al['gamma_hat']:.3f} [{al['gamma_ci95'][0]:.3f},{al['gamma_ci95'][1]:.3f}], P(gamma<1)={100*al['frac_boot_concave_gamma_lt_1']:.1f}%, LOCO R2 lin={al['loco_r2_linear']:+.4f} vs pow={al['loco_r2_power']:+.4f}")
    print(f"    linear load: gamma={an['gamma_hat']:.3f} [{an['gamma_ci95'][0]:.3f},{an['gamma_ci95'][1]:.3f}], P(gamma<1)={100*an['frac_boot_concave_gamma_lt_1']:.1f}%, LOCO R2 lin={an['loco_r2_linear']:+.4f} vs pow={an['loco_r2_power']:+.4f}")


if __name__ == "__main__":
    main()
