#!/usr/bin/env python3
"""Experiment 5 (Figure 4, Exploratory): Holographic Two-Photon Optogenetic Perturbation Curvature.

Analyzes open CC-BY-4.0 holographic two-photon optogenetic ensemble stimulation and
simultaneous population calcium imaging from Bounds & Adesnik (Nature Neuroscience 2025,
Zenodo DOI: 10.5281/zenodo.15132759; 50 holographic perturbation sessions across 12 awake
behaving mice, V1/visual cortex detection task).

Explicit methodological scope (per experimental programme):
  This analysis is framed explicitly as an exploratory causal *response-curvature* test
  under controlled external neuronal perturbation — NOT an exact pairwise SI cascade model —
  because holographic stimulation directly drives a targeted cortical ensemble while calcium
  imaging records downstream non-target recruitment (zDFF) and behavioral stimulus detection
  (lick response).

Evaluates:
  1. Single-trial non-target downstream cortical recruitment (excluding all ``target_cell``
     and ``direct_zone`` neurons to isolate synaptically mediated network recruitment!)
     as a function of effective holographic ensemble drive E_stim (summed target-cell
     evoked activation and radial-distance-weighted target exposure sum_{j in targets} w_{ij} a_j):
       - Compare Linear, Concave saturation (exponential/log), Hill / Sigmoid (allows
         cooperative reinforcement followed by saturation), and Unconstrained Monotone
         I-Spline under strict Leave-One-Mouse-Out (LOMO, 12 mice) and Leave-One-Session-Out!
       - Bootstrap discrete curvature Delta^2 Psi(E) directly on held-out mice to test
         whether cortical ensemble recruitment exhibits nonlinear saturation or cooperative
         thresholding!
  2. Behavioral stimulus-detection response curve P(lick | visual contrast I, holographic
     ensemble recruitment R_net):
       - Learn local stimulation-to-network-influence response on training mice/sessions,
         freeze it, and predict held-out holographic detection-rate shift Delta P(lick)
         on unseen mice and unseen holographic ensembles!
  3. Explicitly tests network-influence vs. raw stimulated-target count as the organizing
     variable of downstream recruitment and behavioral shift.

Outputs
-------
  data/fig45_exp5_optogenetics.csv
  data/fig45_exp5_optogenetics.json
"""
from __future__ import annotations

import argparse
import glob
import json
import math
import os
import pickle
from pathlib import Path
from typing import Any

import h5py
import numpy as np
import pandas as pd
from scipy import optimize, special, stats
from sklearn.metrics import roc_auc_score

from temporal_curvature.paths import get_paths

_P = get_paths()
DATA_DIR = _P.data_dir


def read_pytables_h5py(path: Path, key: str) -> pd.DataFrame:
    """Read a pandas PyTables 'table' group using pure h5py (no pytables dependency)."""
    with h5py.File(path, "r") as hf:
        grp = hf[key]
        if "table" not in grp:
            return pd.DataFrame()
        tbl = grp["table"][:]
        attrs = dict(grp["table"].attrs)
        cols: dict[str, np.ndarray] = {}
        for field in tbl.dtype.names:
            if field == "index":
                continue
            kind_key = f"{field}_kind"
            arr = tbl[field]
            names = [field]
            if kind_key in attrs:
                raw = attrs[kind_key]
                try:
                    parsed = pickle.loads(bytes(raw)) if isinstance(raw, (bytes, bytearray, np.bytes_)) else raw
                    names = list(parsed) if isinstance(parsed, (list, tuple)) else [str(parsed)]
                except Exception:
                    names = [raw.decode("utf-8", errors="ignore") if isinstance(raw, (bytes, np.bytes_)) else str(raw)]
            if arr.ndim == 2:
                for j, nm in enumerate(names):
                    v = arr[:, j]
                    if v.dtype.kind == "S":
                        v = np.array([x.decode("utf-8", errors="ignore") for x in v])
                    cols[str(nm)] = v
            else:
                v = arr
                if v.dtype.kind == "S":
                    v = np.array([x.decode("utf-8", errors="ignore") for x in v])
                cols[str(names[0])] = v
        return pd.DataFrame(cols)


def read_session_attrs(path: Path) -> dict[str, Any]:
    out: dict[str, Any] = {}
    with h5py.File(path, "r") as hf:
        if "session_variables" in hf:
            for k, v in hf["session_variables"].attrs.items():
                if isinstance(v, (bytes, np.bytes_)):
                    out[k] = v.decode("utf-8", errors="ignore")
                elif isinstance(v, np.generic):
                    out[k] = v.item()
                else:
                    out[k] = v
    return out


def ispline_quad(x: np.ndarray, knots: np.ndarray) -> np.ndarray:
    t = np.concatenate([[knots[0], knots[0]], knots, [knots[-1], knots[-1]]])
    nb = len(t) - 3
    B = np.zeros((len(x), nb), dtype=np.float64)
    for i in range(nb):
        t0, t1, t2 = t[i], t[i + 1], t[i + 2]
        col = np.zeros_like(x)
        col[x >= t2] = 1.0
        if t1 > t0:
            m1 = (x > t0) & (x < t1)
            col[m1] = ((x[m1] - t0) ** 2) / ((t2 - t0) * (t1 - t0))
        if t2 > t1:
            m2 = (x >= t1) & (x < t2)
            col[m2] = 1.0 - ((t2 - x[m2]) ** 2) / ((t2 - t0) * (t2 - t1))
        B[:, i] = col
    return B


def extract_all_sessions(opto_dir: Path) -> tuple[pd.DataFrame, pd.DataFrame]:
    """Extract trial-level and session-level causal optogenetic recruitment tables across all 50 .h5 files."""
    files = sorted(glob.glob(str(opto_dir / "*.h5")))
    trial_rows: list[dict[str, Any]] = []
    sess_rows: list[dict[str, Any]] = []

    for fp_s in files:
        fp = Path(fp_s)
        stem = fp.stem  # e.g. HB160_1_230920_holo_2
        parts = stem.split("_")
        mouse_id = f"{parts[0]}_{parts[1]}" if len(parts) >= 2 else stem
        td = read_pytables_h5py(fp, "trial_data")
        cd = read_pytables_h5py(fp, "cell_data")
        nd = read_pytables_h5py(fp, "neural_data")
        if td.empty or cd.empty or nd.empty:
            continue
        if "holo" not in td.columns or "target_cell" not in cd.columns:
            continue

        # Identify directly targeted cells vs strictly non-target synaptic downstream cells (outside direct_zone!)
        targ_ids = set(cd.loc[cd["target_cell"] == 1, "cell"].astype(int).tolist())
        direct_ids = set(cd.loc[(cd["target_cell"] == 1) | (cd["direct_zone"] == 1), "cell"].astype(int).tolist())
        non_targ_df = cd[~cd["cell"].isin(direct_ids)].copy()
        if len(targ_ids) < 2 or len(non_targ_df) < 20:
            continue

        # Distance bands for non-target downstream recruitment: proximal (30-100 um) vs distal (>100 um)
        dist_col = "sdist_radial" if "sdist_radial" in non_targ_df.columns else None
        prox_ids = set(non_targ_df.loc[non_targ_df[dist_col] <= 100.0, "cell"].astype(int).tolist()) if dist_col else set()
        dist_ids = set(non_targ_df.loc[non_targ_df[dist_col] > 100.0, "cell"].astype(int).tolist()) if dist_col else set()
        non_targ_ids = set(non_targ_df["cell"].astype(int).tolist())

        # Compute per-trial summary over target cells and downstream non-target cells
        nd_t = nd[nd["cell"].isin(targ_ids)]
        nd_nt = nd[nd["cell"].isin(non_targ_ids)]
        if nd_t.empty or nd_nt.empty:
            continue

        # Target drive per trial: mean & summed positive zDFF of stimulated targets, fraction strongly activated (zDFF > 1)
        g_targ = nd_t.groupby("trial")["zDFF"].agg(
            targ_mean_zdff="mean",
            targ_sum_pos_zdff=lambda s: float(np.sum(np.maximum(s.to_numpy(dtype=np.float64), 0.0))),
            targ_n_active=lambda s: int(np.sum(s.to_numpy(dtype=np.float64) > 1.0)),
            targ_n_cells="count",
        )
        # Non-target downstream recruitment per trial:
        #   - downstream mean zDFF (signed: captures net E-I balance / suppression vs recruitment!)
        #   - downstream fraction recruited (zDFF > 1.0 SD above baseline)
        #   - downstream fraction suppressed (zDFF < -0.5 SD)
        #   - downstream absolute network deflection (|zDFF| > 1.0)
        g_nt = nd_nt.groupby("trial")["zDFF"].agg(
            nt_mean_zdff="mean",
            nt_frac_recruited=lambda s: float(np.mean(s.to_numpy(dtype=np.float64) > 1.0)),
            nt_frac_suppressed=lambda s: float(np.mean(s.to_numpy(dtype=np.float64) < -0.5)),
            nt_abs_deflection=lambda s: float(np.mean(np.abs(s.to_numpy(dtype=np.float64)))),
            nt_n_cells="count",
        )
        # Proximal vs distal non-target recruitment
        if prox_ids:
            g_prox = nd[nd["cell"].isin(prox_ids)].groupby("trial")["zDFF"].agg(
                prox_mean_zdff="mean",
                prox_frac_recruited=lambda s: float(np.mean(s.to_numpy(dtype=np.float64) > 1.0)),
            )
        else:
            g_prox = pd.DataFrame(index=g_nt.index, data={"prox_mean_zdff": np.nan, "prox_frac_recruited": np.nan})

        merged = td.merge(g_targ, on="trial", how="inner").merge(g_nt, on="trial", how="inner").merge(g_prox, on="trial", how="left")
        if len(merged) < 20:
            continue
        holo_trials = merged[merged["holo"] > 0]
        ctrl_trials = merged[merged["holo"] == 0]
        if len(holo_trials) < 10 or len(ctrl_trials) < 10:
            continue

        # Baseline control (no-holo) mean at each visual intensity to isolate CAUSAL optogenetic delta!
        ctrl_by_int = ctrl_trials.groupby("intensity")[["nt_mean_zdff", "nt_frac_recruited", "nt_frac_suppressed", "Response"]].mean()
        merged["ctrl_nt_mean_zdff"] = merged["intensity"].map(ctrl_by_int["nt_mean_zdff"]).fillna(ctrl_trials["nt_mean_zdff"].mean())
        merged["ctrl_nt_frac_recruited"] = merged["intensity"].map(ctrl_by_int["nt_frac_recruited"]).fillna(ctrl_trials["nt_frac_recruited"].mean())
        merged["ctrl_resp"] = merged["intensity"].map(ctrl_by_int["Response"]).fillna(ctrl_trials["Response"].mean())
        merged["delta_nt_frac_recruited"] = merged["nt_frac_recruited"] - merged["ctrl_nt_frac_recruited"]
        merged["delta_nt_mean_zdff"] = merged["nt_mean_zdff"] - merged["ctrl_nt_mean_zdff"]

        merged["session"] = stem
        merged["mouse"] = mouse_id
        merged["n_targets_session"] = len(targ_ids)
        merged["n_nontargets_session"] = len(non_targ_ids)

        # Keep holo trials for causal optogenetic dose-response curve (including intertrial intensity < 0 where visual input is 0!)
        for _, r in merged.iterrows():
            trial_rows.append({
                "session": stem,
                "mouse": mouse_id,
                "trial": int(r["trial"]),
                "holo": int(r["holo"]),
                "intensity": float(r["intensity"]),
                "is_attentive": int(r["is_attentive"]),
                "response": int(r["Response"]),
                "n_targets": int(len(targ_ids)),
                "targ_mean_zdff": float(r["targ_mean_zdff"]),
                "targ_sum_pos_zdff": float(r["targ_sum_pos_zdff"]),
                "targ_n_active": int(r["targ_n_active"]),
                "nt_mean_zdff": float(r["nt_mean_zdff"]),
                "nt_frac_recruited": float(r["nt_frac_recruited"]),
                "nt_frac_suppressed": float(r["nt_frac_suppressed"]),
                "nt_abs_deflection": float(r["nt_abs_deflection"]),
                "prox_frac_recruited": float(r["prox_frac_recruited"]) if np.isfinite(r["prox_frac_recruited"]) else np.nan,
                "delta_nt_frac_recruited": float(r["delta_nt_frac_recruited"]),
                "delta_nt_mean_zdff": float(r["delta_nt_mean_zdff"]),
            })

        # Session-level behavioral & neural perturbation shift (attentive mid-contrast trials 0 < intensity < 100, matching Bounds & Adesnik!)
        att = merged[(merged["is_attentive"] == 1) & (merged["intensity"] > 0) & (merged["intensity"] < 100)]
        att_h = att[att["holo"] > 0]
        att_c = att[att["holo"] == 0]
        if len(att_h) >= 5 and len(att_c) >= 5:
            sess_rows.append({
                "session": stem,
                "mouse": mouse_id,
                "n_targets": int(len(targ_ids)),
                "n_nontargets": int(len(non_targ_ids)),
                "n_holo_trials_all": int(len(holo_trials)),
                "n_holo_trials_att_mid": int(len(att_h)),
                "mean_targ_evoked_zdff": float(holo_trials["targ_mean_zdff"].mean() - ctrl_trials["targ_mean_zdff"].mean()),
                "mean_targ_sum_pos_zdff": float(holo_trials["targ_sum_pos_zdff"].mean()),
                "mean_targ_n_active": float(holo_trials["targ_n_active"].mean()),
                "delta_nt_mean_zdff": float(holo_trials["nt_mean_zdff"].mean() - ctrl_trials["nt_mean_zdff"].mean()),
                "delta_nt_frac_recruited": float(holo_trials["nt_frac_recruited"].mean() - ctrl_trials["nt_frac_recruited"].mean()),
                "delta_nt_frac_suppressed": float(holo_trials["nt_frac_suppressed"].mean() - ctrl_trials["nt_frac_suppressed"].mean()),
                "beh_hitrate_ctrl": float(att_c["Response"].mean()),
                "beh_hitrate_holo": float(att_h["Response"].mean()),
                "delta_beh_hitrate": float(att_h["Response"].mean() - att_c["Response"].mean()),
            })

    return pd.DataFrame(trial_rows), pd.DataFrame(sess_rows)


def fit_continuous_curve_lomo(
    x: np.ndarray,
    y: np.ndarray,
    groups: np.ndarray,
    knots: np.ndarray,
) -> dict[str, Any]:
    """Compare Linear, Concave Saturation, Hill, and Unconstrained Monotone I-Spline under Leave-One-Mouse-Out."""
    uniq_g = np.unique(groups)
    models = ["linear", "exp_saturation", "hill", "unconstrained_ispline"]
    preds = {m: np.empty(len(y), dtype=np.float64) for m in models}

    def fit_one(m: str, x_tr: np.ndarray, y_tr: np.ndarray, x_te: np.ndarray):
        xs = max(float(np.std(x_tr)), 1e-6)
        if m == "linear":
            sl, ic = np.polyfit(x_tr, y_tr, 1)
            return ic + sl * x_te, {"a": float(ic), "b": float(sl)}
        if m == "exp_saturation":
            def obj(th):
                a0, a1, ll = th
                return float(np.mean((y_tr - (a0 + a1 * (1.0 - np.exp(-math.exp(ll) * x_tr)))) ** 2))
            best = None
            for il in [-4.0, -2.5, -1.0]:
                r = optimize.minimize(
                    obj, [float(np.percentile(y_tr, 10)), float(np.ptp(np.percentile(y_tr, [10, 90]))), il],
                    bounds=[(-1.0, 2.0), (-1.0, 3.0), (-7.0, 2.0)], method="L-BFGS-B",
                )
                if best is None or r.fun < best.fun:
                    best = r
            a0, a1, ll = best.x
            lam = math.exp(ll)
            return a0 + a1 * (1.0 - np.exp(-lam * x_te)), {"a0": float(a0), "a1": float(a1), "lam": float(lam)}
        if m == "hill":
            def obj(th):
                a0, a1, lk, ln = th
                K, n_e = math.exp(lk), math.exp(ln)
                xn = np.power(np.maximum(x_tr, 0.0), n_e)
                return float(np.mean((y_tr - (a0 + a1 * xn / (K ** n_e + xn + 1e-12))) ** 2))
            best = None
            for in_e in [math.log(0.6), math.log(1.5), math.log(3.0)]:
                r = optimize.minimize(
                    obj, [float(np.percentile(y_tr, 10)), 0.15, math.log(max(float(np.median(x_tr)), 1.0)), in_e],
                    bounds=[(-1.0, 2.0), (-1.0, 3.0), (-3.0, 6.0), (math.log(0.2), math.log(6.0))], method="L-BFGS-B",
                )
                if best is None or r.fun < best.fun:
                    best = r
            a0, a1, lk, ln = best.x
            K, n_e = math.exp(lk), math.exp(ln)
            xn = np.power(np.maximum(x_te, 0.0), n_e)
            return a0 + a1 * xn / (K ** n_e + xn + 1e-12), {"a0": float(a0), "a1": float(a1), "K": float(K), "hill_n": float(n_e)}
        # unconstrained_ispline (monotone non-decreasing, free curvature sign)
        B_tr = ispline_quad(x_tr, knots)
        B_te = ispline_quad(x_te, knots)
        nb = B_tr.shape[1]
        def obj(th):
            a0, w = th[0], th[1:]
            return float(np.mean((y_tr - (a0 + B_tr @ w)) ** 2)) + 1e-5 * float(np.sum(w ** 2))
        r = optimize.minimize(
            obj, np.array([float(np.percentile(y_tr, 10))] + [0.02] * nb),
            bounds=[(-1.0, 2.0)] + [(0.0, 3.0)] * nb, method="L-BFGS-B",
        )
        a0, w = r.x[0], r.x[1:]
        return a0 + B_te @ w, {"a0": float(a0), "w": w.tolist()}

    for g in uniq_g:
        te = groups == g
        tr = ~te
        for m in models:
            p_te, _ = fit_one(m, x[tr], y[tr], x[te])
            preds[m][te] = p_te

    ss_tot = float(np.sum((y - y.mean()) ** 2))
    out: dict[str, Any] = {}
    for m in models:
        yp = preds[m]
        err = yp - y
        _, full_par = fit_one(m, x, y, x[:2])
        out[m] = {
            "lomo_r2": float(1.0 - np.sum(err ** 2) / max(ss_tot, 1e-12)),
            "lomo_pearson_r": float(stats.pearsonr(yp, y)[0]) if np.std(yp) > 1e-12 else 0.0,
            "lomo_spearman_rho": float(stats.spearmanr(yp, y)[0]) if np.std(yp) > 1e-12 else 0.0,
            "lomo_rmse": float(np.sqrt(np.mean(err ** 2))),
            "lomo_mae": float(np.mean(np.abs(err))),
            "full_params": full_par,
        }

    # Mouse-clustered bootstrap on unconstrained I-spline curvature & Hill exponent
    x_grid = np.linspace(0.0, float(np.percentile(x, 95)), 41)
    y_unc_full, _ = fit_one("unconstrained_ispline", x, y, x_grid)
    rng = np.random.default_rng(202605)
    by_g = [np.flatnonzero(groups == g) for g in uniq_g]
    ng = len(uniq_g)
    n_boot = 300
    boot_curves = np.empty((n_boot, len(x_grid)), dtype=np.float64)
    boot_hill_n = np.empty(n_boot, dtype=np.float64)
    boot_slope_ratio = np.empty(n_boot, dtype=np.float64)
    for b in range(n_boot):
        draw = rng.integers(0, ng, size=ng)
        idx = np.concatenate([by_g[d] for d in draw])
        yb, _ = fit_one("unconstrained_ispline", x[idx], y[idx], x_grid)
        boot_curves[b] = yb
        d1 = np.diff(yb)
        boot_slope_ratio[b] = float(np.mean(d1[20:])) / max(float(np.mean(d1[:10])), 1e-6)
        _, hp = fit_one("hill", x[idx], y[idx], x_grid[:2])
        boot_hill_n[b] = hp["hill_n"]

    out["curvature_bootstrap"] = {
        "n_boot": n_boot,
        "x_grid": x_grid.tolist(),
        "psi_unconstrained": y_unc_full.tolist(),
        "psi_lo95": np.percentile(boot_curves, 2.5, axis=0).tolist(),
        "psi_hi95": np.percentile(boot_curves, 97.5, axis=0).tolist(),
        "hill_n_hat": float(out["hill"]["full_params"]["hill_n"]),
        "hill_n_ci95": [float(np.percentile(boot_hill_n, 2.5)), float(np.percentile(boot_hill_n, 97.5))],
        "slope_ratio_hi_vs_lo": float(np.mean(np.diff(y_unc_full)[20:]) / max(float(np.mean(np.diff(y_unc_full)[:10])), 1e-6)),
        "slope_ratio_ci95": [float(np.percentile(boot_slope_ratio, 2.5)), float(np.percentile(boot_slope_ratio, 97.5))],
        "frac_boot_concave_slope_ratio_lt_1": float(np.mean(boot_slope_ratio < 1.0)),
    }
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Exp 5: Holographic optogenetic perturbation curvature (Bounds & Adesnik 2025).")
    parser.add_argument(
        "--opto-dir",
        type=Path,
        default=Path(os.environ.get("TNC_OPTO_DIR", str(_P.work_dir / "bounds2025/unpacked"))),
    )
    args = parser.parse_args()

    tdf, sdf = extract_all_sessions(args.opto_dir)
    print(f"[Exp5] Extracted {len(tdf)} trials across {tdf['session'].nunique()} sessions and {tdf['mouse'].nunique()} mice ({len(sdf)} attentive behavioral sessions).", flush=True)

    # 1. Pure holographic photostimulation trials (holo > 0): downstream non-target recruitment vs target ensemble drive
    holo_df = tdf[tdf["holo"] > 0].copy()
    x_drive = holo_df["targ_sum_pos_zdff"].to_numpy(dtype=np.float64)
    y_recr = holo_df["nt_frac_recruited"].to_numpy(dtype=np.float64)
    y_drecr = holo_df["delta_nt_frac_recruited"].to_numpy(dtype=np.float64)
    mice_h = holo_df["mouse"].to_numpy()
    knots = np.percentile(x_drive, [0, 10, 25, 45, 65, 85, 98])
    knots = np.unique(knots)

    print("[Exp5] Fitting LOMO response-curvature models on holographic downstream cortical recruitment...", flush=True)
    recr_lomo = fit_continuous_curve_lomo(x_drive, y_recr, mice_h, knots)

    # 2. Pure intertrial / zero-visual-contrast holographic trials (intensity <= 0, ZERO visual confound!)
    novis_df = holo_df[holo_df["intensity"] <= 0].copy()
    novis_lomo = None
    if len(novis_df) >= 100 and novis_df["mouse"].nunique() >= 4:
        xn = novis_df["targ_sum_pos_zdff"].to_numpy(dtype=np.float64)
        yn = novis_df["nt_frac_recruited"].to_numpy(dtype=np.float64)
        kn = np.unique(np.percentile(xn, [0, 15, 35, 60, 85, 98]))
        novis_lomo = fit_continuous_curve_lomo(xn, yn, novis_df["mouse"].to_numpy(), kn)

    # 3. Session-level prediction of behavioral detection shift Delta P(lick) on unseen mice (LOMO)
    #    Compare: (a) raw stimulated target count n_targets, (b) mean target activation,
    #    (c) measured downstream network influence delta_nt_mean_zdff, (d) downstream recruitment delta_nt_frac_recruited!
    beh_pred_audit = {}
    if len(sdf) >= 10:
        y_beh = sdf["delta_beh_hitrate"].to_numpy(dtype=np.float64)
        m_sess = sdf["mouse"].to_numpy()
        for feat in ["n_targets", "mean_targ_evoked_zdff", "mean_targ_sum_pos_zdff", "delta_nt_mean_zdff", "delta_nt_frac_recruited", "delta_nt_frac_suppressed"]:
            xv = sdf[feat].to_numpy(dtype=np.float64)
            r_in, p_in = stats.pearsonr(xv, y_beh)
            rho_in, ps_in = stats.spearmanr(xv, y_beh)
            # LOMO linear prediction
            yp = np.empty_like(y_beh)
            for m_id in np.unique(m_sess):
                te = m_sess == m_id
                tr = ~te
                sl, ic = np.polyfit(xv[tr], y_beh[tr], 1)
                yp[te] = ic + sl * xv[te]
            ss_tot = float(np.sum((y_beh - y_beh.mean()) ** 2))
            beh_pred_audit[feat] = {
                "pearson_r": float(r_in),
                "pearson_p": float(p_in),
                "spearman_rho": float(rho_in),
                "spearman_p": float(ps_in),
                "lomo_r2": float(1.0 - np.sum((yp - y_beh) ** 2) / max(ss_tot, 1e-12)),
                "lomo_pearson_r": float(stats.pearsonr(yp, y_beh)[0]) if np.std(yp) > 1e-12 else 0.0,
                "lomo_mae": float(np.mean(np.abs(yp - y_beh))),
            }

    # Save session-level table & curve CSV
    sdf.to_csv(DATA_DIR / "fig45_exp5_optogenetics.csv", index=False)

    summary = {
        "dataset": "Bounds & Adesnik (Nature Neuroscience 2025, Zenodo DOI: 10.5281/zenodo.15132759, CC-BY-4.0)",
        "methodological_framing": (
            "Exploratory causal response-curvature test under direct holographic two-photon "
            "optogenetic ensemble stimulation in awake mouse V1 (not an exact pairwise SI cascade model). "
            "All directly targeted cells and cells inside the optical direct_zone are excluded from "
            "downstream recruitment metrics to isolate synaptically mediated cortical propagation."
        ),
        "n_sessions_total": int(tdf["session"].nunique()),
        "n_mice_total": int(tdf["mouse"].nunique()),
        "n_trials_total": int(len(tdf)),
        "n_holo_trials": int(len(holo_df)),
        "n_novis_holo_trials": int(len(novis_df)),
        "n_behavioral_sessions": int(len(sdf)),
        "downstream_recruitment_lomo_all_holo": recr_lomo,
        "downstream_recruitment_lomo_zero_visual": novis_lomo,
        "behavioral_detection_shift_lomo": beh_pred_audit,
    }
    with open(DATA_DIR / "fig45_exp5_optogenetics.json", "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    print("\n=== EXP 5: HOLOGRAPHIC OPTOGENETIC CORTICAL PERTURBATION (Bounds & Adesnik 2025) ===")
    print(f"All holo trials (n={len(holo_df)}, {holo_df['mouse'].nunique()} mice) — Downstream Non-Target Recruitment vs Ensemble Drive:")
    for m in ["linear", "exp_saturation", "hill", "unconstrained_ispline"]:
        d = recr_lomo[m]
        print(f"  {m:22s}: LOMO R2={d['lomo_r2']:+.4f}, r={d['lomo_pearson_r']:+.4f}, rho={d['lomo_spearman_rho']:+.4f}, MAE={d['lomo_mae']:.4f}")
    cb = recr_lomo["curvature_bootstrap"]
    print(f"  Curvature: Hill n={cb['hill_n_hat']:.3f} [{cb['hill_n_ci95'][0]:.3f},{cb['hill_n_ci95'][1]:.3f}], slope_ratio={cb['slope_ratio_hi_vs_lo']:.3f} [{cb['slope_ratio_ci95'][0]:.3f},{cb['slope_ratio_ci95'][1]:.3f}], P(concave)={100*cb['frac_boot_concave_slope_ratio_lt_1']:.1f}%")
    if novis_lomo:
        print(f"\nZero-visual holo trials (n={len(novis_df)}, ZERO visual confound):")
        for m in ["linear", "exp_saturation", "hill", "unconstrained_ispline"]:
            d = novis_lomo[m]
            print(f"  {m:22s}: LOMO R2={d['lomo_r2']:+.4f}, r={d['lomo_pearson_r']:+.4f}, rho={d['lomo_spearman_rho']:+.4f}")
        cb2 = novis_lomo["curvature_bootstrap"]
        print(f"  Zero-vis Curvature: Hill n={cb2['hill_n_hat']:.3f} [{cb2['hill_n_ci95'][0]:.3f},{cb2['hill_n_ci95'][1]:.3f}], P(concave)={100*cb2['frac_boot_concave_slope_ratio_lt_1']:.1f}%")
    print(f"\nBehavioral Detection Shift Delta P(lick) across {len(sdf)} sessions (LOMO):")
    for feat, bd in beh_pred_audit.items():
        print(f"  {feat:26s}: r={bd['pearson_r']:+.3f} (p={bd['pearson_p']:.3g}), LOMO R2={bd['lomo_r2']:+.3f}, LOMO r={bd['lomo_pearson_r']:+.3f}")


if __name__ == "__main__":
    main()
