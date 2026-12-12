#!/usr/bin/env python3
"""Experiment 2 (Figure 4): Continuous Food Dissemination & State-Dependent Transfer in Ant Colonies.

Analyzes quantitative fluorescent-crop food dissemination and individual trophallactic
interactions from Greenwald, Baltiansky & Feinerman (eLife 2018, DOI: 10.7554/eLife.31730):
  - 1,156 timestamped individual trophallactic interactions across 3 Camponotus sanctus
    colonies (Experiments A, B, C; 12 tracked foragers, 160 distinct nestmate partners)
    with continuous donor crop load Q_j, recipient crop load Q_i, transferred food volume
    Delta Q_{ij}, colony satiation state S in [0, 1], and visit/interaction history.
  - 176 foraging-cycle records (elife-31730-fig4-data1-v3.xlsx) and 399 experimental
    satiation-manipulation cycles (elife-31730-fig4-data2-v3.xlsx).

Evaluates:
  1. Local interaction transfer mechanism Delta Q_{ij} = Psi(Q_j, Q_i, history) trained on:
       (a) Early interactions (hungry regime, Colony State < 0.50) -> tested on held-out late
           interactions (satiating regime, Colony State >= 0.50).
       (b) Strict Leave-One-Colony-Out (LOCO across Colonies A, B, C; explicitly reporting the
           N = 3 colony precision limitation).
  2. Compares 4 transfer models on identical held-out interactions:
       - M1 Fixed-response linear (constant transfer / donor-only linear; ignores recipient Q_i)
       - M2 Recipient-dependent saturation (depends on recipient empty capacity 1 - Q_i)
       - M3 Nonlinear donor-recipient state-dependent transfer Psi(Q_j, Q_i, group, history)
       - M4 Non-parametric smooth state-dependent model (polynomial/spline surface in Q_j, Q_i)
  3. Explicitly tests whether the fixed-response approximation breaks down as recipients become
     satiated (comparing early S < 0.5 vs. late S >= 0.5 error & bias) and whether introducing
     the measured recipient state Q_i restores out-of-sample predictive accuracy.
  4. Predicts held-out collective colony-level dissemination outcomes from frozen local rules:
       - Cumulative food accumulation trajectory Q_tot(t)
       - Distinct recipients fed above threshold (Q_acc > 0.05)
       - Allocation heterogeneity across recipients (Gini coefficient & CV)
       - Temporal saturation of unloading efficiency over colony state S.

Outputs
-------
  data/fig45_exp2_trophallaxis.csv
  data/fig45_exp2_trophallaxis.json
"""
from __future__ import annotations

import argparse
import json
import math
import os
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import optimize, stats

from temporal_curvature.paths import get_paths

_P = get_paths()
DATA_DIR = _P.data_dir


def gini_coeff(x: np.ndarray) -> float:
    arr = np.asarray(x, dtype=np.float64)
    arr = arr[arr >= 0]
    if arr.size == 0 or np.sum(arr) <= 1e-12:
        return 0.0
    arr = np.sort(arr)
    n = arr.size
    idx = np.arange(1, n + 1, dtype=np.float64)
    return float((2.0 * np.sum(idx * arr) / (n * np.sum(arr))) - (n + 1.0) / n)


def load_greenwald_data(greenwald_dir: Path) -> tuple[pd.DataFrame, pd.DataFrame, pd.DataFrame]:
    df1 = pd.read_excel(greenwald_dir / "elife-31730-fig1-data1-v3.xlsx").iloc[:, :15].dropna(subset=["Experiment"]).copy()
    df1 = df1.rename(columns={
        "Experiment": "colony",
        "Forager": "forager",
        "Time [sec]": "time_s",
        "Colony State": "colony_state",
        "Number of Visit": "visit_num",
        "Number of Interaction": "inter_num",
        "Is Group Interaction": "is_group",
        "Forager's Crop after Interaction [normalized between foragers]": "q_forager_after",
        "Forager's Crop Before Interaction [normalized between experiments]": "q_donor",
        "Interaction Volume [normalized between experiments]": "delta_q",
        "Partner": "partner",
        "Is Partner Forager": "partner_is_forager",
        "Partner's Crop Before Interaction [normalized between experiments]": "q_recip",
        "Consider Interaction for Exit Probability": "consider_exit",
        "Exited Nest": "exited_nest",
    })
    for col in ["time_s", "colony_state", "q_donor", "q_recip", "delta_q", "is_group", "partner_is_forager", "inter_num"]:
        df1[col] = pd.to_numeric(df1[col], errors="coerce")
    df1 = df1.replace([np.inf, -np.inf], np.nan)
    df1 = df1.dropna(subset=["q_donor", "q_recip", "delta_q", "colony_state"]).sort_values(["colony", "time_s"]).reset_index(drop=True)
    # Clip normalized partner crop to physical [0, 1] capacity interval for empty-capacity term
    df1["q_recip_cap"] = np.clip(df1["q_recip"].to_numpy(dtype=np.float64), 0.0, 1.0)
    df1["q_donor_cap"] = np.clip(df1["q_donor"].to_numpy(dtype=np.float64), 0.0, 1.0)
    # Forward unloading transfer (forager -> nestmate): positive part + net signed transfer
    df1["delta_q_pos"] = np.maximum(df1["delta_q"].to_numpy(dtype=np.float64), 0.0)
    df1["empty_recip"] = np.clip(1.0 - df1["q_recip_cap"].to_numpy(dtype=np.float64), 0.0, 1.0)
    # Compute cumulative prior interactions of each recipient within colony
    cum_cnt = []
    seen_cnt: dict[tuple[str, int], int] = {}
    for col, pt in zip(df1["colony"], df1["partner"]):
        k = (str(col), int(pt))
        c = seen_cnt.get(k, 0)
        cum_cnt.append(c)
        seen_cnt[k] = c + 1
    df1["recip_prior_encounters"] = cum_cnt

    df4a = pd.read_excel(greenwald_dir / "elife-31730-fig4-data1-v3.xlsx").iloc[:, :11].dropna(subset=["Experiment"]).copy()
    df4b = pd.read_excel(greenwald_dir / "elife-31730-fig4-data2-v3.xlsx").iloc[:, :6].dropna(subset=["Colony"]).copy()
    return df1, df4a, df4b


def fit_transfer_models(tr: pd.DataFrame, te: pd.DataFrame, target_col: str = "delta_q") -> dict[str, dict[str, Any]]:
    """Fit 4 local transfer models on training interactions and predict held-out interactions."""
    qd_tr = tr["q_donor_cap"].to_numpy(dtype=np.float64)
    qr_tr = tr["q_recip_cap"].to_numpy(dtype=np.float64)
    er_tr = tr["empty_recip"].to_numpy(dtype=np.float64)
    gr_tr = tr["is_group"].to_numpy(dtype=np.float64)
    pf_tr = tr["partner_is_forager"].to_numpy(dtype=np.float64)
    hi_tr = np.log1p(tr["recip_prior_encounters"].to_numpy(dtype=np.float64))
    y_tr = tr[target_col].to_numpy(dtype=np.float64)

    qd_te = te["q_donor_cap"].to_numpy(dtype=np.float64)
    qr_te = te["q_recip_cap"].to_numpy(dtype=np.float64)
    er_te = te["empty_recip"].to_numpy(dtype=np.float64)
    gr_te = te["is_group"].to_numpy(dtype=np.float64)
    pf_te = te["partner_is_forager"].to_numpy(dtype=np.float64)
    hi_te = np.log1p(te["recip_prior_encounters"].to_numpy(dtype=np.float64))
    y_te = te[target_col].to_numpy(dtype=np.float64)

    def ols_fit_pred(X_tr: np.ndarray, X_te: np.ndarray, ridge: float = 1e-4) -> tuple[np.ndarray, np.ndarray]:
        d = X_tr.shape[1]
        A = X_tr.T @ X_tr + ridge * np.eye(d)
        A[0, 0] -= ridge  # unpenalized intercept
        w = np.linalg.solve(A, X_tr.T @ y_tr)
        return X_te @ w, w

    preds: dict[str, np.ndarray] = {}
    params: dict[str, Any] = {}

    # M1a: Constant fixed-rate transfer (pure event-count linear accumulation!)
    m_const = float(np.mean(y_tr))
    preds["fixed_constant"] = np.full(len(y_te), m_const, dtype=np.float64)
    params["fixed_constant"] = {"mean_transfer": m_const}

    # M1b: Fixed donor-only linear transfer (ignores recipient state Q_i!)
    X1_tr = np.column_stack([np.ones(len(tr)), qd_tr])
    X1_te = np.column_stack([np.ones(len(te)), qd_te])
    p1, w1 = ols_fit_pred(X1_tr, X1_te)
    preds["donor_linear_fixed"] = p1
    params["donor_linear_fixed"] = {"w": w1.tolist()}

    # M2: Recipient-dependent capacity saturation: Delta Q = a + b * (1 - Q_i)^gamma
    def obj_m2(th):
        a, b, lg = th
        g = math.exp(lg)
        yh = a + b * np.power(np.maximum(er_tr, 1e-6), g)
        return float(np.mean((y_tr - yh) ** 2))
    r2 = optimize.minimize(
        obj_m2, [0.0, 0.25, 0.0],
        bounds=[(-0.5, 0.5), (-1.0, 2.0), (math.log(0.2), math.log(4.0))],
        method="L-BFGS-B",
    )
    a2, b2, lg2 = r2.x
    g2 = math.exp(lg2)
    preds["recipient_saturation"] = a2 + b2 * np.power(np.maximum(er_te, 1e-6), g2)
    params["recipient_saturation"] = {"a": float(a2), "b": float(b2), "gamma_empty": float(g2)}

    # M3: Mechanistic bilinear donor-recipient exchange: a + b_fwd * Q_j*(1-Q_i) - b_rev * Q_i*(1-Q_j) + c_e*(1-Q_i)
    X3_tr = np.column_stack([np.ones(len(tr)), qd_tr * er_tr, qr_tr * (1.0 - qd_tr), er_tr, qd_tr])
    X3_te = np.column_stack([np.ones(len(te)), qd_te * er_te, qr_te * (1.0 - qd_te), er_te, qd_te])
    p3, w3 = ols_fit_pred(X3_tr, X3_te)
    preds["state_bilinear_exchange"] = p3
    params["state_bilinear_exchange"] = {"w": w3.tolist()}

    # M4: Full nonlinear state + history model (degree-2 polynomial in Q_j, Q_i + group + partner_forager + history)
    X4_tr = np.column_stack([
        np.ones(len(tr)), qd_tr, er_tr, qd_tr * er_tr, qd_tr ** 2, er_tr ** 2,
        gr_tr, pf_tr, hi_tr, er_tr * pf_tr,
    ])
    X4_te = np.column_stack([
        np.ones(len(te)), qd_te, er_te, qd_te * er_te, qd_te ** 2, er_te ** 2,
        gr_te, pf_te, hi_te, er_te * pf_te,
    ])
    p4, w4 = ols_fit_pred(X4_tr, X4_te, ridge=1e-2)
    preds["state_nonlinear_full"] = p4
    params["state_nonlinear_full"] = {"w": w4.tolist()}

    # If target is nonnegative (delta_q_pos), clip predictions at >= 0
    if target_col == "delta_q_pos":
        for k in preds:
            preds[k] = np.maximum(preds[k], 0.0)

    out = {}
    ss_tot = float(np.sum((y_te - np.mean(y_te)) ** 2))
    for k, yp in preds.items():
        err = yp - y_te
        mae = float(np.mean(np.abs(err)))
        rmse = float(np.sqrt(np.mean(err ** 2)))
        bias = float(np.mean(err))
        r2_oos = float(1.0 - np.sum(err ** 2) / max(ss_tot, 1e-12))
        r_p = float(stats.pearsonr(yp, y_te)[0]) if np.std(yp) > 1e-12 else 0.0
        rho_s = float(stats.spearmanr(yp, y_te)[0]) if np.std(yp) > 1e-12 else 0.0
        out[k] = {
            "mae": mae,
            "rmse": rmse,
            "bias": bias,
            "r2_oos": r2_oos,
            "pearson_r": r_p,
            "spearman_rho": rho_s,
            "params": params[k],
            "pred_vec": yp,
        }
    return out


def collective_outcome_metrics(te: pd.DataFrame, pred_pos: np.ndarray) -> dict[str, float]:
    """Evaluate held-out collective dissemination outcomes: total food, recipients fed, Gini, CV, trajectory RMSE."""
    obs_pos = te["delta_q_pos"].to_numpy(dtype=np.float64)
    # 1. Total cumulative food transferred
    tot_obs = float(np.sum(obs_pos))
    tot_pred = float(np.sum(pred_pos))
    # 2. Trajectory RMSE across cumulative chronological order (normalized by tot_obs)
    cum_obs = np.cumsum(obs_pos)
    cum_pred = np.cumsum(pred_pos)
    traj_rel_rmse = float(np.sqrt(np.mean((cum_pred - cum_obs) ** 2)) / max(tot_obs, 1e-9))
    # 3. Per-recipient accumulation, recipients fed > 0.05, Gini, CV
    df_r = pd.DataFrame({"partner": te["partner"].to_numpy(), "obs": obs_pos, "pred": pred_pos})
    g = df_r.groupby("partner").sum()
    rec_obs = g["obs"].to_numpy()
    rec_pred = g["pred"].to_numpy()
    n_fed_obs = int(np.sum(rec_obs > 0.05))
    n_fed_pred = int(np.sum(rec_pred > 0.05))
    gini_obs = gini_coeff(rec_obs)
    gini_pred = gini_coeff(rec_pred)
    cv_obs = float(np.std(rec_obs) / max(np.mean(rec_obs), 1e-9))
    cv_pred = float(np.std(rec_pred) / max(np.mean(rec_pred), 1e-9))
    rec_r = float(stats.pearsonr(rec_pred, rec_obs)[0]) if len(rec_obs) >= 3 and np.std(rec_pred) > 1e-12 else float("nan")
    return {
        "tot_food_obs": tot_obs,
        "tot_food_pred": tot_pred,
        "tot_food_rel_err": float((tot_pred - tot_obs) / max(tot_obs, 1e-9)),
        "traj_rel_rmse": traj_rel_rmse,
        "n_recipients_fed_obs": n_fed_obs,
        "n_recipients_fed_pred": n_fed_pred,
        "gini_obs": gini_obs,
        "gini_pred": gini_pred,
        "cv_obs": cv_obs,
        "cv_pred": cv_pred,
        "per_recipient_pearson_r": rec_r,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Exp 2: Ant trophallaxis continuous state-dependent transfer.")
    parser.add_argument(
        "--greenwald-dir",
        type=Path,
        default=Path(os.environ.get("TNC_GREENWALD_DIR", str(_P.work_dir / "greenwald2018"))),
    )
    args = parser.parse_args()

    df, df4a, df4b = load_greenwald_data(args.greenwald_dir)
    print(f"[Exp2] Loaded {len(df)} Greenwald et al. (2018) trophallaxis interactions across {df['colony'].nunique()} colonies.", flush=True)

    # -----------------------------------------------------------------------
    # A. Early (Hungry, S < 0.50) -> Late (Satiating, S >= 0.50) Temporal Transfer
    #    Directly tests satiation breakdown of fixed-response vs state-dependent!
    # -----------------------------------------------------------------------
    tr_early = df[df["colony_state"] < 0.50].copy()
    te_late = df[df["colony_state"] >= 0.50].copy()
    early_to_late_signed = fit_transfer_models(tr_early, te_late, target_col="delta_q")
    early_to_late_pos = fit_transfer_models(tr_early, te_late, target_col="delta_q_pos")

    # Collective outcomes on held-out late satiation phase (per colony & pooled)
    late_collective = {}
    for mname, md in early_to_late_pos.items():
        late_collective[mname] = collective_outcome_metrics(te_late, md["pred_vec"])

    # Also measure bias & MAE across 5 colony-satiation quintiles using early-trained models
    satiation_curve_rows = []
    bins = np.linspace(0.0, 1.0, 6)
    # Fit on first 40% of time per colony so we can track error smoothly across ALL 5 satiation bins!
    tr_init = df[df["colony_state"] < 0.40].copy()
    all_eval_pos = fit_transfer_models(tr_init, df, target_col="delta_q_pos")
    all_eval_sig = fit_transfer_models(tr_init, df, target_col="delta_q")
    for b_i in range(len(bins) - 1):
        lo, hi = bins[b_i], bins[b_i + 1]
        mask = (df["colony_state"] >= lo) & (df["colony_state"] <= hi if b_i == len(bins) - 2 else df["colony_state"] < hi)
        sub = df[mask]
        row = {
            "satiation_bin": f"{lo:.1f}-{hi:.1f}",
            "satiation_mid": 0.5 * (lo + hi),
            "n_interactions": int(len(sub)),
            "mean_q_recip": float(sub["q_recip"].mean()),
            "obs_mean_delta_q": float(sub["delta_q"].mean()),
            "obs_mean_delta_q_pos": float(sub["delta_q_pos"].mean()),
        }
        idx = np.flatnonzero(mask.to_numpy())
        for mname in ["fixed_constant", "donor_linear_fixed", "recipient_saturation", "state_bilinear_exchange", "state_nonlinear_full"]:
            yp = all_eval_sig[mname]["pred_vec"][idx]
            yt = sub["delta_q"].to_numpy()
            row[f"pred_signed_{mname}"] = float(np.mean(yp))
            row[f"bias_signed_{mname}"] = float(np.mean(yp - yt))
            row[f"mae_signed_{mname}"] = float(np.mean(np.abs(yp - yt)))
            ypp = all_eval_pos[mname]["pred_vec"][idx]
            ytp = sub["delta_q_pos"].to_numpy()
            row[f"pred_pos_{mname}"] = float(np.mean(ypp))
            row[f"mae_pos_{mname}"] = float(np.mean(np.abs(ypp - ytp)))
        satiation_curve_rows.append(row)

    sat_df = pd.DataFrame(satiation_curve_rows)
    sat_df.to_csv(DATA_DIR / "fig45_exp2_trophallaxis.csv", index=False)

    # -----------------------------------------------------------------------
    # B. Strict Leave-One-Colony-Out (LOCO across Colonies A, B, C)
    # -----------------------------------------------------------------------
    colonies = sorted(df["colony"].unique())
    loco_preds_sig: dict[str, np.ndarray] = {m: np.empty(len(df)) for m in early_to_late_signed}
    loco_preds_pos: dict[str, np.ndarray] = {m: np.empty(len(df)) for m in early_to_late_pos}
    loco_per_colony_coll: dict[str, list[dict[str, Any]]] = {m: [] for m in early_to_late_pos}

    for col in colonies:
        te_mask = (df["colony"] == col).to_numpy()
        tr_df = df[~te_mask]
        te_df = df[te_mask]
        res_s = fit_transfer_models(tr_df, te_df, target_col="delta_q")
        res_p = fit_transfer_models(tr_df, te_df, target_col="delta_q_pos")
        for m in loco_preds_sig:
            loco_preds_sig[m][te_mask] = res_s[m]["pred_vec"]
            loco_preds_pos[m][te_mask] = res_p[m]["pred_vec"]
            cm = collective_outcome_metrics(te_df, res_p[m]["pred_vec"])
            cm["colony"] = col
            loco_per_colony_coll[m].append(cm)

    def summarize_loco(y_true: np.ndarray, pred_map: dict[str, np.ndarray], sat_vec: np.ndarray) -> dict[str, Any]:
        ss_tot = float(np.sum((y_true - y_true.mean()) ** 2))
        res = {}
        for m, yp in pred_map.items():
            err = yp - y_true
            s_early = sat_vec < 0.50
            s_late = sat_vec >= 0.50
            res[m] = {
                "loco_r2": float(1.0 - np.sum(err ** 2) / ss_tot),
                "loco_pearson_r": float(stats.pearsonr(yp, y_true)[0]) if np.std(yp) > 1e-12 else 0.0,
                "loco_spearman_rho": float(stats.spearmanr(yp, y_true)[0]) if np.std(yp) > 1e-12 else 0.0,
                "loco_mae": float(np.mean(np.abs(err))),
                "loco_rmse": float(np.sqrt(np.mean(err ** 2))),
                "early_s_lt05_mae": float(np.mean(np.abs(err[s_early]))),
                "late_s_ge05_mae": float(np.mean(np.abs(err[s_late]))),
                "early_s_lt05_bias": float(np.mean(err[s_early])),
                "late_s_ge05_bias": float(np.mean(err[s_late])),
            }
        return res

    loco_sig_summary = summarize_loco(df["delta_q"].to_numpy(), loco_preds_sig, df["colony_state"].to_numpy())
    loco_pos_summary = summarize_loco(df["delta_q_pos"].to_numpy(), loco_preds_pos, df["colony_state"].to_numpy())

    # Aggregate LOCO collective outcomes across the 3 held-out colonies
    loco_coll_summary = {}
    for m, clist in loco_per_colony_coll.items():
        loco_coll_summary[m] = {
            "mean_abs_tot_food_rel_err": float(np.mean([abs(c["tot_food_rel_err"]) for c in clist])),
            "mean_traj_rel_rmse": float(np.mean([c["traj_rel_rmse"] for c in clist])),
            "mean_abs_gini_err": float(np.mean([abs(c["gini_pred"] - c["gini_obs"]) for c in clist])),
            "mean_abs_n_fed_err": float(np.mean([abs(c["n_recipients_fed_pred"] - c["n_recipients_fed_obs"]) for c in clist])),
            "mean_per_recipient_r": float(np.nanmean([c["per_recipient_pearson_r"] for c in clist])),
            "per_colony": clist,
        }

    # -----------------------------------------------------------------------
    # C. Foraging-cycle unloading saturation & manipulation check (Fig 4 data)
    # -----------------------------------------------------------------------
    r_unload_state, p_unload_state = stats.spearmanr(df4a["Colony State"], df4a["Unloading Rate [1/sec]"])
    m1_pre = df4b[(df4b["Colony"] == "M1") & (df4b["Phase [1-before manipulation, 2-after manipulation]"] == 1)]["Duration in the Nest [sec]"].to_numpy()
    m1_post = df4b[(df4b["Colony"] == "M1") & (df4b["Phase [1-before manipulation, 2-after manipulation]"] == 2)]["Duration in the Nest [sec]"].to_numpy()
    u_stat, u_p = stats.mannwhitneyu(m1_post, m1_pre, alternative="greater")

    # Direct correlation of delta_q with recipient empty capacity (1 - Q_i) and colony satiation S
    r_er, p_er = stats.pearsonr(df["empty_recip"], df["delta_q"])
    r_qd, p_qd = stats.pearsonr(df["q_donor"], df["delta_q"])
    r_sat, p_sat = stats.spearmanr(df["colony_state"], df["delta_q_pos"])

    # Clean non-serializable pred_vec before saving JSON
    def strip_vecs(d: dict[str, dict[str, Any]]) -> dict[str, dict[str, Any]]:
        return {k: {kk: vv for kk, vv in v.items() if kk != "pred_vec"} for k, v in d.items()}

    summary = {
        "dataset": "Greenwald, Baltiansky & Feinerman (eLife 2018, DOI: 10.7554/eLife.31730)",
        "precision_note": "Observation experiments comprise N = 3 ant colonies (A, B, C; 1,136 complete state-matched interactions); colony-level statistical precision is correspondingly limited.",
        "n_interactions": int(len(df)),
        "n_colonies": int(len(colonies)),
        "interactions_per_colony": df["colony"].value_counts().to_dict(),
        "direct_state_correlations": {
            "pearson_r_deltaQ_vs_recipient_empty_capacity": float(r_er),
            "p_deltaQ_vs_recipient_empty_capacity": float(p_er),
            "pearson_r_deltaQ_vs_donor_crop": float(r_qd),
            "p_deltaQ_vs_donor_crop": float(p_qd),
            "spearman_rho_posDeltaQ_vs_colony_satiation": float(r_sat),
            "p_posDeltaQ_vs_colony_satiation": float(p_sat),
        },
        "early_to_late_transfer_signed": strip_vecs(early_to_late_signed),
        "early_to_late_transfer_pos": strip_vecs(early_to_late_pos),
        "early_to_late_collective_outcomes": late_collective,
        "loco_3colony_signed": loco_sig_summary,
        "loco_3colony_pos": loco_pos_summary,
        "loco_3colony_collective_outcomes": loco_coll_summary,
        "foraging_cycle_unloading_saturation": {
            "n_cycles": int(len(df4a)),
            "spearman_rho_unloading_rate_vs_colony_state": float(r_unload_state),
            "p_unloading_rate_vs_colony_state": float(p_unload_state),
            "manipulation_M1_pre_median_nest_dur_s": float(np.median(m1_pre)),
            "manipulation_M1_post_median_nest_dur_s": float(np.median(m1_post)),
            "manipulation_M1_mwu_p": float(u_p),
        },
    }
    out_json = DATA_DIR / "fig45_exp2_trophallaxis.json"
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    print("\n=== EXP 2: CONTINUOUS FOOD DISSEMINATION & STATE-DEPENDENT TRANSFER (Greenwald 2018, 3 colonies) ===")
    print(f"Direct correlations: r(DeltaQ, 1-Q_i)={r_er:+.3f} (p={p_er:.2e}), r(DeltaQ, Q_j)={r_qd:+.3f} (p={p_qd:.2e}), rho(DeltaQ+, S)={r_sat:+.3f} (p={p_sat:.2e})")
    print("\n--- Early (Hungry S<0.5, n=%d) -> Held-Out Late (Satiating S>=0.5, n=%d) [Signed Delta Q] ---" % (len(tr_early), len(te_late)))
    for m in ["fixed_constant", "donor_linear_fixed", "recipient_saturation", "state_bilinear_exchange", "state_nonlinear_full"]:
        d = early_to_late_signed[m]
        c = late_collective[m]
        print(f"  {m:24s}: OOS R2={d['r2_oos']:+.3f}, r={d['pearson_r']:+.3f}, MAE={d['mae']:.4f}, Bias={d['bias']:+.4f} | Late TotFoodErr={100*c['tot_food_rel_err']:+.1f}%, TrajRMSE={c['traj_rel_rmse']:.3f}, Gini={c['gini_pred']:.3f}(obs {c['gini_obs']:.3f})")
    print("\n--- 3-Colony Leave-One-Colony-Out (LOCO) [Signed Delta Q] ---")
    for m in ["fixed_constant", "donor_linear_fixed", "recipient_saturation", "state_bilinear_exchange", "state_nonlinear_full"]:
        d = loco_sig_summary[m]
        c = loco_coll_summary[m]
        print(f"  {m:24s}: LOCO R2={d['loco_r2']:+.3f}, r={d['pearson_r' if 'pearson_r' in d else 'loco_pearson_r']:+.3f}, MAE={d['loco_mae']:.4f} (early {d['early_s_lt05_mae']:.4f}, late {d['late_s_ge05_mae']:.4f}, late_bias={d['late_s_ge05_bias']:+.4f}) | ColTrajRMSE={c['mean_traj_rel_rmse']:.3f}, PerRecip_r={c['mean_per_recipient_r']:+.3f}")
    print(f"\nForaging unloading vs colony satiation: rho={r_unload_state:+.3f} (p={p_unload_state:.2e}); Manipulation M1 nest dur: {np.median(m1_pre):.0f}s -> {np.median(m1_post):.0f}s (p={u_p:.2e})")


if __name__ == "__main__":
    main()
