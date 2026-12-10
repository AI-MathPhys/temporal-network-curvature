#!/usr/bin/env python3
"""
Final Precision Audits for Flagship Nature Submission (v2.2):
  1. Classify the exact 2 remaining networks out of 165 in multiplicity_ordering_dominance.csv
     and compute bootstrap simultaneous uncertainty bands & ordering stability across windows
     and independent timestamp-shuffled realizations (distinguishing empirical vs population
     stochastic dominance of interaction-rank order R_X, where L_X(m; D) = P(R_X > m)).
  2. Inspect & resolve the 1 excluded perturbation out of 47 in certified_bounds_perturbations.csv.
  3. Competing strictly-causal next-hour forecasting baselines on the 24-h ERC-20 wild stream:
       - Curvature master law at lag 1: log N_master(h - 1)
       - Persistence baseline: log N_real(h - 1)
       - Expanding historical token-specific mean
       - Prior-hour linear interaction volume log M(h - 1) & distinct partners log K(h - 1)
     Evaluating pooled r/RMSE/MAE, within-token median r, within-token change Delta log N(h),
     and incremental forecasting skill over persistence & token mean.
  4. Document exact UTC start/end timestamps for all 35 token-day windows in the 5-day
     independent replication (Dec 1, 3, 5, 7, 9, 2026 UTC) via public RPC block headers.
"""
from __future__ import annotations

import concurrent.futures
import datetime
import json
import math
import sys
import time as pytime
import urllib.request
from pathlib import Path

import numpy as np
import pandas as pd
from scipy import stats

sys.path.insert(0, str(Path(__file__).resolve().parent))
from temporal_curvature.paths import get_paths
from temporal_curvature.shards import load_shard, compute_mu
from temporal_curvature.multiplicity import extract_source_dyad_counts
from exp_ordering_certified_and_crossovers import eval_certified_perturbation_one
import perturbation_utils as rpb

_P = get_paths()
REPO = _P.repo_root
DATA = _P.data_dir
LOCAL_ATLAS = _P.atlas_dir
LATEX_DATA = _P.data_dir


# ---------------------------------------------------------------------------
# 1. Inspect 2 unclassified networks & bootstrap dominance stability (n=165)
# ---------------------------------------------------------------------------
def inspect_unclassified_and_missing():
    odf = pd.read_csv(DATA / "multiplicity_ordering_dominance.csv")
    print("=== 1A. MULTIPLICITY ORDERING FULL CLASSIFICATION ===")
    for dm, g in odf.groupby("deadline_mult"):
        print(f"  D={dm:.0f}mu (n={len(g)}):", g["ordering_regime"].value_counts().to_dict())
        rem = g[~g["ordering_regime"].isin(["orig_dominates_all_m", "shuf_dominates_all_m", "crossing_spectra"])]
        if len(rem):
            print("    Remaining cases:", rem[["dataset_id", "c_max", "dL_m1", "max_dL", "min_dL", "ordering_regime"]].to_dict("records"))

    cb_p = pd.read_csv(DATA / "certified_bounds_perturbations.csv")
    pb = pd.read_csv(DATA / "perturbation_exact_dmp_benchmark.csv")
    missing_c = sorted(set(pb["contrast_id"]) - set(cb_p["contrast_id"]))
    print(f"\n=== 2. PERTURBATION CERTIFICATION COUNT ({len(cb_p)}/{len(pb)}) ===")
    print("  Missing contrast(s):", missing_c)
    if missing_c:
        print(pb[pb["contrast_id"].isin(missing_c)][["contrast_id", "source_family", "category", "obs_d_ln_N", "pred_exact_uncapped"]].to_string(index=False))


def bootstrap_ordering_one(args):
    """Window + multi-shuffle bootstrap of L_orig(m) - L_shuf(m) for m = 1..15."""
    did, shard_path, d_mult = args
    st = load_shard(shard_path)
    if st is None:
        return None
    time, ptr, flat, n = st["time"], st["ptr"], st["flat"], st["n"]
    if len(time) < 3000 or n < 30:
        return None
    mu = compute_mu(time, ptr, flat)
    if not np.isfinite(mu) or mu <= 0:
        return None
    deadline = d_mult * mu
    horizon = 2.0 * deadline
    seed = 20260911
    rng = np.random.default_rng(seed)
    cand = [
        i
        for i in range(0, len(time), max(1, len(time) // 3000))
        if time[i] + horizon <= time[-1]
        and np.searchsorted(time, time[i] + horizon) - i >= 200
    ]
    if len(cand) < 5:
        return None
    chosen = rng.choice(np.array(cand), min(20, len(cand)), replace=False)
    n_win = len(chosen)
    M_MAX = 15

    def window_spectra(tt, pp, ff):
        # Returns (W, M_MAX) excess sums E_{w,m} = sum_j (c_j - m)_+ and (W,) total M_w
        ex_mat = np.zeros((n_win, M_MAX), dtype=np.float64)
        m_vec = np.zeros(n_win, dtype=np.float64)
        for s_idx, i0 in enumerate(chosen):
            t0 = time[i0]
            lo = np.searchsorted(tt, t0)
            hi = np.searchsorted(tt, t0 + horizon)
            if hi - lo < 10:
                continue
            seg_t = tt[lo:hi] - t0
            seg_ptr = pp[lo : hi + 1] - pp[lo]
            seg_flat = ff[pp[lo] : pp[hi]]
            first = min(max(1, np.searchsorted(seg_t, mu)), len(seg_ptr) - 1)
            active = np.unique(seg_flat[: seg_ptr[first]])
            for c_idx in range(6):
                source = int(np.random.default_rng(seed + 1000 * s_idx + c_idx).choice(active))
                c_arr = extract_source_dyad_counts(seg_t, seg_ptr, seg_flat, n, deadline, source)
                if len(c_arr) > 0:
                    m_vec[s_idx] += float(c_arr.sum())
                    for m in range(1, M_MAX + 1):
                        ex_mat[s_idx, m - 1] += float(np.maximum(c_arr - m, 0).sum())
        return ex_mat, m_vec

    ex_o, m_o = window_spectra(time, ptr, flat)
    # 5 independent timestamp-shuffled realizations to incorporate shuffle variance!
    n_shuf_rep = 5
    ex_s_list = []
    m_s_list = []
    for r_i in range(n_shuf_rep):
        srng = np.random.default_rng(seed + 7 + 101 * r_i)
        perm = srng.permutation(len(time))
        t2 = time[perm]
        order = np.argsort(t2, kind="stable")
        t_shuf = t2[order]
        sizes = np.diff(ptr)[order]
        ptr_shuf = np.r_[0, np.cumsum(sizes)].astype(np.int64)
        flat_shuf = np.concatenate([flat[ptr[i] : ptr[i + 1]] for i in order])
        exs, ms = window_spectra(t_shuf, ptr_shuf, flat_shuf)
        ex_s_list.append(exs)
        m_s_list.append(ms)
    ex_s_arr = np.stack(ex_s_list, axis=0)  # (R, W, M_MAX)
    m_s_arr = np.stack(m_s_list, axis=0)    # (R, W)

    # Point estimate using mean over 5 shuffles
    L_o = ex_o.sum(axis=0) / max(1e-12, m_o.sum())
    L_s = ex_s_arr.sum(axis=(0, 1)) / max(1e-12, m_s_arr.sum())
    dL_pt = L_o - L_s

    # Active support m where either L_o or L_s > 1e-6
    act = (L_o > 1e-6) | (L_s > 1e-6)
    if not np.any(act):
        return {
            "dataset_id": did,
            "point_regime": "identical_zero_excess",
            "boot_prob_orig_dom": 0.0,
            "boot_prob_shuf_dom": 0.0,
            "boot_prob_any_dom": 0.0,
            "simul_95_orig_dom": 0,
            "simul_95_shuf_dom": 0,
            "dL1_pt": 0.0,
            "dL1_simul_lo": 0.0,
            "dL1_simul_hi": 0.0,
        }

    # Bootstrap (B = 400): resample windows WITH replacement AND shuffle replicate WITH replacement
    B = 400
    brng = np.random.default_rng(seed + 999)
    dL_boot = np.zeros((B, M_MAX), dtype=np.float64)
    for b in range(B):
        wi = brng.integers(0, n_win, size=n_win)
        ri = brng.integers(0, n_shuf_rep)
        mo_b = m_o[wi].sum()
        ms_b = m_s_arr[ri, wi].sum()
        if mo_b <= 0 or ms_b <= 0:
            dL_boot[b] = dL_pt
            continue
        Lo_b = ex_o[wi].sum(axis=0) / mo_b
        Ls_b = ex_s_arr[ri, wi].sum(axis=0) / ms_b
        dL_boot[b] = Lo_b - Ls_b

    # Check dominance on active m <= 15 per bootstrap replicate
    eps = 1e-12
    act_idx = np.where(act)[0]
    pt_orig = bool(np.all(dL_pt[act_idx] >= -eps) and np.max(dL_pt[act_idx]) > eps)
    pt_shuf = bool(np.all(dL_pt[act_idx] <= eps) and np.min(dL_pt[act_idx]) < -eps)
    pt_reg = "orig_dominates" if pt_orig else ("shuf_dominates" if pt_shuf else "crossing")

    p_orig_dom = float(np.mean(np.all(dL_boot[:, act_idx] >= -eps, axis=1) & (np.max(dL_boot[:, act_idx], axis=1) > eps)))
    p_shuf_dom = float(np.mean(np.all(dL_boot[:, act_idx] <= eps, axis=1) & (np.min(dL_boot[:, act_idx], axis=1) < -eps)))

    # Simultaneous 95% confidence band across m in act_idx via studentized sup-t bootstrap!
    se = np.std(dL_boot[:, act_idx], axis=0, ddof=1)
    se_safe = np.maximum(se, 1e-9)
    sup_t = np.max(np.abs(dL_boot[:, act_idx] - dL_pt[act_idx]) / se_safe, axis=1)
    c_95 = float(np.percentile(sup_t, 95.0))
    band_lo = dL_pt[act_idx] - c_95 * se_safe
    band_hi = dL_pt[act_idx] + c_95 * se_safe

    # Simultaneous band does not violate dominance AND has strictly positive (or negative) peak
    sim_orig = int(np.all(band_lo >= -1e-4) and np.max(band_lo) > 0.0)
    sim_shuf = int(np.all(band_hi <= 1e-4) and np.min(band_hi) < 0.0)
    # Also "no significant crossing" (band compatible with dominance at 95% simultaneous level)
    compat_orig = int(np.all(band_hi >= -1e-9) and np.max(band_lo) > 0.0)
    compat_shuf = int(np.all(band_lo <= 1e-9) and np.min(band_hi) < 0.0)

    return {
        "dataset_id": did,
        "point_regime": pt_reg,
        "boot_prob_orig_dom": p_orig_dom,
        "boot_prob_shuf_dom": p_shuf_dom,
        "boot_prob_any_dom": max(p_orig_dom, p_shuf_dom),
        "simul_95_strict_orig": sim_orig,
        "simul_95_strict_shuf": sim_shuf,
        "simul_95_compat_orig": compat_orig,
        "simul_95_compat_shuf": compat_shuf,
        "dL1_pt": float(dL_pt[0]),
        "dL1_simul_lo": float(band_lo[0]) if act[0] else 0.0,
        "dL1_simul_hi": float(band_hi[0]) if act[0] else 0.0,
    }


def run_bootstrap_dominance_audit():
    print("\n=== 1B. BOOTSTRAP & SIMULTANEOUS-BAND STABILITY OF MULTIPLICITY ORDERING (D=10mu, n=165) ===")
    idx = np.load(LOCAL_ATLAS / "00_Catalogue_and_documentation/atlas_index.npz", allow_pickle=False)
    rel_map = {str(d): LOCAL_ATLAS / str(r).replace("\\", "/") for d, r in zip(idx["dataset_id"], idx["relative_path"])}
    short = pd.read_csv(LATEX_DATA / "atlas_contagion_165_short.csv")
    short_ok = short[short["admissible_for_analysis"] == True].copy()
    tasks = [(did, rel_map[did], 10.0) for did in short_ok["dataset_id"] if did in rel_map and rel_map[did].exists()]

    t0 = pytime.perf_counter()
    rows = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=12) as ex:
        for r in ex.map(bootstrap_ordering_one, tasks):
            if r is not None:
                rows.append(r)
    bdf = pd.DataFrame(rows)
    bdf.to_csv(DATA / "multiplicity_ordering_bootstrap_stability.csv", index=False)
    n_tot = len(bdf)
    n_pt_dom = int(bdf["point_regime"].isin(["orig_dominates", "shuf_dominates"]).sum())
    n_boot80 = int((bdf["boot_prob_any_dom"] >= 0.80).sum())
    n_boot95 = int((bdf["boot_prob_any_dom"] >= 0.95).sum())
    n_sim_strict = int(((bdf["simul_95_strict_orig"] == 1) | (bdf["simul_95_strict_shuf"] == 1)).sum())
    n_sim_compat = int(((bdf["simul_95_compat_orig"] == 1) | (bdf["simul_95_compat_shuf"] == 1)).sum())
    dom_sub = bdf[bdf["point_regime"].isin(["orig_dominates", "shuf_dominates"])]
    print(f"Completed in {pytime.perf_counter()-t0:.1f}s (n={n_tot}):")
    print(f"  Multi-shuffle point dominance (m<=15): {n_pt_dom}/{n_tot} ({100*n_pt_dom/n_tot:.1f}%)")
    print(f"  Median bootstrap dominance probability among empirically dominant networks: {dom_sub['boot_prob_any_dom'].median()*100:.1f}% (IQR [{dom_sub['boot_prob_any_dom'].quantile(0.25)*100:.1f}%, {dom_sub['boot_prob_any_dom'].quantile(0.75)*100:.1f}%])")
    print(f"  Networks with bootstrap dominance prob >= 80%: {n_boot80}/{n_tot} ({100*n_boot80/n_tot:.1f}%)")
    print(f"  Networks with bootstrap dominance prob >= 95%: {n_boot95}/{n_tot} ({100*n_boot95/n_tot:.1f}%)")
    print(f"  Networks with simultaneous 95% band strictly non-negative & positive peak: {n_sim_strict}/{n_tot} ({100*n_sim_strict/n_tot:.1f}%)")
    print(f"  Networks with significant dominance & zero significant crossing (95% simultaneous band): {n_sim_compat}/{n_tot} ({100*n_sim_compat/n_tot:.1f}%)")


# ---------------------------------------------------------------------------
# 3. Prospective Forecasting Competing Baselines on 24-h ERC-20 Streams
# ---------------------------------------------------------------------------
def run_prospective_forecast_baselines():
    print("\n=== 3. STRICT CAUSAL NEXT-HOUR FORECASTING BASELINES (24-h ERC-20, 19 tokens) ===")
    tok = pd.read_csv(DATA / "diurnal_24h/diurnal_hourly_tokens.csv")
    tok = tok[(tok["real_flow_reach"] > 0) & (tok["N_master_det"] > 0)].copy()
    tok["log_obs"] = np.log(tok["real_flow_reach"].to_numpy(dtype=float))
    tok["log_master"] = np.log(tok["N_master_det"].to_numpy(dtype=float))
    tok["log_vol"] = np.log(np.maximum(1.0, tok["n_transfers"].to_numpy(dtype=float)))
    tok["log_M1"] = np.log(np.maximum(1.0, tok["E_M1"].to_numpy(dtype=float)))
    # Distinct effective 1-hop reach proxy = E_M1 * kap_psi1 (since inv_kap_sat = 1/eta_sat)
    tok["log_dist1"] = np.log(np.maximum(1.0, tok["E_M1"].to_numpy(dtype=float) / np.maximum(1e-6, tok["inv_kap_sat"].to_numpy(dtype=float))))

    rows = []
    for tname, g in tok.groupby("token"):
        g = g.sort_values("epoch").reset_index(drop=True)
        for i in range(1, len(g)):
            if int(g.loc[i, "epoch"]) != int(g.loc[i - 1, "epoch"]) + 1:
                continue
            hist_mean = float(g.loc[: i - 1, "log_obs"].mean())
            rows.append(
                {
                    "token": tname,
                    "epoch": int(g.loc[i, "epoch"]),
                    "y_cur": float(g.loc[i, "log_obs"]),
                    "y_lag1": float(g.loc[i - 1, "log_obs"]),
                    "y_delta": float(g.loc[i, "log_obs"] - g.loc[i - 1, "log_obs"]),
                    "pred_master_lag1": float(g.loc[i - 1, "log_master"]),
                    "pred_persist": float(g.loc[i - 1, "log_obs"]),
                    "pred_hist_mean": hist_mean,
                    "pred_vol_lag1": float(g.loc[i - 1, "log_vol"]),
                    "pred_M1_lag1": float(g.loc[i - 1, "log_M1"]),
                    "pred_dist1_lag1": float(g.loc[i - 1, "log_dist1"]),
                    # Prior-hour curvature residual (master - obs at h-1) & curvature-anchored level
                    "resid_master_lag1": float(g.loc[i - 1, "log_master"] - g.loc[i - 1, "log_obs"]),
                    "pred_master_cur": float(g.loc[i, "log_master"]),
                }
            )
    df = pd.DataFrame(rows)

    # Expanding-window OLS calibration (strictly causal: calibrate scale/intercept on epochs < e only!)
    # For scale-matched predictors (master_lag1, persist, hist_mean), evaluate RAW zero-parameter AND causal-recalibrated!
    # For volume / M1 / dist1 (which live on different scales), calibrate via strictly causal expanding-window OLS!
    for col in ["pred_vol_lag1", "pred_M1_lag1", "pred_dist1_lag1", "pred_master_lag1"]:
        cal = np.full(len(df), np.nan)
        for ep in sorted(df["epoch"].unique()):
            tr = df[df["epoch"] < ep]
            te_mask = df["epoch"] == ep
            if len(tr) >= 30:
                Xtr = np.column_stack([np.ones(len(tr)), tr[col].to_numpy()])
                beta, *_ = np.linalg.lstsq(Xtr, tr["y_cur"].to_numpy(), rcond=None)
                cal[te_mask] = beta[0] + beta[1] * df.loc[te_mask, col].to_numpy()
        df[col + "_cal"] = cal

    # Also test incremental forecasting of y_cur and y_delta using persistence + master_lag1 vs persistence alone!
    # Strict causal expanding-window regression: y(h) ~ 1 + y(h-1) + master(h-1) vs y(h) ~ 1 + y(h-1)
    cal_p_only = np.full(len(df), np.nan)
    cal_p_plus_m = np.full(len(df), np.nan)
    cal_mean_plus_m = np.full(len(df), np.nan)
    for ep in sorted(df["epoch"].unique()):
        tr = df[df["epoch"] < ep]
        te = df[df["epoch"] == ep]
        te_mask = df["epoch"] == ep
        if len(tr) >= 30:
            X1 = np.column_stack([np.ones(len(tr)), tr["pred_persist"]])
            b1, *_ = np.linalg.lstsq(X1, tr["y_cur"], rcond=None)
            cal_p_only[te_mask] = b1[0] + b1[1] * te["pred_persist"]

            X2 = np.column_stack([np.ones(len(tr)), tr["pred_persist"], tr["pred_master_lag1"]])
            b2, *_ = np.linalg.lstsq(X2, tr["y_cur"], rcond=None)
            cal_p_plus_m[te_mask] = b2[0] + b2[1] * te["pred_persist"] + b2[2] * te["pred_master_lag1"]

            X3 = np.column_stack([np.ones(len(tr)), tr["pred_hist_mean"], tr["pred_master_lag1"]])
            b3, *_ = np.linalg.lstsq(X3, tr["y_cur"], rcond=None)
            cal_mean_plus_m[te_mask] = b3[0] + b3[1] * te["pred_hist_mean"] + b3[2] * te["pred_master_lag1"]

    df["cal_persist_only"] = cal_p_only
    df["cal_persist_plus_master"] = cal_p_plus_m
    df["cal_mean_plus_master"] = cal_mean_plus_m

    ev = df.dropna(subset=["cal_persist_only"]).copy()
    models = [
        ("Contemporaneous master (post-anchor eval, NOT forecast)", "pred_master_cur", True),
        ("Lag-1 Curvature Master (zero-param raw)", "pred_master_lag1", True),
        ("Lag-1 Persistence (obs(h-1), zero-param)", "pred_persist", True),
        ("Historical expanding token mean (zero-param)", "pred_hist_mean", True),
        ("Lag-1 Linear volume log M (causal OLS)", "pred_vol_lag1_cal", True),
        ("Lag-1 Linear 1-hop E[M1] (causal OLS)", "pred_M1_lag1_cal", True),
        ("Lag-1 Distinct 1-hop partners (causal OLS)", "pred_dist1_lag1_cal", True),
        ("Causal OLS: Persistence only", "cal_persist_only", True),
        ("Causal OLS: Persistence + Lag-1 Master", "cal_persist_plus_master", True),
        ("Causal OLS: Hist. Mean + Lag-1 Master", "cal_mean_plus_master", True),
    ]
    out_rows = []
    for label, col, use_ev in models:
        sub = ev if "_cal" in col or col.startswith("cal_") else df
        x = sub[col].to_numpy()
        y = sub["y_cur"].to_numpy()
        r_p = float(stats.pearsonr(x, y)[0])
        rmse = float(np.sqrt(np.mean((y - x) ** 2)))
        mae = float(np.mean(np.abs(y - x)))
        r2_oos = 1.0 - float(np.sum((y - x) ** 2)) / float(np.sum((y - y.mean()) ** 2))
        # Within-token median r and within-token RMSE
        wt_rs = []
        wt_rmses = []
        for _, g in sub.groupby("token"):
            if len(g) >= 5 and g[col].std() > 1e-12 and g["y_cur"].std() > 1e-12:
                wt_rs.append(float(stats.pearsonr(g[col], g["y_cur"])[0]))
            if len(g) >= 5:
                wt_rmses.append(float(np.sqrt(np.mean((g["y_cur"] - g[col]) ** 2))))
        # Within-token change correlation: corr(pred - y_lag1, y_cur - y_lag1)
        dx = x - sub["y_lag1"].to_numpy()
        dy = sub["y_delta"].to_numpy()
        r_chg = float(stats.pearsonr(dx, dy)[0]) if np.std(dx) > 1e-12 else 0.0
        out_rows.append(
            {
                "model": label,
                "n_eval": len(sub),
                "pooled_r": r_p,
                "R2_oos": r2_oos,
                "RMSE": rmse,
                "MAE": mae,
                "within_token_med_r": float(np.median(wt_rs)) if wt_rs else np.nan,
                "within_token_med_RMSE": float(np.median(wt_rmses)) if wt_rmses else np.nan,
                "change_forecast_r": r_chg,
            }
        )
    fdf = pd.DataFrame(out_rows)
    fdf.to_csv(DATA / "prospective_forecast_baselines.csv", index=False)
    print(fdf.to_string(index=False))

    # Diebold-Mariano / paired t-test on squared errors: Persistence+Master vs Persistence only, and Mean+Master vs Mean
    se_p = (ev["y_cur"] - ev["cal_persist_only"]) ** 2
    se_pm = (ev["y_cur"] - ev["cal_persist_plus_master"]) ** 2
    t_pm, p_pm = stats.ttest_rel(se_p, se_pm)
    se_m = (ev["y_cur"] - ev["pred_hist_mean"]) ** 2
    se_mm = (ev["y_cur"] - ev["cal_mean_plus_master"]) ** 2
    t_mm, p_mm = stats.ttest_rel(se_m, se_mm)
    print(f"  Paired MSE test (Persist vs Persist+Master): mean diff={float((se_p - se_pm).mean()):+.4f}, t={t_pm:.2f}, P={p_pm:.3g}")
    print(f"  Paired MSE test (HistMean vs HistMean+Master): mean diff={float((se_m - se_mm).mean()):+.4f}, t={t_mm:.2f}, P={p_mm:.3g}")


# ---------------------------------------------------------------------------
# 4. Document exact UTC start/end timestamps for all 5-day replication windows
# ---------------------------------------------------------------------------
def rpc_call(url: str, method: str, params: list, timeout: int = 12):
    req = urllib.request.Request(
        url,
        data=json.dumps({"jsonrpc": "2.0", "method": method, "params": params, "id": 1}).encode(),
        headers={"Content-Type": "application/json", "User-Agent": "tn-atlas-audit/1.0"},
    )
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read())["result"]


def enrich_multiday_utc_timestamps():
    print("\n=== 4. EXACT UTC TIMESTAMPS FOR 5-DAY INDEPENDENT REPLICATION ===")
    mdf = pd.read_csv(DATA / "prospective_multiday_replication.csv")
    proto = json.loads((REPO / "experiments/prospective_wild/preregistered_wild_protocol.json").read_text())
    cache: dict[tuple[str, int], str] = {}
    start_utcs, end_utcs = [], []
    for _, row in mdf.iterrows():
        ch = row["chain"]
        url = proto["pillar1_chains_and_tokens"][ch]["rpc_http"]
        for col, dest in [("from_block", start_utcs), ("to_block", end_utcs)]:
            bn = int(row[col])
            key = (ch, bn)
            if key not in cache:
                blk = rpc_call(url, "eth_getBlockByNumber", [hex(bn), False])
                ts = int(blk["timestamp"], 16)
                cache[key] = datetime.datetime.fromtimestamp(ts, datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            dest.append(cache[key])
    mdf["window_start_utc"] = start_utcs
    mdf["window_end_utc"] = end_utcs
    mdf.to_csv(DATA / "prospective_multiday_replication.csv", index=False)
    for day, g in mdf.groupby("utc_date"):
        print(f"  {day}: {len(g):2d} windows | earliest={g['window_start_utc'].min()} | latest={g['window_end_utc'].max()}")


def main():
    inspect_unclassified_and_missing()
    run_prospective_forecast_baselines()
    enrich_multiday_utc_timestamps()
    run_bootstrap_dominance_audit()


if __name__ == "__main__":
    main()
