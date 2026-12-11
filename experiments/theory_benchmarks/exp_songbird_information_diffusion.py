#!/usr/bin/env python3
"""Experiment 2: Independent Biological Validation of Information Spreading in Wild Songbirds.

Reanalyses Firth, Sheldon & Farine (2016, Biology Letters, doi:10.1098/rsbl.2016.0144;
Dryad doi:10.5061/dryad.6h4t2 / open Zenodo mirror record 5018602):
  - 381 wild songbirds (339 active during selective-feeder manipulation)
  - 63,437 timestamped RFID flocking events (10,954 pre-manipulation + 52,483 during manipulation)
  - 5 experimental discovery trials (1 pre-manipulation + 4 manipulation), 18 novel food patches,
    331 total food-patch discoveries (275 during manipulation across 148 unique birds).

Tests whether nonlinear response curvature predicts independently observed wild-bird
food-patch discoveries beyond conventional linear NBDA (Simple Ratio Index) and asocial baselines.

Compares 8 response mechanisms embedded in a common additive acquisition-hazard model
    lambda_i(t) = lambda_0(t) * [ exp(beta^T z_i) + s * F_i(t; Psi) ]
under BOTH:
  - OADA exact partial log-likelihood (next-discoverer probability, diurnal baseline cancels exactly)
  - TADA continuous-time discovery-time log-likelihood (daylight foraging hazard)
  - Next-discoverer ranking accuracy (AUC, MRR, Top-5/Top-10 hit rate)
  - Forward-integrated cumulative discovery trajectory prediction (MAE, RMSE, Pearson r)

Strictly blocked validation by entire experimental trial (LOTO-5, LOTO-4, and Pre <-> Manip transfer),
with ALL hyperparameters (s, p, beta, lambda_0) calibrated strictly on training trials.
Evaluates three strictly causal exposure regimes (contemporaneous post-discovery flocks,
pre-trial 14-day association flocks, and causal rolling-window flocks W in {24h, 72h, 168h, full-phase})
and full biological covariate sensitivity (species, feeder attendance, spatial feeder overlap, PIT parity).
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import time as pytime
from pathlib import Path

import numpy as np
import pandas as pd
import rdata
from scipy import optimize, stats

from temporal_curvature.paths import get_paths


# ---------------------------------------------------------------------------
# 1. Exact RData loader (custom POSIXlt / POSIXct constructors, zero loss)
# ---------------------------------------------------------------------------
def load_firth_2016(rdata_path: Path) -> dict:
    parsed = rdata.parser.parse_file(rdata_path)

    def posixlt_constructor(obj, attrs):
        d = obj if isinstance(obj, dict) else dict(zip(attrs["names"], obj))
        ts = pd.to_datetime(
            {
                "year": np.asarray(d["year"], dtype=np.int64) + 1900,
                "month": np.asarray(d["mon"], dtype=np.int64) + 1,
                "day": np.asarray(d["mday"], dtype=np.int64),
                "hour": np.asarray(d["hour"], dtype=np.int64),
                "minute": np.asarray(d["min"], dtype=np.int64),
                "second": np.asarray(d["sec"], dtype=np.float64),
            },
            utc=True,
        )
        return ts.astype("int64").to_numpy() / 1e9

    cmap = dict(rdata.conversion.DEFAULT_CLASS_MAP)
    cmap["POSIXlt"] = posixlt_constructor
    cmap["POSIXct"] = lambda obj, attrs: np.asarray(obj, dtype=np.float64)
    conv = rdata.conversion.convert(parsed, constructor_dict=cmap)

    pt = conv["patch.times"].copy()
    pt["pit"] = pt["pit"].astype(str)
    pt["unit"] = pt["unit"].astype(str)
    pt["replica"] = pt["replica"].astype(int)

    gi = conv["groups.info"].reset_index(drop=True).copy()
    gi["unit"] = gi["unit"].astype(str)
    gi["experiment.phase"] = gi["experiment.phase"].astype(str)
    gi["allows.odds"] = gi["allows.odds"].astype(bool)

    gbi = conv["group.by.individual"]
    bird_ids = [str(x) for x in gbi.coords["dim_1"].values]
    G = (gbi.values > 0)  # (63437, 377) bool

    # Sort flocking events chronologically
    t_flock = gi["start.time"].to_numpy(dtype=np.float64)
    order = np.argsort(t_flock, kind="stable")
    t_flock = t_flock[order]
    G = G[order]
    gi = gi.iloc[order].reset_index(drop=True)

    indiv = conv["all.individuals"].copy()
    indiv["id"] = indiv["id"].astype(str)
    indiv["species"] = indiv["species"].astype(str)

    return {
        "patch_times": pt,
        "groups_info": gi,
        "G": G,
        "t_flock": t_flock,
        "bird_ids": bird_ids,
        "indiv": indiv,
    }


# ---------------------------------------------------------------------------
# 2. Construct strictly causal trial event datasets (zero temporal leakage)
# ---------------------------------------------------------------------------
def build_trial_events(
    data: dict,
    exposure_mode: str = "pretrial_14d",
    window_hours: float = 336.0,
) -> tuple[list[dict], dict]:
    """Build per-discovery causal exposure snapshots & continuous-time risk intervals.

    exposure_mode:
      - 'contemporaneous_post': strictly post-discovery co-flocks (t_j < t_flock < t_event)
      - 'pretrial_window'     : strictly prior flocks in [t_trial_start - window_hours, t_trial_start)
      - 'causal_rolling'      : all flocks in [t_event - window_hours, t_event) strictly before t_event
                                (window_hours < 0 means all prior flocks in same experimental phase)
    Also always attaches strictly pre-trial Simple Ratio Index (SRI) for conventional NBDA baseline,
    plus pre-trial biological covariates (species, feeder attendance, spatial feeder overlap, PIT parity).
    """
    pt = data["patch_times"]
    gi = data["groups_info"]
    G = data["G"]
    t_flock = data["t_flock"]
    bird_ids = data["bird_ids"]
    n_birds = len(bird_ids)
    b2i = {b: i for i, b in enumerate(bird_ids)}

    sp_map = dict(zip(data["indiv"]["id"], data["indiv"]["species"]))
    species_arr = np.array([sp_map.get(b, "other") for b in bird_ids])
    # Top 2 species: bluti, greti (plus coati/marti/nutha reference)
    is_bluti = (species_arr == "bluti").astype(np.float64)
    is_greti = (species_arr == "greti").astype(np.float64)

    # Infer empirical odd/even treatment membership from selective feeder attendance during manipulation
    # (computed strictly per-trial from prior manipulation flocks when available, or PIT hex parity)
    phase_arr = gi["experiment.phase"].to_numpy()
    allows_odds_arr = gi["allows.odds"].to_numpy()
    feeder_units = sorted(gi["unit"].unique())
    fu2idx = {u: i for i, u in enumerate(feeder_units)}
    feeder_idx_arr = np.array([fu2idx[u] for u in gi["unit"]], dtype=np.int32)
    n_feeders = len(feeder_units)

    # PIT hex parity (last hex char odd vs even - exact deterministic bird property, zero leakage)
    pit_is_odd = np.array([int(b[-1], 16) % 2 for b in bird_ids], dtype=np.float64)

    trials_out = []
    overlap_stats = {}

    for rep in sorted(pt["replica"].unique()):
        grp_rep = pt[pt["replica"] == rep]
        t_trial_start = float(grp_rep["date.time"].min())
        t_trial_end = float(grp_rep["date.time"].max())
        trial_phase = "pre" if rep == 1 else "during"

        # Strictly pre-trial window for SRI, covariates, and risk set (zero future leakage!)
        if rep == 1:
            pre_mask = t_flock < t_trial_start
        else:
            pre_mask = (t_flock < t_trial_start) & (phase_arr == "during")
        pre_14d_mask = (t_flock < t_trial_start) & (t_flock >= t_trial_start - 14.0 * 86400.0)
        if rep == 1:
            pre_14d_mask = pre_mask

        G_pre = G[pre_mask].astype(np.float64)
        n_flocks_bird_pre = G_pre.sum(axis=0)
        co_pre = G_pre.T @ G_pre
        np.fill_diagonal(co_pre, 0.0)
        denom_sri = n_flocks_bird_pre[:, None] + n_flocks_bird_pre[None, :] - co_pre
        sri_mat = np.where(denom_sri > 0, co_pre / np.maximum(denom_sri, 1.0), 0.0)
        np.fill_diagonal(sri_mat, 0.0)

        # Pre-trial feeder attendance profile (n_birds x 12 feeders) for spatial proximity control
        feeder_prof = np.zeros((n_birds, n_feeders), dtype=np.float64)
        for fi in range(n_feeders):
            fm = pre_mask & (feeder_idx_arr == fi)
            if fm.any():
                feeder_prof[:, fi] = G[fm].sum(axis=0)
        row_sums = feeder_prof.sum(axis=1, keepdims=True)
        feeder_dist = np.where(row_sums > 0, feeder_prof / np.maximum(row_sums, 1.0), 0.0)
        # Cosine similarity of spatial feeder usage profiles (strictly pre-trial!)
        norms = np.linalg.norm(feeder_dist, axis=1, keepdims=True)
        feeder_normed = np.where(norms > 0, feeder_dist / np.maximum(norms, 1e-12), 0.0)
        spatial_sim = feeder_normed @ feeder_normed.T
        np.fill_diagonal(spatial_sim, 0.0)

        # Strictly pre-trial active risk set: birds seen in ANY flock prior to trial end
        # (Wait: to guarantee 100% zero leakage, define risk set strictly from flocks BEFORE t_trial_start,
        #  plus record how many discoverers are inside vs outside the pre-trial active set!)
        pre_active_mask = n_flocks_bird_pre > 0
        # Also compute exposure window flocks for 'pretrial_window'
        if window_hours > 0:
            pw_mask = (t_flock < t_trial_start) & (t_flock >= t_trial_start - window_hours * 3600.0)
            if rep == 1:
                pw_mask = pre_mask & (t_flock >= t_trial_start - window_hours * 3600.0)
        else:
            pw_mask = pre_mask
        G_pw = G[pw_mask].astype(np.float64)
        co_pw = np.rint(G_pw.T @ G_pw).astype(np.int64)
        np.fill_diagonal(co_pw, 0)

        # Pre-trial standardized log attendance
        log_att = np.log1p(n_flocks_bird_pre)
        act_vals = log_att[pre_active_mask]
        log_att_z = (log_att - act_vals.mean()) / max(act_vals.std(), 1e-9)

        # First discovery per (unit, pit) in this trial
        disc_df = grp_rep.groupby(["unit", "pit"], as_index=False)["date.time"].min()
        patches = []
        n_total_disc = 0
        n_in_risk = 0
        n_nonfirst = 0
        n_pos_exp = 0

        for unit, ugrp in disc_df.groupby("unit"):
            ugrp = ugrp.sort_values("date.time").reset_index(drop=True)
            t_patch_start = float(ugrp["date.time"].iloc[0])
            t_patch_end = float(t_trial_end)

            # Filter to birds in strictly pre-trial active risk set
            risk_birds = np.flatnonzero(pre_active_mask)
            risk_pos = {int(b): idx for idx, b in enumerate(risk_birds)}
            n_risk = len(risk_birds)

            # Restrict discovery sequence to birds in risk set (track excluded count transparently)
            seq = []
            for _, row in ugrp.iterrows():
                n_total_disc += 1
                pit = str(row["pit"])
                if pit in b2i and b2i[pit] in risk_pos:
                    n_in_risk += 1
                    seq.append((risk_pos[b2i[pit]], int(b2i[pit]), float(row["date.time"])))
            if len(seq) < 2:
                continue

            # Build per-event strictly causal exposure matrices!
            # For each discovery k >= 1 (after initial seed k=0), at time t_k:
            #   uninformed risk indices U_k, informed bird indices I_k = [(b_j, t_j) for j < k],
            #   and per-pair counts C_k of shape (len(U_k), len(I_k)) + SRI_k + spatial_k!
            events_k = []
            informed_list = [(seq[0][1], seq[0][2])]  # (global_bird_idx, t_disc)
            informed_local = {seq[0][0]}

            # Precompute covariates for risk_birds: [is_bluti, is_greti, log_att_z, pit_is_odd]
            Z_base = np.column_stack(
                [
                    is_bluti[risk_birds],
                    is_greti[risk_birds],
                    log_att_z[risk_birds],
                    pit_is_odd[risk_birds],
                ]
            )

            # Precompute submatrices on risk_birds
            sri_sub = sri_mat[np.ix_(risk_birds, risk_birds)]
            co_pw_sub = co_pw[np.ix_(risk_birds, risk_birds)]
            spat_sub = spatial_sim[np.ix_(risk_birds, risk_birds)]

            prev_t = seq[0][2]
            for k in range(1, len(seq)):
                loc_i, glob_i, t_k = seq[k]
                dt_hours = max((t_k - prev_t) / 3600.0, 1e-4)
                # Daylight-weighted exposure interval (fraction of [prev_t, t_k] in UTC 06:00-19:00)
                dt_daylight_h = daylight_hours(prev_t, t_k)
                prev_t = t_k

                uninf_mask = np.ones(n_risk, dtype=np.bool_)
                for il in informed_local:
                    uninf_mask[il] = False
                uninf_loc = np.flatnonzero(uninf_mask)
                uninf_glob = risk_birds[uninf_loc]
                target_pos_in_uninf = int(np.searchsorted(uninf_loc, loc_i))

                n_inf = len(informed_list)
                inf_loc = np.array([risk_pos[b] for b, _ in informed_list], dtype=np.int64)

                # Conventional pre-trial SRI matrix & summed exposure for each uninformed bird
                sri_mat_k = sri_sub[np.ix_(uninf_loc, inf_loc)]
                sri_vec = sri_mat_k.sum(axis=1)
                # Pre-trial spatial proximity to already-informed birds (mean cosine sim)
                spat_vec = spat_sub[np.ix_(uninf_loc, inf_loc)].mean(axis=1)

                # Pairwise encounter counts C_mat (n_uninf x n_inf) under chosen strictly causal exposure mode
                if exposure_mode == "pretrial_window":
                    C_mat = co_pw_sub[np.ix_(uninf_loc, inf_loc)].astype(np.float64)
                elif exposure_mode == "contemporaneous_post":
                    C_mat = np.zeros((len(uninf_loc), n_inf), dtype=np.float64)
                    hi = int(np.searchsorted(t_flock, t_k, side="left"))
                    for j_idx, (bj, tj) in enumerate(informed_list):
                        lo = int(np.searchsorted(t_flock, tj, side="right"))
                        if hi > lo:
                            sub_g = G[lo:hi]
                            j_pres = sub_g[:, bj]
                            if j_pres.any():
                                C_mat[:, j_idx] = sub_g[j_pres][:, uninf_glob].sum(axis=0)
                elif exposure_mode == "causal_rolling":
                    hi = int(np.searchsorted(t_flock, t_k, side="left"))
                    if window_hours > 0:
                        lo = int(np.searchsorted(t_flock, t_k - window_hours * 3600.0, side="left"))
                    else:
                        if rep == 1:
                            lo = 0
                        else:
                            lo = int(np.searchsorted(t_flock, float(t_flock[phase_arr == "during"][0]), side="left"))
                    if hi > lo:
                        sub_g = G[lo:hi]
                        G_u = sub_g[:, uninf_glob].astype(np.float64)
                        G_j = sub_g[:, [bj for bj, _ in informed_list]].astype(np.float64)
                        C_mat = np.rint(G_u.T @ G_j)
                    else:
                        C_mat = np.zeros((len(uninf_loc), n_inf), dtype=np.float64)
                else:
                    raise ValueError(f"Unknown exposure_mode: {exposure_mode}")

                n_nonfirst += 1
                if C_mat[target_pos_in_uninf].sum() > 0:
                    n_pos_exp += 1

                events_k.append(
                    {
                        "t_k": t_k,
                        "t_rel_h": (t_k - t_patch_start) / 3600.0,
                        "dt_h": dt_hours,
                        "dt_day_h": dt_daylight_h,
                        "target_pos": target_pos_in_uninf,
                        "n_uninf": len(uninf_loc),
                        "n_inf": n_inf,
                        "C_mat": C_mat,
                        "sri_mat": sri_mat_k,
                        "sri_vec": sri_vec,
                        "spat_vec": spat_vec,
                        "Z_uninf": Z_base[uninf_loc],
                    }
                )
                informed_list.append((glob_i, t_k))
                informed_local.add(loc_i)

            # Final right-censored tail interval from last discovery to trial end
            tail_day_h = daylight_hours(prev_t, t_patch_end)
            uninf_mask = np.ones(n_risk, dtype=np.bool_)
            for il in informed_local:
                uninf_mask[il] = False
            uninf_loc = np.flatnonzero(uninf_mask)
            inf_loc = np.array([risk_pos[b] for b, _ in informed_list], dtype=np.int64)
            sri_tail_mat = sri_sub[np.ix_(uninf_loc, inf_loc)]
            sri_tail = sri_tail_mat.sum(axis=1)
            spat_tail = spat_sub[np.ix_(uninf_loc, inf_loc)].mean(axis=1)
            if exposure_mode == "pretrial_window":
                C_tail = co_pw_sub[np.ix_(uninf_loc, inf_loc)].astype(np.float64)
            elif exposure_mode == "contemporaneous_post":
                C_tail = np.zeros((len(uninf_loc), len(informed_list)), dtype=np.float64)
                hi = int(np.searchsorted(t_flock, t_patch_end, side="left"))
                uninf_glob = risk_birds[uninf_loc]
                for j_idx, (bj, tj) in enumerate(informed_list):
                    lo = int(np.searchsorted(t_flock, tj, side="right"))
                    if hi > lo:
                        sub_g = G[lo:hi]
                        j_pres = sub_g[:, bj]
                        if j_pres.any():
                            C_tail[:, j_idx] = sub_g[j_pres][:, uninf_glob].sum(axis=0)
            else:
                hi = int(np.searchsorted(t_flock, t_patch_end, side="left"))
                if window_hours > 0:
                    lo = int(np.searchsorted(t_flock, t_patch_end - window_hours * 3600.0, side="left"))
                else:
                    lo = 0 if rep == 1 else int(np.searchsorted(t_flock, float(t_flock[phase_arr == "during"][0]), side="left"))
                if hi > lo:
                    sub_g = G[lo:hi]
                    C_tail = np.rint(
                        sub_g[:, risk_birds[uninf_loc]].astype(np.float64).T
                        @ sub_g[:, [bj for bj, _ in informed_list]].astype(np.float64)
                    )
                else:
                    C_tail = np.zeros((len(uninf_loc), len(informed_list)), dtype=np.float64)

            patches.append(
                {
                    "replica": rep,
                    "phase": trial_phase,
                    "unit": unit,
                    "n_risk": n_risk,
                    "n_discoveries": len(seq),
                    "events": events_k,
                    "tail": {
                        "dt_day_h": tail_day_h,
                        "C_mat": C_tail,
                        "sri_mat": sri_tail_mat,
                        "sri_vec": sri_tail,
                        "spat_vec": spat_tail,
                        "Z_uninf": Z_base[uninf_loc],
                    },
                }
            )

        trials_out.append({"replica": rep, "phase": trial_phase, "patches": patches})
        overlap_stats[int(rep)] = {
            "phase": trial_phase,
            "n_patches": len(patches),
            "n_total_disc": n_total_disc,
            "n_in_pretrial_risk": n_in_risk,
            "n_nonfirst_eval": n_nonfirst,
            "n_target_pos_exposure": n_pos_exp,
            "frac_target_pos_exposure": n_pos_exp / max(n_nonfirst, 1),
        }

    return trials_out, overlap_stats


def daylight_hours(t0: float, t1: float) -> float:
    """Hours within [t0, t1] falling inside UK winter daylight foraging window [06:00, 19:00] UTC."""
    if t1 <= t0:
        return 1e-4
    # Discretize in 5-minute steps or exact day-slice arithmetic
    d0 = int(math.floor(t0 / 86400.0))
    d1 = int(math.floor(t1 / 86400.0))
    tot = 0.0
    for d in range(d0, d1 + 1):
        a = max(t0, d * 86400.0 + 6.0 * 3600.0)
        b = min(t1, d * 86400.0 + 19.0 * 3600.0)
        if b > a:
            tot += (b - a) / 3600.0
    return max(tot, 1e-4)


# ---------------------------------------------------------------------------
# 3. Eight Competing Social Exposure Response Functions F_i(t; Psi)
# ---------------------------------------------------------------------------
def compute_exposure_score(
    model_name: str,
    C_mat: np.ndarray,
    sri_vec: np.ndarray,
    p_param: float,
    sri_mat: np.ndarray | None = None,
) -> np.ndarray:
    """Compute F_i(t; Psi) for all uninformed individuals at one discovery step."""
    if model_name == "asocial_null":
        return np.zeros(C_mat.shape[0], dtype=np.float64)
    if model_name == "linear_nbda_sri":
        return sri_vec
    if model_name == "sri_tie_concave":
        # Effort-normalized concave tie curvature: sum_j (A_ji^SRI)^alpha, alpha in (0, 1)
        A = sri_mat if sri_mat is not None else sri_vec[:, None]
        return np.where(A > 0.0, np.power(np.maximum(A, 1e-12), p_param), 0.0).sum(axis=1)
    if model_name == "sri_tie_convex":
        # Effort-normalized convex tie curvature: sum_j (A_ji^SRI)^alpha, alpha > 1
        A = sri_mat if sri_mat is not None else sri_vec[:, None]
        return np.where(A > 0.0, np.power(np.maximum(A, 1e-12), p_param), 0.0).sum(axis=1)
    if model_name == "sri_recipient_concave":
        # Effort-normalized recipient-level saturation: 1 - exp(-gamma * sum_j A_ji^SRI)
        return 1.0 - np.exp(-p_param * sri_vec)
    if model_name == "linear_exposure":
        return C_mat.sum(axis=1)
    if model_name == "distinct_informed_partners":
        return (C_mat > 0).sum(axis=1).astype(np.float64)
    if model_name == "tie_level_saturation":
        # sum_j [1 - (1 - p)^{c_ji}]
        q = 1.0 - p_param
        return (1.0 - np.power(q, C_mat)).sum(axis=1)
    if model_name == "recipient_level_saturation":
        # 1 - (1 - p)^{sum_j c_ji}
        q = 1.0 - p_param
        return 1.0 - np.power(q, C_mat.sum(axis=1))
    if model_name == "reinforcement_same_partner_r2":
        # sum_j P(Bin(c_ji, p) >= 2) = sum_j [1 - (1-p)^c - c*p*(1-p)^{c-1}]
        q = 1.0 - p_param
        qc = np.power(q, C_mat)
        # Avoid 0 * q^{-1}
        qcm1 = np.where(C_mat >= 1, np.power(q, np.maximum(C_mat - 1.0, 0.0)), 0.0)
        psi2 = np.clip(1.0 - qc - C_mat * p_param * qcm1, 0.0, 1.0)
        return psi2.sum(axis=1)
    if model_name == "reinforcement_distinct_tutors_r2":
        # Exact Poisson-binomial P(>= 2 distinct informed partners transmit), q_ji = (1-p)^{c_ji}
        q = 1.0 - p_param
        q_mat = np.power(q, C_mat)  # (n_uninf, n_inf)
        p_mat = 1.0 - q_mat
        n_u, n_j = q_mat.shape
        if n_j < 2:
            return np.zeros(n_u, dtype=np.float64)
        # Vectorized exact prefix/suffix products: dp0 = prod_j q_j, dp1 = sum_j p_j * prod_{k!=j} q_k
        pref = np.ones((n_u, n_j), dtype=np.float64)
        if n_j > 1:
            pref[:, 1:] = np.cumprod(q_mat[:, :-1], axis=1)
        suff = np.ones((n_u, n_j), dtype=np.float64)
        if n_j > 1:
            suff[:, :-1] = np.cumprod(q_mat[:, :0:-1], axis=1)[:, ::-1]
        dp0 = pref[:, -1] * q_mat[:, -1]
        dp1 = np.sum(p_mat * pref * suff, axis=1)
        return np.clip(1.0 - dp0 - dp1, 0.0, 1.0)
    raise ValueError(f"Unknown model_name: {model_name}")


MODELS_WITH_P = {
    "tie_level_saturation",
    "recipient_level_saturation",
    "reinforcement_same_partner_r2",
    "reinforcement_distinct_tutors_r2",
    "sri_tie_concave",
    "sri_tie_convex",
    "sri_recipient_concave",
}

ALL_MODELS = [
    "asocial_null",
    "linear_nbda_sri",
    "sri_tie_concave",
    "sri_recipient_concave",
    "sri_tie_convex",
    "linear_exposure",
    "distinct_informed_partners",
    "tie_level_saturation",
    "recipient_level_saturation",
    "reinforcement_same_partner_r2",
    "reinforcement_distinct_tutors_r2",
]


# ---------------------------------------------------------------------------
# 4. Exact OADA & TADA Likelihoods, Training Calibration & Held-Out Evaluation
# ---------------------------------------------------------------------------
def _covariate_design(ev: dict, cov_mode: str) -> np.ndarray:
    """Return covariate matrix X (n_uninf x d) for requested covariate set."""
    Z = ev["Z_uninf"]  # [is_bluti, is_greti, log_att_z, pit_is_odd]
    if cov_mode == "none":
        return np.zeros((Z.shape[0], 0), dtype=np.float64)
    if cov_mode == "species":
        return Z[:, 0:2]
    if cov_mode == "attendance":
        return Z[:, 2:3]
    if cov_mode == "spatial":
        return ev["spat_vec"][:, None]
    if cov_mode == "parity":
        return Z[:, 3:4]
    if cov_mode == "all_covariates":
        return np.column_stack([Z[:, 0:4], ev["spat_vec"]])
    raise ValueError(f"Unknown cov_mode: {cov_mode}")


def oada_neg_loglik(
    params: np.ndarray,
    patches: list[dict],
    model_name: str,
    cov_mode: str,
    l2_reg: float = 1e-3,
    fixed_p: float | None = None,
) -> float:
    """Exact Order-of-Acquisition NBDA negative partial log-likelihood."""
    idx = 0
    if model_name != "asocial_null":
        log_s = float(np.clip(params[idx], -15.0, 15.0))
        s = math.exp(log_s)
        idx += 1
    else:
        s = 0.0

    if model_name in MODELS_WITH_P:
        if fixed_p is None:
            logit_p = float(np.clip(params[idx], -10.0, 10.0))
            p_param = 1.0 / (1.0 + math.exp(-logit_p))
            idx += 1
        else:
            p_param = fixed_p
    else:
        p_param = 0.1

    beta = params[idx:]
    nll = 0.0
    for patch in patches:
        for ev in patch["events"]:
            X = _covariate_design(ev, cov_mode)
            base = np.exp(np.clip(X @ beta, -10.0, 10.0)) if X.shape[1] > 0 else np.ones(ev["n_uninf"], dtype=np.float64)
            F = compute_exposure_score(model_name, ev["C_mat"], ev["sri_vec"], p_param)
            w = base + s * F
            denom = float(w.sum())
            num = float(w[ev["target_pos"]])
            if num <= 0.0 or denom <= 0.0:
                return 1e9
            nll -= math.log(num / denom)

    if len(beta) > 0:
        nll += 0.5 * l2_reg * float(np.dot(beta, beta))
    return nll


def _oada_nll_and_grad(
    params: np.ndarray,
    X_list: list[np.ndarray],
    F_list: list[np.ndarray],
    tgt_list: list[int],
    has_s: bool,
    l2_reg: float = 1e-3,
) -> tuple[float, np.ndarray]:
    """Exact OADA negative partial log-likelihood and analytical gradient with precomputed X and F."""
    if has_s:
        s = math.exp(float(np.clip(params[0], -15.0, 15.0)))
        beta = params[1:]
    else:
        s = 0.0
        beta = params
    nll = 0.0
    g_ls = 0.0
    g_b = np.zeros_like(beta)
    has_cov = len(beta) > 0
    for X, F, tgt in zip(X_list, F_list, tgt_list):
        if has_cov:
            base = np.exp(np.clip(X @ beta, -10.0, 10.0))
            w = base + s * F
        else:
            w = 1.0 + s * F
        denom = float(w.sum())
        num = float(w[tgt])
        if num <= 0.0 or denom <= 0.0:
            grad = np.zeros_like(params)
            return 1e9, grad
        nll -= math.log(num / denom)
        if has_s:
            g_ls -= (s * float(F[tgt])) / num - (s * float(F.sum())) / denom
        if has_cov:
            g_b -= (float(base[tgt]) / num) * X[tgt] - (base @ X) / denom
    if has_cov:
        nll += 0.5 * l2_reg * float(np.dot(beta, beta))
        g_b += l2_reg * beta
    return nll, (np.r_[g_ls, g_b] if has_s else g_b)


def fit_model_on_patches(
    train_patches: list[dict],
    model_name: str,
    cov_mode: str,
) -> dict:
    """Calibrate (s, p, beta, lambda_0) strictly on training trials (zero test-trial peeking)."""
    events_flat = [ev for patch in train_patches for ev in patch["events"]]
    X_list = [_covariate_design(ev, cov_mode) for ev in events_flat]
    tgt_list = [ev["target_pos"] for ev in events_flat]
    d_cov = X_list[0].shape[1]

    if model_name == "asocial_null":
        F_zeros = [np.zeros(ev["n_uninf"], dtype=np.float64) for ev in events_flat]
        if d_cov == 0:
            beta_hat = np.zeros(0, dtype=np.float64)
        else:
            res = optimize.minimize(
                _oada_nll_and_grad,
                np.zeros(d_cov),
                args=(X_list, F_zeros, tgt_list, False),
                jac=True,
                method="BFGS",
            )
            beta_hat = res.x
        s_hat, p_hat = 0.0, np.nan
    elif model_name in MODELS_WITH_P:
        if model_name == "sri_tie_concave":
            p_grid = [0.20, 0.35, 0.45, 0.55, 0.65, 0.75, 0.85, 0.95]
            p_bounds = (0.10, 0.99)
        elif model_name == "sri_tie_convex":
            p_grid = [1.05, 1.25, 1.50, 2.00, 3.00]
            p_bounds = (1.01, 4.00)
        elif model_name == "sri_recipient_concave":
            p_grid = [0.1, 0.3, 0.7, 1.5, 3.0, 6.0, 12.0, 25.0]
            p_bounds = (0.05, 40.0)
        else:
            p_grid = [0.001, 0.003, 0.01, 0.025, 0.05, 0.10, 0.20, 0.35, 0.55, 0.80]
            p_bounds = (1e-4, 0.99)

        best_nll = float("inf")
        best_x = None
        best_p = p_grid[0]
        for pg in p_grid:
            F_list = [compute_exposure_score(model_name, ev["C_mat"], ev["sri_vec"], pg, ev["sri_mat"]) for ev in events_flat]
            x0 = np.zeros(1 + d_cov, dtype=np.float64)
            res = optimize.minimize(
                _oada_nll_and_grad,
                x0,
                args=(X_list, F_list, tgt_list, True),
                jac=True,
                method="BFGS",
            )
            if res.fun < best_nll:
                best_nll = float(res.fun)
                best_p = pg
                best_x = res.x.copy()

        lo_p = max(p_bounds[0], best_p / 2.2)
        hi_p = min(p_bounds[1], best_p * 2.2)

        def _prof_obj(pp: float) -> float:
            Fl = [compute_exposure_score(model_name, ev["C_mat"], ev["sri_vec"], pp, ev["sri_mat"]) for ev in events_flat]
            r = optimize.minimize(_oada_nll_and_grad, best_x, args=(X_list, Fl, tgt_list, True), jac=True, method="BFGS")
            return float(r.fun)

        opt_p = optimize.minimize_scalar(_prof_obj, bounds=(lo_p, hi_p), method="bounded", options={"xatol": 1e-3, "maxiter": 10})
        p_cand = float(opt_p.x)
        F_cand = [compute_exposure_score(model_name, ev["C_mat"], ev["sri_vec"], p_cand, ev["sri_mat"]) for ev in events_flat]
        res_f = optimize.minimize(_oada_nll_and_grad, best_x, args=(X_list, F_cand, tgt_list, True), jac=True, method="BFGS")
        if res_f.fun <= best_nll:
            p_hat = p_cand
            xf = res_f.x
        else:
            p_hat = best_p
            xf = best_x
        s_hat = math.exp(float(np.clip(xf[0], -15.0, 15.0)))
        beta_hat = xf[1:]
    else:
        F_list = [compute_exposure_score(model_name, ev["C_mat"], ev["sri_vec"], 0.1, ev["sri_mat"]) for ev in events_flat]
        best_nll = float("inf")
        best_x = None
        for ls0 in (-3.0, 0.0, 3.0):
            x0 = np.zeros(1 + d_cov, dtype=np.float64)
            x0[0] = ls0
            res = optimize.minimize(
                _oada_nll_and_grad,
                x0,
                args=(X_list, F_list, tgt_list, True),
                jac=True,
                method="BFGS",
            )
            if res.fun < best_nll:
                best_nll = float(res.fun)
                best_x = res.x
        s_hat = math.exp(float(np.clip(best_x[0], -15.0, 15.0)))
        p_hat = np.nan
        beta_hat = best_x[1:]

    # Closed-form MLE of baseline continuous-time hazard lambda_0 (per daylight hour) on training trials:
    total_events = 0
    total_hazard_int = 0.0
    for patch in train_patches:
        for ev in patch["events"]:
            X = _covariate_design(ev, cov_mode)
            base = np.exp(np.clip(X @ beta_hat, -10.0, 10.0)) if X.shape[1] > 0 else np.ones(ev["n_uninf"])
            F = compute_exposure_score(model_name, ev["C_mat"], ev["sri_vec"], p_hat if np.isfinite(p_hat) else 0.1, ev["sri_mat"])
            total_events += 1
            total_hazard_int += ev["dt_day_h"] * float((base + s_hat * F).sum())
        tl = patch["tail"]
        X_t = _covariate_design({"Z_uninf": tl["Z_uninf"], "spat_vec": tl["spat_vec"]}, cov_mode)
        base_t = np.exp(np.clip(X_t @ beta_hat, -10.0, 10.0)) if X_t.shape[1] > 0 else np.ones(len(tl["sri_vec"]))
        F_t = compute_exposure_score(model_name, tl["C_mat"], tl["sri_vec"], p_hat if np.isfinite(p_hat) else 0.1, tl["sri_mat"])
        total_hazard_int += tl["dt_day_h"] * float((base_t + s_hat * F_t).sum())

    lam0_hat = total_events / max(total_hazard_int, 1e-12)
    return {
        "s": float(s_hat),
        "p": float(p_hat) if np.isfinite(p_hat) else np.nan,
        "beta": beta_hat,
        "lam0": float(lam0_hat),
    }


def evaluate_model_on_patches(
    test_patches: list[dict],
    fit: dict,
    model_name: str,
    cov_mode: str,
) -> dict:
    """Evaluate frozen model on held-out trial patches (OADA LL, TADA LL, ranking AUC/MRR/TopK, cum. curve)."""
    s = fit["s"]
    p = fit["p"] if np.isfinite(fit["p"]) else 0.1
    beta = fit["beta"]
    lam0 = fit["lam0"]

    oada_ll = 0.0
    tada_ll = 0.0
    n_events = 0
    aucs = []
    mrrs = []
    top5 = []
    top10 = []
    top1 = []
    patch_rows = []

    cum_obs_all = []
    cum_pred_all = []

    for patch in test_patches:
        p_oada = 0.0
        p_tada = 0.0
        p_aucs = []
        cum_pred = 0.0
        cum_obs = 0.0

        for ev in patch["events"]:
            X = _covariate_design(ev, cov_mode)
            base = np.exp(np.clip(X @ beta, -10.0, 10.0)) if X.shape[1] > 0 else np.ones(ev["n_uninf"])
            F = compute_exposure_score(model_name, ev["C_mat"], ev["sri_vec"], p, ev["sri_mat"])
            w = base + s * F
            denom = float(w.sum())
            w_tgt = float(w[ev["target_pos"]])

            ll_step = math.log(max(w_tgt / max(denom, 1e-15), 1e-15))
            p_oada += ll_step
            oada_ll += ll_step

            # TADA continuous-time discovery log-likelihood
            inc_haz = lam0 * ev["dt_day_h"] * denom
            tada_step = math.log(max(lam0 * w_tgt, 1e-15)) - inc_haz
            p_tada += tada_step
            tada_ll += tada_step

            # Cumulative expected discoveries integrated along the held-out hazard trajectory
            cum_pred += inc_haz
            cum_obs += 1.0
            cum_obs_all.append(cum_obs)
            cum_pred_all.append(cum_pred)

            # Next-discoverer ranking metrics (tie-aware!)
            greater = int(np.sum(w > w_tgt))
            equal = int(np.sum(w == w_tgt))
            less = int(np.sum(w < w_tgt))
            # Exact tie-adjusted rank (1-indexed) and AUC
            avg_rank = greater + 0.5 * (equal + 1.0)
            n_others = ev["n_uninf"] - 1
            auc_k = (less + 0.5 * (equal - 1)) / max(n_others, 1)
            aucs.append(auc_k)
            p_aucs.append(auc_k)
            mrrs.append(1.0 / avg_rank)
            top1.append(1.0 if avg_rank <= 1.0 else 0.0)
            top5.append(1.0 if avg_rank <= 5.0 else 0.0)
            top10.append(1.0 if avg_rank <= 10.0 else 0.0)
            n_events += 1

        # Add tail survival integral to TADA LL
        tl = patch["tail"]
        X_t = _covariate_design({"Z_uninf": tl["Z_uninf"], "spat_vec": tl["spat_vec"]}, cov_mode)
        base_t = np.exp(np.clip(X_t @ beta, -10.0, 10.0)) if X_t.shape[1] > 0 else np.ones(len(tl["sri_vec"]))
        F_t = compute_exposure_score(model_name, tl["C_mat"], tl["sri_vec"], p, tl["sri_mat"])
        tail_haz = lam0 * tl["dt_day_h"] * float((base_t + s * F_t).sum())
        p_tada -= tail_haz
        tada_ll -= tail_haz

        patch_rows.append(
            {
                "replica": patch["replica"],
                "phase": patch["phase"],
                "unit": patch["unit"],
                "n_events": len(patch["events"]),
                "oada_ll": p_oada,
                "tada_ll": p_tada,
                "mean_auc": float(np.mean(p_aucs)) if p_aucs else np.nan,
                "obs_total_nonfirst": cum_obs,
                "pred_total_nonfirst": cum_pred + tail_haz,
            }
        )

    co = np.asarray(cum_obs_all, dtype=np.float64)
    cp = np.asarray(cum_pred_all, dtype=np.float64)
    cum_r = float(stats.pearsonr(co, cp)[0]) if len(co) >= 4 and np.std(cp) > 1e-12 else np.nan
    cum_mae = float(np.mean(np.abs(co - cp))) if len(co) else np.nan
    cum_rmse = float(np.sqrt(np.mean((co - cp) ** 2))) if len(co) else np.nan

    return {
        "n_events": n_events,
        "oada_ll": float(oada_ll),
        "oada_ll_per_event": float(oada_ll / max(n_events, 1)),
        "tada_ll": float(tada_ll),
        "tada_ll_per_event": float(tada_ll / max(n_events, 1)),
        "next_disc_auc": float(np.mean(aucs)) if aucs else np.nan,
        "next_disc_mrr": float(np.mean(mrrs)) if mrrs else np.nan,
        "next_disc_top1": float(np.mean(top1)) if top1 else np.nan,
        "next_disc_top5": float(np.mean(top5)) if top5 else np.nan,
        "next_disc_top10": float(np.mean(top10)) if top10 else np.nan,
        "cum_curve_r": cum_r,
        "cum_curve_mae": cum_mae,
        "cum_curve_rmse": cum_rmse,
        "patch_rows": patch_rows,
    }


def run_validation_suite(
    trials: list[dict],
    exposure_tag: str,
    cov_mode: str,
    models: list[str] = ALL_MODELS,
) -> tuple[list[dict], list[dict]]:
    """Run LOTO-5, LOTO-4 (manipulation only), Pre->Manip, and Manip->Pre splits."""
    trial_map = {t["replica"]: t["patches"] for t in trials}

    splits = [
        ("LOTO_all5", [(r, [k for k in (1, 2, 3, 4, 5) if k != r], [r]) for r in (1, 2, 3, 4, 5)]),
        ("LOTO_manip4", [(r, [k for k in (2, 3, 4, 5) if k != r], [r]) for r in (2, 3, 4, 5)]),
        ("transfer_pre_to_manip", [("1->2..5", [1], [2, 3, 4, 5])]),
        ("transfer_manip_to_pre", [("2..5->1", [2, 3, 4, 5], [1])]),
    ]

    summary_rows = []
    patch_detail_rows = []

    for split_name, fold_defs in splits:
        for mname in models:
            tot_oada = 0.0
            tot_tada = 0.0
            tot_n = 0
            all_patch_rows = []
            s_vals, p_vals = [], []
            fold_aucs, fold_mrrs, fold_t1, fold_t5, fold_t10 = [], [], [], [], []
            cum_obs_list, cum_pred_list = [], []

            for fold_id, tr_reps, te_reps in fold_defs:
                tr_patches = [p for r in tr_reps for p in trial_map[r]]
                te_patches = [p for r in te_reps for p in trial_map[r]]
                fit = fit_model_on_patches(tr_patches, mname, cov_mode)
                ev = evaluate_model_on_patches(te_patches, fit, mname, cov_mode)
                tot_oada += ev["oada_ll"]
                tot_tada += ev["tada_ll"]
                tot_n += ev["n_events"]
                s_vals.append(fit["s"])
                if np.isfinite(fit["p"]):
                    p_vals.append(fit["p"])
                fold_aucs.append(ev["next_disc_auc"] * ev["n_events"])
                fold_mrrs.append(ev["next_disc_mrr"] * ev["n_events"])
                fold_t1.append(ev["next_disc_top1"] * ev["n_events"])
                fold_t5.append(ev["next_disc_top5"] * ev["n_events"])
                fold_t10.append(ev["next_disc_top10"] * ev["n_events"])
                for pr in ev["patch_rows"]:
                    pr_full = {
                        "exposure_regime": exposure_tag,
                        "cov_mode": cov_mode,
                        "split": split_name,
                        "fold": str(fold_id),
                        "model": mname,
                        **pr,
                    }
                    all_patch_rows.append(pr_full)
                    cum_obs_list.append(pr["obs_total_nonfirst"])
                    cum_pred_list.append(pr["pred_total_nonfirst"])

            patch_detail_rows.extend(all_patch_rows)
            co = np.asarray(cum_obs_list)
            cp = np.asarray(cum_pred_list)
            patch_r = float(stats.pearsonr(co, cp)[0]) if len(co) >= 4 and np.std(cp) > 1e-12 else np.nan
            patch_mae = float(np.mean(np.abs(co - cp))) if len(co) else np.nan
            summary_rows.append(
                {
                    "exposure_regime": exposure_tag,
                    "cov_mode": cov_mode,
                    "split": split_name,
                    "model": mname,
                    "n_events": tot_n,
                    "n_patches": len(all_patch_rows),
                    "oada_ll": tot_oada,
                    "oada_ll_per_event": tot_oada / max(tot_n, 1),
                    "tada_ll": tot_tada,
                    "tada_ll_per_event": tot_tada / max(tot_n, 1),
                    "next_disc_auc": sum(fold_aucs) / max(tot_n, 1),
                    "next_disc_mrr": sum(fold_mrrs) / max(tot_n, 1),
                    "next_disc_top1": sum(fold_t1) / max(tot_n, 1),
                    "next_disc_top5": sum(fold_t5) / max(tot_n, 1),
                    "next_disc_top10": sum(fold_t10) / max(tot_n, 1),
                    "patch_cum_r": patch_r,
                    "patch_cum_mae": patch_mae,
                    "mean_cal_s": float(np.mean(s_vals)),
                    "mean_cal_p": float(np.mean(p_vals)) if p_vals else np.nan,
                }
            )
    return summary_rows, patch_detail_rows


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment 2: Wild Songbird Information Diffusion (Firth et al. 2016)")
    parser.add_argument(
        "--rdata",
        type=str,
        default="",
        help="Path to Firth et al. 2016 dryad_data.RData (defaults to <atlas_dir>/raw_interventions/firth2016/dryad_data.RData)",
    )
    args = parser.parse_args()

    t0 = pytime.time()
    paths = get_paths()
    rdata_path = (
        Path(args.rdata)
        if args.rdata
        else (paths.atlas_dir / "raw_interventions" / "firth2016" / "dryad_data.RData")
    )
    if not rdata_path.exists():
        raise FileNotFoundError(
            f"Firth et al. (2016) archive not found at {rdata_path}. "
            "Download dryad_data.RData from Dryad doi:10.5061/dryad.6h4t2 or Zenodo mirror 5018602."
        )

    print(f"[Exp 2] Loading Firth, Sheldon & Farine (2016) archive: {rdata_path}", flush=True)
    data = load_firth_2016(rdata_path)

    all_summary = []
    all_patches = []
    overlap_report = {}

    # Primary exposure regimes:
    #   1. strictly_causal_contemporaneous : t_j < t_flock < t_i
    #   2. pretrial_14d                    : pre-trial 14-day flocks strictly before trial start
    #   3. causal_rolling_{24h,72h,168h,full_phase} : observation-window sensitivity
    regimes = [
        ("contemporaneous_post", "contemporaneous_post", -1.0),
        ("pretrial_14d", "pretrial_window", 336.0),
        ("causal_rolling_24h", "causal_rolling", 24.0),
        ("causal_rolling_72h", "causal_rolling", 72.0),
        ("causal_rolling_168h", "causal_rolling", 168.0),
        ("causal_rolling_full_phase", "causal_rolling", -1.0),
    ]

    # Run regimes & covariate modes in parallel across CPU cores!
    regime_trials = {}
    for tag, mode, wh in regimes:
        trials, ov = build_trial_events(data, exposure_mode=mode, window_hours=wh)
        regime_trials[tag] = trials
        overlap_report[tag] = ov
    print(f"[Exp 2] Built all {len(regimes)} strictly causal exposure regimes in {pytime.time() - t0:.1f}s", flush=True)

    tasks_v = []
    for tag, _, _ in regimes:
        cov_list = (
            ["none", "species", "attendance", "spatial", "parity", "all_covariates"]
            if tag in ("contemporaneous_post", "pretrial_14d", "causal_rolling_168h")
            else ["none", "all_covariates"]
        )
        for cov in cov_list:
            tasks_v.append((regime_trials[tag], tag, cov))

    with concurrent.futures.ProcessPoolExecutor(max_workers=min(24, len(tasks_v))) as ex:
        futs = {ex.submit(run_validation_suite, tr, tg, cv): (tg, cv) for tr, tg, cv in tasks_v}
        for fut in concurrent.futures.as_completed(futs):
            tg, cv = futs[fut]
            s_rows, p_rows = fut.result()
            all_summary.extend(s_rows)
            all_patches.extend(p_rows)
            print(f"[Exp 2] Done ({tg}, cov={cv}) [{pytime.time() - t0:.1f}s]", flush=True)

    df_sum = pd.DataFrame(all_summary)
    df_patch = pd.DataFrame(all_patches)

    # Add delta_oada_ll relative to asocial_null and relative to linear_nbda_sri within each (regime, cov, split)
    null_map = (
        df_sum[df_sum["model"] == "asocial_null"]
        .set_index(["exposure_regime", "cov_mode", "split"])[["oada_ll", "tada_ll", "next_disc_auc"]]
        .rename(columns={"oada_ll": "null_oada_ll", "tada_ll": "null_tada_ll", "next_disc_auc": "null_auc"})
    )
    sri_map = (
        df_sum[df_sum["model"] == "linear_nbda_sri"]
        .set_index(["exposure_regime", "cov_mode", "split"])[["oada_ll", "tada_ll", "next_disc_auc"]]
        .rename(columns={"oada_ll": "sri_oada_ll", "tada_ll": "sri_tada_ll", "next_disc_auc": "sri_auc"})
    )
    df_sum = df_sum.join(null_map, on=["exposure_regime", "cov_mode", "split"]).join(
        sri_map, on=["exposure_regime", "cov_mode", "split"]
    )
    df_sum["delta_oada_vs_null"] = df_sum["oada_ll"] - df_sum["null_oada_ll"]
    df_sum["delta_oada_vs_sri"] = df_sum["oada_ll"] - df_sum["sri_oada_ll"]
    df_sum["delta_tada_vs_null"] = df_sum["tada_ll"] - df_sum["null_tada_ll"]
    df_sum["delta_tada_vs_sri"] = df_sum["tada_ll"] - df_sum["sri_tada_ll"]

    # Patch-level paired Wilcoxon / bootstrap tests for key contrasts (treating patches within trials as blocks)
    paired_tests = []
    for tag in ("contemporaneous_post", "pretrial_14d", "causal_rolling_168h"):
        for cov in ("none", "all_covariates"):
            for sp in ("LOTO_all5", "LOTO_manip4"):
                sub = df_patch[
                    (df_patch["exposure_regime"] == tag)
                    & (df_patch["cov_mode"] == cov)
                    & (df_patch["split"] == sp)
                ]
                piv = sub.pivot_table(index=["replica", "unit"], columns="model", values="oada_ll")
                for m_cand in (
                    "sri_tie_concave",
                    "sri_recipient_concave",
                    "sri_tie_convex",
                    "tie_level_saturation",
                    "recipient_level_saturation",
                    "distinct_informed_partners",
                    "reinforcement_same_partner_r2",
                    "reinforcement_distinct_tutors_r2",
                    "linear_exposure",
                ):
                    for m_ref in ("asocial_null", "linear_nbda_sri", "linear_exposure"):
                        if m_cand == m_ref or m_cand not in piv.columns or m_ref not in piv.columns:
                            continue
                        diffs = (piv[m_cand] - piv[m_ref]).dropna().to_numpy()
                        # Trial-level aggregated differences (independent trials)
                        tr_diffs = (piv[m_cand] - piv[m_ref]).groupby(level=0).sum().to_numpy()
                        try:
                            _, p_wilc = stats.wilcoxon(diffs)
                        except Exception:
                            p_wilc = np.nan
                        paired_tests.append(
                            {
                                "exposure_regime": tag,
                                "cov_mode": cov,
                                "split": sp,
                                "model": m_cand,
                                "vs_baseline": m_ref,
                                "total_delta_oada_ll": float(diffs.sum()),
                                "n_patches": int(len(diffs)),
                                "n_patches_improved": int(np.sum(diffs > 0)),
                                "n_trials": int(len(tr_diffs)),
                                "n_trials_improved": int(np.sum(tr_diffs > 0)),
                                "patch_wilcoxon_p": float(p_wilc),
                            }
                        )

    df_paired = pd.DataFrame(paired_tests)

    df_sum.to_csv(paths.data_dir / "exp2_songbird_nbda_summary.csv", index=False)
    df_patch.to_csv(paths.data_dir / "exp2_songbird_nbda_patches.csv", index=False)
    df_paired.to_csv(paths.data_dir / "exp2_songbird_nbda_paired_tests.csv", index=False)
    (paths.data_dir / "exp2_songbird_manifest.json").write_text(
        json.dumps(
            {
                "dataset": "Firth, Sheldon & Farine (2016), Biology Letters 12:20160144",
                "doi": "10.5061/dryad.6h4t2",
                "zenodo_mirror": "10.5281/zenodo.5018602",
                "elapsed_sec": round(pytime.time() - t0, 2),
                "overlap_report": overlap_report,
            },
            indent=2,
        )
    )

    print("\n================ EXP 2: SONGBIRD LOTO-5 SUMMARY (cov_mode=none) ================")
    for tag in ("contemporaneous_post", "pretrial_14d", "causal_rolling_168h"):
        sub = df_sum[
            (df_sum["exposure_regime"] == tag)
            & (df_sum["cov_mode"] == "none")
            & (df_sum["split"] == "LOTO_all5")
        ].sort_values("oada_ll", ascending=False)
        print(f"\n--- Regime: {tag} ---")
        print(
            sub[
                [
                    "model",
                    "oada_ll",
                    "delta_oada_vs_null",
                    "delta_oada_vs_sri",
                    "tada_ll",
                    "next_disc_auc",
                    "next_disc_top5",
                    "mean_cal_s",
                    "mean_cal_p",
                ]
            ].to_string(index=False)
        )

    print("\n================ EXP 2: SONGBIRD LOTO-5 SUMMARY (cov_mode=all_covariates) ================")
    for tag in ("contemporaneous_post", "pretrial_14d", "causal_rolling_168h"):
        sub = df_sum[
            (df_sum["exposure_regime"] == tag)
            & (df_sum["cov_mode"] == "all_covariates")
            & (df_sum["split"] == "LOTO_all5")
        ].sort_values("oada_ll", ascending=False)
        print(f"\n--- Regime: {tag} (+ all covariates) ---")
        print(
            sub[
                [
                    "model",
                    "oada_ll",
                    "delta_oada_vs_null",
                    "delta_oada_vs_sri",
                    "tada_ll",
                    "next_disc_auc",
                    "next_disc_top5",
                    "mean_cal_s",
                    "mean_cal_p",
                ]
            ].to_string(index=False)
        )


if __name__ == "__main__":
    main()
