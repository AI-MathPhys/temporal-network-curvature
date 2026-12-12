#!/usr/bin/env python3
"""Experiment 4 (Figure 4): 6-Tier Neural Surrogate Hierarchy (A-F) Across 60 IBL Brain-Wide Map Mice.

Strengthens the neuronal observation-renormalization analysis from 19 mice / 3 surrogates
to 61 sessions across 60 unique mice spanning all 12 International Brain Laboratory (IBL)
Brain-Wide Map laboratories and major anatomical macro-regions (Isocortex, Hippocampus,
Thalamus, Striatum, Midbrain, Olfactory/Hindbrain), incorporating full behavioural streams
(visual stimulus trials, choice, reward feedback, and rotary wheel velocity).

Evaluates the exact degree-k log-likelihood coarsening contrast Delta l_k(Delta t) across
Delta t in {2, 5, 10, 20, 50, 100, 250, 500} ms for REAL spike trains vs. the 6-tier
surrogate hierarchy:
  - Tier A (surr_A_stationary_isi)   : Independent stationary per-neuron ISI permutation.
  - Tier B (surr_B_rate_timing)      : Independent slow-rate (10 s) + Gamma renewal timing.
  - Tier C (surr_C_trial_stimulus)   : Stimulus- & trial-conditioned PSTH spike resampling
                                       (preserves stimulus-evoked firing across left/right/zero contrasts).
  - Tier D (surr_D_behaviour)        : Behaviour-conditioned firing-rate resampling stratified
                                       by rotary wheel movement state, task epoch, choice, and feedback.
  - Tier E (surr_E_shared_latent)    : Rank-3 shared latent population-activity inhomogeneous
                                       Poisson surrogate (100 ms bins; captures slow shared brain-state waves).
  - Tier F (surr_F_jitter_{5,10,25,50,100}ms): Exact disjoint-interval conditional spike jitter
                                       preserving ALL rate, trial, behaviour, and shared population
                                       structure coarser than Delta_J.

Stratifies results across:
  1. All 60 unique mice (animal-clustered simultaneous max-t 95% confidence bands).
  2. Anatomical macro-regions (Isocortex, HPF, Thalamus, Striatum, Midbrain).
  3. All 12 IBL laboratories.
  4. Behavioural state (Active wheel movement vs. Quiescent epochs).
  5. Held-out animal replication (original 19-mouse cohort vs. newly added unseen mice).

Outputs
-------
  data/fig45_exp4_ibl_surrogates.csv
  data/fig45_exp4_ibl_surrogates.json
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import math
import multiprocessing as mp
import os
import sys
import time as pytime
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import stats

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exp_val9_coarsening_and_neuropixels import (  # noqa: E402
    _cofire_pairs_shifted,
    _inhomogeneous_renewal_surrogate,
    _neural_cliques_shifted,
    _score_events_dual_configurable as _score_exact_degk_and_deg1,
)
from temporal_curvature.paths import get_paths

_P = get_paths()
DATA_DIR = _P.data_dir

DT_GRID_MS = [2, 5, 10, 20, 50, 100, 200, 500]
JITTER_GRID_MS = [5, 10, 25, 50, 100]
WINDOW_S = 300.0
MAX_UNITS = 16


def map_acronym_to_macro_region(acr: str) -> str:
    """Map Allen CCF mouse brain acronym to 6 canonical macro-regions."""
    if not isinstance(acr, str) or not acr or acr in ("void", "root"):
        return "Other"
    a = acr.strip()
    # Isocortex prefixes
    iso_pfx = (
        "MO", "SS", "VIS", "AUD", "AC", "PL", "IL", "ORB", "AI", "RSP",
        "PTL", "TEa", "ECT", "PERI", "FRP", "GU", "VISC",
    )
    if a.startswith(iso_pfx) and not a.startswith("VISC_") and not a.startswith("MO_") and a != "APN":
        # Avoid matching non-cortex acronyms like 'AON' or 'APN'
        if not a.startswith(("AO", "AP")):
            return "Isocortex"
    # Hippocampal formation
    if a.startswith(("CA1", "CA2", "CA3", "DG", "SUB", "ProS", "PRE", "POST", "PAR", "ENT", "HPF")):
        return "Hippocampus"
    # Thalamus
    th_set = {
        "LP", "PO", "VPM", "VPL", "LD", "POL", "Eth", "RT", "MD", "VAL", "VM",
        "AV", "AM", "AD", "CL", "CM", "LGd", "LGv", "PF", "PVT", "RE", "SGN",
        "TH", "IMD", "PCN", "PT", "SMT", "SPFp", "MGd", "MGv", "MGm", "PIL", "PP",
    }
    if a in th_set or a.startswith(("VPL", "VPM", "LGd", "LGv", "MG", "MD", "PO", "LD", "LP", "VAL")):
        return "Thalamus"
    # Striatum / Pallidum
    if a in ("CP", "STR", "ACB", "GPe", "GPi", "SI", "SNr", "OT", "FS", "PAL", "STRd", "STRv") or a.startswith(("LS", "EP", "CP")):
        return "Striatum"
    # Midbrain
    mb_set = {"APN", "MRN", "PAG", "VTA", "SNc", "RN", "PPT", "NOT", "OP", "MB", "PRNr", "PRNc", "PPN", "RR", "CUN", "CLI", "DR", "NB"}
    if a in mb_set or a.startswith(("SC", "IC", "MRN", "APN", "PAG", "MB")):
        return "Midbrain"
    # Olfactory / Amygdala / Cerebellum / Hindbrain
    if a.startswith(("PIR", "OLF", "AON", "TT", "DP", "CLA", "BLA", "BMA", "LA", "CENT", "CUL", "DEC", "SIM", "AN", "PRM", "COPY", "PFL", "FL", "DN", "IP", "FN", "GRN", "IRN", "PARN", "MY", "P-")):
        return "Olfactory_Hindbrain"
    return "Other"


# ---------------------------------------------------------------------------
# 6-Tier Surrogate Generators (A through F)
# ---------------------------------------------------------------------------
def surr_A_stationary_isi(trains: dict[int, np.ndarray], rng: np.random.Generator, window_s: float) -> dict[int, np.ndarray]:
    """Tier A: Stationary independent ISI shuffle (preserves exact ISI marginal & spike count)."""
    out: dict[int, np.ndarray] = {}
    for u, s in trains.items():
        if len(s) < 2:
            out[u] = s.copy()
            continue
        isis = np.diff(s)
        rng.shuffle(isis)
        t0 = float(rng.uniform(0.0, max(window_s - float(isis.sum()), 1e-6)))
        sim = np.concatenate([[t0], t0 + np.cumsum(isis)])
        out[u] = sim[(sim >= 0.0) & (sim <= window_s)]
    return out


def surr_C_trial_stimulus(
    trains: dict[int, np.ndarray],
    trials_sub: pd.DataFrame,
    rng: np.random.Generator,
    window_s: float,
    bin_s: float = 0.05,
) -> dict[int, np.ndarray]:
    """Tier C: Stimulus- & trial-conditioned firing-rate surrogate.

    Stratifies trials by visual stimulus condition (left contrast, right contrast, zero contrast),
    estimates each neuron's exact 50 ms PSTH inside [-0.2s, +1.5s] around stimOn_times AND slow
    outside-trial baseline (5 s bins), then generates independent inhomogeneous Poisson spikes
    preserving every neuron's exact stimulus-evoked rate modulation & trial spike count while
    destroying within-trial shared noise correlations and fine synchrony.
    """
    n_bins = int(round(window_s / bin_s))
    edges = np.linspace(0.0, window_s, n_bins + 1)
    # Assign each 50ms time bin a stimulus-epoch label:
    #   -1: non-trial / ITI (grouped into 5s slow baseline blocks -> code >= 1000)
    #   cond * 34 + rel_bin (34 bins of 50ms covering [-0.2, +1.5]s around stimOn)
    bin_codes = 1000 + (np.arange(n_bins) // int(round(5.0 / bin_s)))
    if not trials_sub.empty:
        for r in trials_sub.itertuples(index=False):
            t_on = float(r.stimOn_rel)
            if not np.isfinite(t_on):
                continue
            cl = float(r.contrastLeft) if np.isfinite(r.contrastLeft) else 0.0
            cr = float(r.contrastRight) if np.isfinite(r.contrastRight) else 0.0
            if cl > 0:
                cond = 0
            elif cr > 0:
                cond = 1
            else:
                cond = 2
            b0 = int(math.floor((t_on - 0.2) / bin_s))
            for k in range(34):
                bi = b0 + k
                if 0 <= bi < n_bins:
                    bin_codes[bi] = cond * 34 + k

    # Group bin indices by code so we can sample spikes strictly matching empirical stratum rates!
    code_to_bins: dict[int, np.ndarray] = {}
    uniq_codes = np.unique(bin_codes)
    for c in uniq_codes:
        code_to_bins[int(c)] = np.flatnonzero(bin_codes == c)

    out: dict[int, np.ndarray] = {}
    for u, s in trains.items():
        if len(s) == 0:
            out[u] = s.copy()
            continue
        cnts, _ = np.histogram(s, bins=edges)
        parts = []
        for c, b_idxs in code_to_bins.items():
            tot_c = int(cnts[b_idxs].sum())
            if tot_c <= 0:
                continue
            # Redistribute tot_c spikes uniformly across the bins sharing stimulus/PSTH code c!
            chosen_bins = rng.choice(b_idxs, size=tot_c, replace=True)
            offsets = rng.uniform(0.0, bin_s, size=tot_c)
            parts.append(edges[chosen_bins] + offsets)
        out[u] = np.sort(np.concatenate(parts)) if parts else np.array([], float)
    return out


def surr_D_behaviour(
    trains: dict[int, np.ndarray],
    trials_sub: pd.DataFrame,
    wheel_speed_bins: np.ndarray,
    rng: np.random.Generator,
    window_s: float,
    bin_s: float = 0.05,
) -> dict[int, np.ndarray]:
    """Tier D: Behaviour-conditioned firing-rate surrogate.

    Conditions every 50 ms bin on the joint behavioural state:
      (wheel movement speed quartile [0..3]) x (task epoch: ITI, pre-stim, stim->move,
      choice left/right, reward/error feedback) x (coarse 60s drift block),
    redistributing each neuron's spikes independently within identical behavioural strata.
    Preserves ALL overt movement, choice, stimulus, and reward-driven rate co-modulation
    while destroying non-behavioural shared fluctuations & millisecond synchrony.
    """
    n_bins = int(round(window_s / bin_s))
    edges = np.linspace(0.0, window_s, n_bins + 1)

    # Wheel movement state in 4 regimes: 0=quiescent (<0.05 rad/s), 1=slow, 2=medium, 3=fast
    ws = wheel_speed_bins[:n_bins]
    pos_ws = ws[ws > 0.05]
    if len(pos_ws) >= 20:
        q33, q66 = np.percentile(pos_ws, [33.3, 66.7])
    else:
        q33, q66 = 0.2, 0.8
    move_state = np.zeros(n_bins, dtype=np.int32)
    move_state[(ws > 0.05) & (ws <= q33)] = 1
    move_state[(ws > q33) & (ws <= q66)] = 2
    move_state[ws > q66] = 3

    # Task & choice/feedback epoch: 0=ITI, 1=stim_L, 2=stim_R, 3=choice_L, 4=choice_R, 5=reward, 6=error
    epoch = np.zeros(n_bins, dtype=np.int32)
    if not trials_sub.empty:
        for r in trials_sub.itertuples(index=False):
            t_on = float(r.stimOn_rel)
            t_mv = float(r.firstMove_rel)
            t_fb = float(r.feedback_rel)
            ch = float(r.choice) if np.isfinite(r.choice) else 0.0
            fb = float(r.feedbackType) if np.isfinite(r.feedbackType) else 0.0
            cl = float(r.contrastLeft) if np.isfinite(r.contrastLeft) else 0.0
            if np.isfinite(t_on):
                b0 = max(0, int(t_on / bin_s))
                b1 = min(n_bins, int((t_on + 0.35) / bin_s))
                epoch[b0:b1] = 1 if cl > 0 else 2
            if np.isfinite(t_mv):
                b0 = max(0, int((t_mv - 0.10) / bin_s))
                b1 = min(n_bins, int((t_mv + 0.30) / bin_s))
                epoch[b0:b1] = 3 if ch < 0 else 4
            if np.isfinite(t_fb):
                b0 = max(0, int(t_fb / bin_s))
                b1 = min(n_bins, int((t_fb + 0.45) / bin_s))
                epoch[b0:b1] = 5 if fb > 0 else 6

    # Coarse 60s block to also respect slow session drift
    drift_blk = (np.arange(n_bins) // int(round(60.0 / bin_s))).astype(np.int32)
    beh_code = drift_blk * 100 + epoch * 4 + move_state

    code_to_bins: dict[int, np.ndarray] = {}
    for c in np.unique(beh_code):
        code_to_bins[int(c)] = np.flatnonzero(beh_code == c)

    out: dict[int, np.ndarray] = {}
    for u, s in trains.items():
        if len(s) == 0:
            out[u] = s.copy()
            continue
        cnts, _ = np.histogram(s, bins=edges)
        parts = []
        for c, b_idxs in code_to_bins.items():
            tot_c = int(cnts[b_idxs].sum())
            if tot_c <= 0:
                continue
            chosen_bins = rng.choice(b_idxs, size=tot_c, replace=True)
            offsets = rng.uniform(0.0, bin_s, size=tot_c)
            parts.append(edges[chosen_bins] + offsets)
        out[u] = np.sort(np.concatenate(parts)) if parts else np.array([], float)
    return out


def surr_E_shared_latent(
    trains: dict[int, np.ndarray],
    rng: np.random.Generator,
    window_s: float,
    bin_s: float = 0.10,
    rank: int = 3,
) -> dict[int, np.ndarray]:
    """Tier E: Slow shared latent population activity surrogate (rank-3 population factor model).

    Bins all neurons at 100 ms resolution into matrix Y (n_units x n_bins), extracts the top
    rank-3 shared temporal latent factors via truncated SVD on smoothed sqrt(Y) (with a
    3-bin / 300 ms Gaussian smoothing kernel capturing shared slow population waves & arousal),
    reconstructs nonnegative shared intensity lambda_hat_{u,b} for each neuron (preserving each
    neuron's exact total spike count), and samples conditionally independent spikes!
    """
    units = sorted(trains.keys())
    n_u = len(units)
    n_bins = int(round(window_s / bin_s))
    edges = np.linspace(0.0, window_s, n_bins + 1)
    Y = np.zeros((n_u, n_bins), dtype=np.float64)
    for i, u in enumerate(units):
        if len(trains[u]) > 0:
            Y[i], _ = np.histogram(trains[u], bins=edges)

    # Smooth along time with mild [0.25, 0.5, 0.25] kernel to represent slow shared population state (~200-300 ms)
    Ys = Y.copy()
    if n_bins >= 3:
        Ys[:, 1:-1] = 0.25 * Y[:, :-2] + 0.50 * Y[:, 1:-1] + 0.25 * Y[:, 2:]
    S_mat = np.sqrt(np.maximum(Ys, 0.0))
    # Truncated SVD rank-3 shared population latent model
    U, svals, Vt = np.linalg.svd(S_mat, full_matrices=False)
    r_use = min(rank, len(svals))
    recon = (U[:, :r_use] * svals[:r_use]) @ Vt[:r_use, :]
    lam_hat = np.maximum(recon, 0.0) ** 2 + 1e-4

    out: dict[int, np.ndarray] = {}
    for i, u in enumerate(units):
        n_sp = len(trains[u])
        if n_sp == 0:
            out[u] = np.array([], float)
            continue
        probs = lam_hat[i]
        probs = probs / float(probs.sum())
        chosen_bins = rng.choice(n_bins, size=n_sp, replace=True, p=probs)
        offsets = rng.uniform(0.0, bin_s, size=n_sp)
        out[u] = np.sort(edges[chosen_bins] + offsets)
    return out


def surr_F_conditional_jitter(
    trains: dict[int, np.ndarray],
    jitter_s: float,
    rng: np.random.Generator,
    window_s: float,
) -> dict[int, np.ndarray]:
    """Tier F: Exact disjoint-interval conditional spike jitter (Amarasingham et al. 2012).

    Replaces each spike t with floor(t / jitter_s) * jitter_s + Unif(0, jitter_s).
    Preserves ALL rate, trial, behaviour, and shared population co-fluctuations on timescales
    >= jitter_s while destroying strictly sub-jitter_s fine temporal coordination.
    """
    out: dict[int, np.ndarray] = {}
    for u, s in trains.items():
        if len(s) == 0:
            out[u] = s.copy()
            continue
        starts = np.floor(s / jitter_s) * jitter_s
        sim = starts + rng.uniform(0.0, jitter_s, size=len(s))
        out[u] = np.sort(np.clip(sim, 0.0, window_s - 1e-9))
    return out


def score_coarsening_curve(trains: dict[int, np.ndarray], tag: str) -> dict[int, dict[str, Any]]:
    """Compute exact degree-k log-likelihood contrast across DT_GRID_MS for a spike-train dict."""
    ts2, a2, b2 = _cofire_pairs_shifted(trains, 0.002, phase_frac=0.0)
    res: dict[int, dict[str, Any]] = {}
    for dt_ms in DT_GRID_MS:
        t_c, g_c = _neural_cliques_shifted(ts2, a2, b2, dt_ms / 1000.0, phase_frac=0.0, dyads_only=False)
        sc = _score_exact_degk_and_deg1(t_c, g_c, f"{tag}_{dt_ms}")
        res[dt_ms] = {
            "score_degk": float(sc["score_degk"]) if np.isfinite(sc["score_degk"]) else np.nan,
            "scored": int(sc["scored"]),
        }
    return res


def _session_worker(task: dict[str, Any]) -> dict[str, Any]:
    eid = task["eid"]
    subject = task["subject"]
    lab = task["lab"]
    is_orig19 = bool(task["is_orig19"])
    sdir = Path(task["session_dir"])
    pdir = sdir / task["probe_dir"]
    cl_rows = task["clusters_rows"]  # list of (cluster_id, acronym, label, firing_rate, spike_count)
    tr_rows = task["trials_rows"]    # list of (stimOn, firstMove, feedback, choice, fbType, cL, cR)

    try:
        st = np.load(pdir / "spikes.times.npy")
        sc = np.load(pdir / "spikes.clusters.npy")
        wp = np.load(sdir / "alf/_ibl_wheel.position.npy")
        wt = np.load(sdir / "alf/_ibl_wheel.timestamps.npy")
    except Exception as e:
        return {"eid": eid, "status": f"load_error: {e}"}

    if len(st) < 5000:
        return {"eid": eid, "status": "too_few_spikes"}

    # Choose active 300 s window aligned with task trials (centered inside [t_trial_10, t_trial_end])
    tr_df = pd.DataFrame(
        tr_rows,
        columns=["stimOn_times", "firstMovement_times", "feedback_times", "choice", "feedbackType", "contrastLeft", "contrastRight"],
    )
    valid_stim = tr_df["stimOn_times"].dropna().to_numpy(dtype=np.float64)
    t_min_s, t_max_s = float(st.min()), float(st.max())
    if len(valid_stim) >= 20:
        t0 = float(np.percentile(valid_stim, 20))
        t0 = min(max(t0, t_min_s + 10.0), max(t_min_s, t_max_s - WINDOW_S - 5.0))
    else:
        t0 = t_min_s + 0.25 * max(t_max_s - t_min_s - WINDOW_S, 0.0)
    t1 = t0 + WINDOW_S

    # Restrict spikes to [t0, t1]
    m_sp = (st >= t0) & (st < t1)
    st_w = st[m_sp] - t0
    sc_w = sc[m_sp]

    # Filter good clusters matching this exact probe (by clusters.metrics.pqt if present, else spike count)
    cm_path = pdir / "clusters.metrics.pqt"
    good_cids: set[int] | None = None
    if cm_path.exists():
        try:
            cm = pd.read_parquet(cm_path)
            if "ks2_label" in cm.columns:
                cid_col = "cluster_id" if "cluster_id" in cm.columns else None
                if cid_col:
                    good_cids = set(cm.loc[cm["ks2_label"] == "good", cid_col].astype(int).tolist())
                else:
                    good_cids = set(np.flatnonzero(cm["ks2_label"].to_numpy() == "good").tolist())
        except Exception:
            good_cids = None

    # Map cluster_id -> acronym using the pid in clusters.pqt whose cluster_id spike counts best match this probe!
    probe_cnts = collections.Counter(int(x) for x in sc)
    by_pid: dict[str, list[tuple[int, str, float, int]]] = collections.defaultdict(list)
    for pid, cid, acr, lbl, spc in cl_rows:
        by_pid[pid].append((int(cid), str(acr), float(lbl), int(spc)))
    best_pid = None
    best_match = -1
    for pid, lst in by_pid.items():
        # Count exact spike_count matches for matching cluster_ids
        matches = sum(1 for cid, _a, _l, spc in lst if abs(probe_cnts.get(cid, -999) - spc) <= 2)
        if matches > best_match:
            best_match = matches
            best_pid = pid
    cid_to_acr: dict[int, str] = {}
    cid_to_lbl: dict[int, float] = {}
    if best_pid is not None:
        for cid, acr, lbl, _spc in by_pid[best_pid]:
            cid_to_acr[cid] = acr
            cid_to_lbl[cid] = lbl

    # Count spikes in window per cluster; select well-isolated units with 1.0 <= rate <= 15.0 Hz
    # (matching exp_val9 biological single-unit rate criterion and preventing high-rate multi-unit clique blowup!)
    w_cnts = collections.Counter(int(x) for x in sc_w)
    min_sp = int(1.0 * WINDOW_S)
    max_sp = int(15.0 * WINDOW_S)
    elig_units = []
    for cid, cnt in w_cnts.items():
        if cnt < min_sp or cnt > max_sp:
            continue
        is_good = (cid_to_lbl.get(cid, 0.0) >= 0.9) or (good_cids is not None and cid in good_cids)
        if not is_good:
            continue
        elig_units.append((cnt, cid))
    if len(elig_units) < 10:
        elig_units = [(cnt, cid) for cid, cnt in w_cnts.items() if min_sp <= cnt <= max_sp]
    if len(elig_units) < 8:
        return {"eid": eid, "status": "too_few_units"}

    # Sort by closeness to median physiological firing rate (5 Hz) for representative sampling
    elig_units.sort(key=lambda t: abs(t[0] / WINDOW_S - 5.0))
    top_cids = [cid for _cnt, cid in elig_units[:MAX_UNITS]]
    trains: dict[int, np.ndarray] = {}
    unit_regions: dict[int, str] = {}
    for cid in top_cids:
        trains[cid] = np.sort(st_w[sc_w == cid])
        unit_regions[cid] = map_acronym_to_macro_region(cid_to_acr.get(cid, ""))

    reg_counts = collections.Counter(unit_regions.values())
    primary_region = reg_counts.most_common(1)[0][0]

    # Align trials to [0, WINDOW_S]
    tr_sub = tr_df[(tr_df["stimOn_times"] >= t0 - 1.0) & (tr_df["stimOn_times"] <= t1 + 1.0)].copy()
    tr_sub["stimOn_rel"] = tr_sub["stimOn_times"] - t0
    tr_sub["firstMove_rel"] = tr_sub["firstMovement_times"] - t0
    tr_sub["feedback_rel"] = tr_sub["feedback_times"] - t0

    # Compute 50 ms binned wheel angular speed |dpos/dt|
    n_b50 = int(round(WINDOW_S / 0.05))
    t_grid = np.linspace(t0, t1, n_b50 + 1)
    if len(wt) >= 10:
        w_interp = np.interp(t_grid, wt, wp)
        wheel_speed = np.abs(np.diff(w_interp)) / 0.05
    else:
        wheel_speed = np.zeros(n_b50, dtype=np.float64)

    seed = abs(hash(eid)) % (2**31 - 1)
    rng = np.random.default_rng(seed)

    # Evaluate Real + all 6 Surrogate Tiers (A, B, C, D, E, F_5..100ms)
    curves: dict[str, dict[int, dict[str, Any]]] = {}
    curves["real"] = score_coarsening_curve(trains, f"{eid}_real")
    curves["surr_A_stationary_isi"] = score_coarsening_curve(surr_A_stationary_isi(trains, rng, WINDOW_S), f"{eid}_A")
    curves["surr_B_rate_timing"] = score_coarsening_curve(_inhomogeneous_renewal_surrogate(trains, rng, WINDOW_S, 10.0), f"{eid}_B")
    curves["surr_C_trial_stimulus"] = score_coarsening_curve(surr_C_trial_stimulus(trains, tr_sub, rng, WINDOW_S, 0.05), f"{eid}_C")
    curves["surr_D_behaviour"] = score_coarsening_curve(surr_D_behaviour(trains, tr_sub, wheel_speed, rng, WINDOW_S, 0.05), f"{eid}_D")
    curves["surr_E_shared_latent"] = score_coarsening_curve(surr_E_shared_latent(trains, rng, WINDOW_S, 0.10, rank=3), f"{eid}_E")
    for j_ms in JITTER_GRID_MS:
        curves[f"surr_F_jitter_{j_ms}ms"] = score_coarsening_curve(
            surr_F_conditional_jitter(trains, j_ms / 1000.0, rng, WINDOW_S), f"{eid}_F{j_ms}"
        )

    # Behavioural-state stratification: Active wheel movement (top 35% active 1s windows) vs Quiescent (bottom 35% 1s windows)
    # Concatenate active 1s windows & quiescent 1s windows separately (preserving exact within-1s fine timing!)
    n_1s = int(WINDOW_S)
    ws_1s = wheel_speed.reshape(n_1s, 20).mean(axis=1)
    thr_hi = float(np.percentile(ws_1s, 65))
    thr_lo = float(np.percentile(ws_1s, 35))
    active_secs = np.flatnonzero(ws_1s >= max(thr_hi, 0.02))
    quiet_secs = np.flatnonzero(ws_1s <= thr_lo)
    beh_state_curves: dict[str, Any] = {}
    for b_lbl, sec_idx in [("active_movement", active_secs), ("quiescent", quiet_secs)]:
        if len(sec_idx) < 40:
            continue
        sec_map = {int(s): i for i, s in enumerate(sec_idx)}
        sub_tr: dict[int, np.ndarray] = {}
        for u, sp in trains.items():
            secs = np.floor(sp).astype(np.int64)
            keep = [i for i, sv in enumerate(secs) if int(sv) in sec_map]
            if keep:
                sub_tr[u] = np.sort(np.array([sec_map[int(secs[i])] + (sp[i] - secs[i]) for i in keep], dtype=np.float64))
            else:
                sub_tr[u] = np.array([], float)
        w_sub = float(len(sec_idx))
        c_real = score_coarsening_curve(sub_tr, f"{eid}_{b_lbl}_real")
        c_j25 = score_coarsening_curve(surr_F_conditional_jitter(sub_tr, 0.025, rng, w_sub), f"{eid}_{b_lbl}_j25")
        c_e = score_coarsening_curve(surr_E_shared_latent(sub_tr, rng, w_sub, 0.10, rank=3), f"{eid}_{b_lbl}_E")
        beh_state_curves[b_lbl] = {"real": c_real, "surr_E_shared_latent": c_e, "surr_F_jitter_25ms": c_j25}

    # Pure within-region analysis if any single macro-region has >= 8 units on this probe
    within_region_curves: dict[str, Any] = {}
    for reg, r_cnt in reg_counts.items():
        if reg == "Other" or r_cnt < 8:
            continue
        reg_tr = {u: trains[u] for u, r in unit_regions.items() if r == reg}
        c_r = score_coarsening_curve(reg_tr, f"{eid}_reg_{reg}_real")
        c_e = score_coarsening_curve(surr_E_shared_latent(reg_tr, rng, WINDOW_S, 0.10, rank=3), f"{eid}_reg_{reg}_E")
        c_j10 = score_coarsening_curve(surr_F_conditional_jitter(reg_tr, 0.010, rng, WINDOW_S), f"{eid}_reg_{reg}_j10")
        c_j25 = score_coarsening_curve(surr_F_conditional_jitter(reg_tr, 0.025, rng, WINDOW_S), f"{eid}_reg_{reg}_j25")
        within_region_curves[reg] = {
            "n_units": int(r_cnt),
            "real": c_r,
            "surr_E_shared_latent": c_e,
            "surr_F_jitter_10ms": c_j10,
            "surr_F_jitter_25ms": c_j25,
        }

    return {
        "eid": eid,
        "subject": subject,
        "lab": lab,
        "is_orig19": is_orig19,
        "status": "ok",
        "n_units": len(trains),
        "primary_region": primary_region,
        "region_counts": dict(reg_counts),
        "n_trials_in_window": int(len(tr_sub)),
        "curves": curves,
        "beh_state_curves": beh_state_curves,
        "within_region_curves": within_region_curves,
    }


def animal_clustered_max_t_band(
    df_sub: pd.DataFrame,
    val_col: str,
    n_boot: int = 2000,
    seed: int = 202604,
) -> dict[str, Any]:
    """Compute animal-clustered mean, pointwise 95% CI, and simultaneous max-t 95% band across DT_GRID_MS."""
    # First average within each unique subject (mouse) at each dt_ms so mouse is the independent unit!
    piv = df_sub.pivot_table(index="subject", columns="dt_ms", values=val_col, aggfunc="mean")
    piv = piv.reindex(columns=DT_GRID_MS)
    mat = piv.to_numpy(dtype=np.float64)
    n_mice = mat.shape[0]
    means = np.nanmean(mat, axis=0)
    sds = np.nanstd(mat, axis=0, ddof=1)
    n_valid = np.sum(np.isfinite(mat), axis=0)
    ses = sds / np.sqrt(np.maximum(n_valid, 1))

    # Multiplier / cluster bootstrap for simultaneous max-t critical value across all 8 timescales
    rng = np.random.default_rng(seed)
    max_ts = np.empty(n_boot, dtype=np.float64)
    for b in range(n_boot):
        draw = rng.integers(0, n_mice, size=n_mice)
        mb = np.nanmean(mat[draw], axis=0)
        t_stat = np.abs(mb - means) / np.maximum(ses, 1e-9)
        max_ts[b] = float(np.nanmax(t_stat))
    c_max_t = float(np.percentile(max_ts, 95.0))

    per_dt = {}
    for i, dt in enumerate(DT_GRID_MS):
        m = float(means[i])
        se = float(ses[i])
        col_vals = mat[:, i]
        col_vals = col_vals[np.isfinite(col_vals)]
        t_obs, p_val = stats.ttest_1samp(col_vals, 0.0) if len(col_vals) >= 3 else (np.nan, np.nan)
        per_dt[str(dt)] = {
            "n_mice": int(len(col_vals)),
            "mean": m,
            "se": se,
            "pt_ci95": [m - 1.96 * se, m + 1.96 * se],
            "sim_max_t_ci95": [m - c_max_t * se, m + c_max_t * se],
            "sim_sig_pos": bool((m - c_max_t * se) > 0.0),
            "sim_sig_neg": bool((m + c_max_t * se) < 0.0),
            "ttest_p": float(p_val) if np.isfinite(p_val) else None,
        }
    return {"n_mice": int(n_mice), "max_t_crit95": c_max_t, "by_dt_ms": per_dt}


def main() -> None:
    parser = argparse.ArgumentParser(description="Exp 4: 6-tier IBL Brain-Wide Map neural surrogate hierarchy (A-F).")
    parser.add_argument(
        "--ibl-dir",
        type=Path,
        default=Path(os.environ.get("TNC_IBL_BWM_DIR", str(_P.work_dir / "ibl_bwm"))),
    )
    parser.add_argument("--workers", type=int, default=24)
    args = parser.parse_args()

    t0 = pytime.perf_counter()
    sel = pd.read_csv(args.ibl_dir / "selected_ibl60_sessions.csv")
    orig_meta = pd.read_csv(DATA_DIR / "ibl_neuropixels_session_metadata.csv")
    orig_mice = set(orig_meta["subject"].tolist())

    cl = pd.read_parquet(args.ibl_dir / "clusters.pqt", columns=["eid", "pid", "cluster_id", "acronym", "label", "spike_count"])
    tr = pd.read_parquet(args.ibl_dir / "trials.pqt", columns=["eid", "stimOn_times", "firstMovement_times", "feedback_times", "choice", "feedbackType", "contrastLeft", "contrastRight"])
    cl = cl[cl["eid"].isin(sel["eid"])]
    tr = tr[tr["eid"].isin(sel["eid"])]

    cl_by_eid = {
        eid: list(zip(g["pid"], g["cluster_id"], g["acronym"], g["label"], g["spike_count"]))
        for eid, g in cl.groupby("eid")
    }
    tr_by_eid = {
        eid: list(zip(g["stimOn_times"], g["firstMovement_times"], g["feedback_times"], g["choice"], g["feedbackType"], g["contrastLeft"], g["contrastRight"]))
        for eid, g in tr.groupby("eid")
    }

    tasks = []
    for r in sel.itertuples(index=False):
        tasks.append({
            "eid": str(r.eid),
            "subject": str(r.subject),
            "lab": str(r.lab),
            "is_orig19": str(r.subject) in orig_mice,
            "session_dir": str(args.ibl_dir / "sessions" / str(r.eid)),
            "probe_dir": str(r.probe_dir),
            "clusters_rows": cl_by_eid.get(str(r.eid), []),
            "trials_rows": tr_by_eid.get(str(r.eid), []),
        })
    print(f"[Exp4] Launching 6-tier surrogate hierarchy (A-F) across {len(tasks)} IBL sessions ({sel['subject'].nunique()} unique mice, {sel['lab'].nunique()} labs)...", flush=True)

    ctx = mp.get_context("spawn")
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        for res in ex.map(_session_worker, tasks):
            if res.get("status") == "ok":
                results.append(res)
            else:
                print(f"  [SKIP] {res.get('eid')}: {res.get('status')}", flush=True)

    print(f"[Exp4] Completed {len(results)}/{len(tasks)} sessions in {pytime.perf_counter() - t0:.1f}s.", flush=True)

    # Flatten session-level curves into tidy CSV
    tier_names = [
        "real",
        "surr_A_stationary_isi",
        "surr_B_rate_timing",
        "surr_C_trial_stimulus",
        "surr_D_behaviour",
        "surr_E_shared_latent",
        "surr_F_jitter_5ms",
        "surr_F_jitter_10ms",
        "surr_F_jitter_25ms",
        "surr_F_jitter_50ms",
        "surr_F_jitter_100ms",
    ]
    rows = []
    for r in results:
        for dt_ms in DT_GRID_MS:
            row = {
                "eid": r["eid"],
                "subject": r["subject"],
                "lab": r["lab"],
                "is_orig19": r["is_orig19"],
                "primary_region": r["primary_region"],
                "n_units": r["n_units"],
                "dt_ms": dt_ms,
            }
            v_real = r["curves"]["real"][dt_ms]["score_degk"]
            row["real"] = v_real
            for tn in tier_names[1:]:
                vs = r["curves"][tn][dt_ms]["score_degk"]
                row[tn] = vs
                row[f"diff_real_minus_{tn}"] = v_real - vs if (np.isfinite(v_real) and np.isfinite(vs)) else np.nan
            rows.append(row)
    df = pd.DataFrame(rows)
    df.to_csv(DATA_DIR / "fig45_exp4_ibl_surrogates.csv", index=False)

    # 1. Pooled animal-clustered simultaneous max-t summary across all 60 unique mice!
    pooled_raw = {tn: animal_clustered_max_t_band(df, tn) for tn in tier_names}
    pooled_diffs = {tn: animal_clustered_max_t_band(df, f"diff_real_minus_{tn}") for tn in tier_names[1:]}

    # Variance/gap explanation decomposition at each dt_ms:
    #   Total gap G(dt) = mean(real - surr_A); fraction explained by Tier X = 1 - mean(real - surr_X) / mean(real - surr_A)
    gap_decomp = {}
    for dt_ms in DT_GRID_MS:
        dts = str(dt_ms)
        g_tot = pooled_diffs["surr_A_stationary_isi"]["by_dt_ms"][dts]["mean"]
        dec = {"gap_real_minus_A": g_tot}
        for tn in tier_names[1:]:
            rem = pooled_diffs[tn]["by_dt_ms"][dts]["mean"]
            dec[f"residual_{tn}"] = rem
            dec[f"frac_explained_{tn}"] = float(1.0 - rem / g_tot) if abs(g_tot) > 1e-4 else np.nan
            dec[f"sig_pos_{tn}"] = bool(pooled_diffs[tn]["by_dt_ms"][dts]["sim_sig_pos"])
        gap_decomp[dts] = dec

    # 2. Stratification by anatomical macro-region (pure within-region unit subsets!)
    reg_rows = []
    for r in results:
        for reg, rd in r["within_region_curves"].items():
            for dt_ms in DT_GRID_MS:
                vr = rd["real"][dt_ms]["score_degk"]
                ve = rd["surr_E_shared_latent"][dt_ms]["score_degk"]
                vj10 = rd["surr_F_jitter_10ms"][dt_ms]["score_degk"]
                vj25 = rd["surr_F_jitter_25ms"][dt_ms]["score_degk"]
                reg_rows.append({
                    "subject": r["subject"], "region": reg, "dt_ms": dt_ms,
                    "real": vr, "diff_E": vr - ve, "diff_J10": vr - vj10, "diff_J25": vr - vj25,
                })
    reg_df = pd.DataFrame(reg_rows)
    by_region = {}
    if not reg_df.empty:
        for reg, grp in reg_df.groupby("region"):
            if grp["subject"].nunique() >= 4:
                by_region[str(reg)] = {
                    "n_mice": int(grp["subject"].nunique()),
                    "real": animal_clustered_max_t_band(grp, "real", n_boot=1000),
                    "diff_real_minus_E": animal_clustered_max_t_band(grp, "diff_E", n_boot=1000),
                    "diff_real_minus_J10": animal_clustered_max_t_band(grp, "diff_J10", n_boot=1000),
                    "diff_real_minus_J25": animal_clustered_max_t_band(grp, "diff_J25", n_boot=1000),
                }

    # 3. Stratification by Laboratory (all 12 IBL labs at dt = 5, 10, 20, 50 ms)
    by_lab = {}
    for lab, grp in df.groupby("lab"):
        by_lab[str(lab)] = {
            "n_mice": int(grp["subject"].nunique()),
            "dt5_real": float(grp[grp["dt_ms"] == 5]["real"].mean()),
            "dt5_diff_E": float(grp[grp["dt_ms"] == 5]["diff_real_minus_surr_E_shared_latent"].mean()),
            "dt5_diff_J25": float(grp[grp["dt_ms"] == 5]["diff_real_minus_surr_F_jitter_25ms"].mean()),
            "dt20_diff_E": float(grp[grp["dt_ms"] == 20]["diff_real_minus_surr_E_shared_latent"].mean()),
            "dt100_diff_E": float(grp[grp["dt_ms"] == 100]["diff_real_minus_surr_E_shared_latent"].mean()),
        }

    # 4. Behavioural-state stratification (Active Movement vs Quiescent)
    bs_rows = []
    for r in results:
        for b_lbl, bd in r["beh_state_curves"].items():
            for dt_ms in DT_GRID_MS:
                vr = bd["real"][dt_ms]["score_degk"]
                ve = bd["surr_E_shared_latent"][dt_ms]["score_degk"]
                vj = bd["surr_F_jitter_25ms"][dt_ms]["score_degk"]
                bs_rows.append({"subject": r["subject"], "state": b_lbl, "dt_ms": dt_ms, "real": vr, "diff_E": vr - ve, "diff_J25": vr - vj})
    bs_df = pd.DataFrame(bs_rows)
    by_beh_state = {}
    if not bs_df.empty:
        for st_lbl, grp in bs_df.groupby("state"):
            by_beh_state[str(st_lbl)] = {
                "n_mice": int(grp["subject"].nunique()),
                "real": animal_clustered_max_t_band(grp, "real", n_boot=1000),
                "diff_real_minus_E": animal_clustered_max_t_band(grp, "diff_E", n_boot=1000),
                "diff_real_minus_J25": animal_clustered_max_t_band(grp, "diff_J25", n_boot=1000),
            }

    # 5. Held-out unseen animal replication (original 19 mice vs newly added unseen mice!)
    by_cohort = {}
    for flag, cname in [(True, "original_19_cohort"), (False, "heldout_unseen_mice")]:
        sub_c = df[df["is_orig19"] == flag]
        if sub_c["subject"].nunique() >= 4:
            by_cohort[cname] = {
                "n_mice": int(sub_c["subject"].nunique()),
                "real": animal_clustered_max_t_band(sub_c, "real", n_boot=1000),
                "diff_real_minus_E": animal_clustered_max_t_band(sub_c, "diff_real_minus_surr_E_shared_latent", n_boot=1000),
                "diff_real_minus_J25": animal_clustered_max_t_band(sub_c, "diff_real_minus_surr_F_jitter_25ms", n_boot=1000),
            }

    summary = {
        "n_sessions_ok": int(len(results)),
        "n_unique_mice": int(df["subject"].nunique()),
        "n_labs": int(df["lab"].nunique()),
        "dt_grid_ms": DT_GRID_MS,
        "jitter_grid_ms": JITTER_GRID_MS,
        "pooled_curves": pooled_raw,
        "pooled_real_minus_surrogate": pooled_diffs,
        "gap_explanation_decomposition": gap_decomp,
        "by_anatomical_region": by_region,
        "by_lab": by_lab,
        "by_behavioural_state": by_beh_state,
        "by_cohort_replication": by_cohort,
    }
    with open(DATA_DIR / "fig45_exp4_ibl_surrogates.json", "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    print(f"\n=== EXP 4: IBL 6-TIER SURROGATE HIERARCHY ({df['subject'].nunique()} MICE, {df['lab'].nunique()} LABS) ===")
    print("dt(ms) | Real    | A(Stat) | B(Rate) | C(Stim) | D(Beh)  | E(Lat)  | F(J5)   | F(J10)  | F(J25)  | F(J50)  | F(J100)")
    for dt in DT_GRID_MS:
        s = str(dt)
        vals = [pooled_raw[tn]["by_dt_ms"][s]["mean"] for tn in tier_names]
        print(f"{dt:6d} | " + " | ".join(f"{v:+.4f}" for v in vals))
    print("\nSimultaneous max-t significance of (Real - Surrogate) > 0 across 60 mice:")
    for tn in tier_names[1:]:
        sig_dts = [dt for dt in DT_GRID_MS if pooled_diffs[tn]["by_dt_ms"][str(dt)]["sim_sig_pos"]]
        d5 = pooled_diffs[tn]["by_dt_ms"]["5"]["mean"]
        d20 = pooled_diffs[tn]["by_dt_ms"]["20"]["mean"]
        d100 = pooled_diffs[tn]["by_dt_ms"]["100"]["mean"]
        print(f"  vs {tn:22s}: d(5ms)={d5:+.4f}, d(20ms)={d20:+.4f}, d(100ms)={d100:+.4f} | max-t sig >0 at dt={sig_dts}")
    print("\nAnatomical macro-regions (dt=5ms Real - E_latent / Real - J25ms):")
    for reg, rd in by_region.items():
        print(f"  {reg:20s} (n={rd['n_mice']:2d} mice): real(5ms)={rd['real']['by_dt_ms']['5']['mean']:+.4f}, dE(5ms)={rd['diff_real_minus_E']['by_dt_ms']['5']['mean']:+.4f} (sig={rd['diff_real_minus_E']['by_dt_ms']['5']['sim_sig_pos']}), dJ25(5ms)={rd['diff_real_minus_J25']['by_dt_ms']['5']['mean']:+.4f} (sig={rd['diff_real_minus_J25']['by_dt_ms']['5']['sim_sig_pos']})")


if __name__ == "__main__":
    main()
