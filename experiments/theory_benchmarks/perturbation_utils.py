#!/usr/bin/env python3
"""Comprehensive Zero-Parameter Causal Perturbation Backtest Suite on the Temporal Network Atlas.

Evaluates all 4 backtests of the Universal Convex-Concave Multiplicity Law across real experimental
interventions, sham controls, engineered fault/attack regimes, and exogenous global shocks:

  Backtest 1 (Zero-Parameter Causal Cascade Shift):
    - Fixed physical horizon D0 = 10 * mu_base (calibrated ONLY on baseline phase A):
        * Direct pre->post outbreak change:  Delta ln N_orig(D0)  vs  Delta ln N_hat_master(D0)
          compared against naive linear contact-rate prediction Delta ln(1 + M1_orig(D0)).
    - Within-phase burstiness regime shift (D_phase = 10 * mu_phase):
        * Observed shift Delta[ln(N_shuf / N_orig)]  vs  zero-parameter Delta[ln(N_hat_shuf / N_hat_orig)].

  Backtest 2 (Orthogonal Mechanism Attribution & Sham Selectivity):
    - Decomposes every intervention into concave cone saturation shift Delta S_cone,
      static contact-matrix inflation shift Delta ln(1/kappa_sat), convex wakeful burst branching
      shift Delta B_tree, and entity Weibull clock shift Delta kappa, benchmarked against sham windows
      and contemporaneous untreated controls.

  Backtest 3 (Empirical Crossing of the Critical Phase Boundary S_cone(D) = B_tree(D)):
    - Identifies controlled interventions that push a single system across S_cone = B_tree
      (reversing burstiness from cascade speedup to slowdown or vice versa).

  Backtest 4 (Opposite-Sign Intervention Duality: Concave Psi_1 vs Convex Psi_2):
    - Tests how topology/subgroup-confinement interventions suppress concave single-hit spreading (r=1)
      efficiency while amplifying convex two-hit coincidence reinforcement (r=2) efficiency and cascades.
"""
from __future__ import annotations
import collections
import concurrent.futures
import gzip
import json
import math
import os
import zipfile
from pathlib import Path
import numpy as np
import pandas as pd
from numba import njit
from scipy import stats

from temporal_curvature.paths import get_paths
from temporal_curvature.shards import compute_mu
from temporal_curvature.twohop import (
    causal_two_step_sweep_legacy as causal_two_step_operator,
    coincidence_cascade,
    contagion_simple,
)

_P = get_paths()
LOCAL_ATLAS = _P.atlas_dir
HAZARD_REPO = _P.atlas_dir
LATEX_DATA = _P.data_dir
OUT_DIR = _P.work_dir / "perturbation_backtests"
OUT_DIR.mkdir(parents=True, exist_ok=True)


# ---------------------------------------------------------------------------
# Fast Numba kernels for exact Psi_1 / Psi_2 multiplicity & Weibull clocks
# ---------------------------------------------------------------------------
@njit(cache=True)
def dyad_multiplicity_psi12(seg_t, seg_ptr, seg_flat, n, deadline, source, p1, p2):
    """Exact 1-step partner multiplicity counts c_{source, j}(D) over [0, deadline]:
      returns M_contacts, sum_j Psi_1(c_j; p1), sum_j Psi_2(c_j; p2), distinct_partners."""
    counts = np.zeros(n, np.int64)
    m_tot = 0
    for e in range(len(seg_t)):
        if seg_t[e] > deadline:
            break
        a, b = seg_ptr[e], seg_ptr[e + 1]
        has_s = False
        for k in range(a, b):
            if seg_flat[k] == source:
                has_s = True
                break
        if has_s:
            for k in range(a, b):
                u = seg_flat[k]
                if u != source:
                    counts[u] += 1
                    m_tot += 1
    y1 = 0.0
    y2 = 0.0
    dist_p = 0
    for j in range(n):
        c = counts[j]
        if c > 0:
            dist_p += 1
            q1 = (1.0 - p1) ** c
            y1 += 1.0 - q1
            if c >= 2:
                q2 = (1.0 - p2) ** (c - 1)
                y2 += 1.0 - q2 * (1.0 - p2) - c * p2 * q2
    return m_tot, y1, y2, dist_p


def estimate_entity_kappa(time: np.ndarray, ptr: np.ndarray, flat: np.ndarray, min_gaps: int = 12) -> float:
    """Median node-level Weibull shape kappa across active entities (MOM log-gap estimator / MLE)."""
    nts = collections.defaultdict(list)
    # Sample contiguous prefix up to 150k events for fast node-clock estimation
    lim = min(len(time), 150_000)
    for e in range(lim):
        t = float(time[e])
        for u in flat[ptr[e]:ptr[e + 1]]:
            nts[int(u)].append(t)
    kappas = []
    # Sort nodes by activity if too many
    items = sorted(nts.items(), key=lambda kv: -len(kv[1]))[:400]
    for _, ts in items:
        arr = np.diff(np.unique(np.asarray(ts, dtype=np.float64)))
        arr = arr[arr > 0]
        if len(arr) >= min_gaps:
            # Weibull log-IET standard deviation: std(ln X) = pi / (sqrt(6) * kappa)
            s_ln = float(np.std(np.log(arr)))
            if s_ln > 1e-6:
                kap = float(np.clip(math.pi / (math.sqrt(6.0) * s_ln), 0.12, 5.0))
                kappas.append(kap)
    return float(np.median(kappas)) if kappas else np.nan


def make_csr(times: np.ndarray, groups: list[tuple[int, ...]], n_nodes: int | None = None):
    """Convert sorted/unsorted (times, groups) into compact 0..N-1 CSR arrays (time, ptr, flat, n)."""
    order = np.argsort(times, kind="stable")
    t_out = []
    g_out = []
    nodes_seen = set()
    for idx in order:
        g = tuple(sorted(set(int(x) for x in groups[idx])))
        if len(g) >= 2:
            t_out.append(float(times[idx]))
            g_out.append(g)
            nodes_seen.update(g)
    if not t_out:
        return None
    # Remap to contiguous 0..N-1 within the paired system if n_nodes is None, else keep shared map
    if n_nodes is None:
        uniq = sorted(nodes_seen)
        nmap = {u: i for i, u in enumerate(uniq)}
        n = len(uniq)
        sizes = [len(g) for g in g_out]
        ptr = np.r_[0, np.cumsum(sizes)].astype(np.int64)
        flat = np.array([nmap[u] for g in g_out for u in g], dtype=np.int64)
    else:
        n = int(n_nodes)
        sizes = [len(g) for g in g_out]
        ptr = np.r_[0, np.cumsum(sizes)].astype(np.int64)
        flat = np.array([u for g in g_out for u in g], dtype=np.int64)
    t_arr = np.asarray(t_out, dtype=np.float64)
    t_arr = t_arr - t_arr[0]
    return dict(time=t_arr, ptr=ptr, flat=flat, n=n)


def n_master_closure(g1: float, g2_net: float, n: int) -> float:
    r2 = min(g2_net / max(g1, 1e-6), 4.0)
    tree = g1 + g2_net * (1.0 + r2)
    denom = max(float(n - 1), 1.0)
    return 1.0 + denom * (1.0 - math.exp(-tree / denom))


def compute_within_segment_span(time: np.ndarray, guard_gap: float = 5e5) -> float:
    """Median contiguous segment duration when multiple experimental runs are separated by guard gaps."""
    diffs = np.diff(time)
    cuts = np.flatnonzero(diffs >= guard_gap)
    if len(cuts) == 0:
        return float(time[-1] - time[0])
    bounds = np.r_[0, cuts + 1, len(time)]
    spans = [float(time[bounds[k + 1] - 1] - time[bounds[k]]) for k in range(len(bounds) - 1) if bounds[k + 1] - bounds[k] >= 20]
    return float(np.median(spans)) if spans else float(time[-1] - time[0])


def evaluate_stream_at_deadline(csr: dict, deadline: float, tau_c: float, p: float = 0.2, p2: float = 0.02, seed: int = 20260911) -> dict | None:
    """Evaluate exact 2-step operator, Psi_1/Psi_2 duality, and empirical simple/coincidence cascades at a given deadline D."""
    time, ptr, flat, n = csr["time"], csr["ptr"], csr["flat"], csr["n"]
    if len(time) < 180 or n < 8 or time[-1] <= deadline * 1.02:
        return None

    rng = np.random.default_rng(seed)
    step = max(1, len(time) // 3000)
    # Ensure window [t0, t0 + deadline] does not cross a 5e5 synthetic guard gap between separate runs
    diffs = np.diff(time)
    big_gaps = time[:-1][diffs >= 5e5]
    cand = []
    for i in range(0, len(time), step):
        t0 = time[i]
        if t0 + deadline > time[-1]:
            break
        # Check no guard gap inside [t0, t0 + deadline]
        gi = np.searchsorted(big_gaps, t0)
        if gi < len(big_gaps) and big_gaps[gi] <= t0 + deadline:
            continue
        if np.searchsorted(time, t0 + deadline) - i >= 12:
            cand.append(i)
    if len(cand) < 4:
        return None
    chosen = rng.choice(np.asarray(cand), min(30, len(cand)), replace=False)

    srng = np.random.default_rng(seed + 13)
    perm = srng.permutation(len(time))
    t2 = time[perm]
    ord_s = np.argsort(t2, kind="stable")
    t_shuf = t2[ord_s]
    sizes = np.diff(ptr)[ord_s]
    ptr_shuf = np.r_[0, np.cumsum(sizes)].astype(np.int64)
    flat_shuf = np.concatenate([flat[ptr[i]:ptr[i + 1]] for i in ord_s])

    res = {"n": n, "events": len(time), "deadline": deadline}
    mu_est = max(deadline / 10.0, 1e-9)

    for kind, (tt, pp, ff) in [("orig", (time, ptr, flat)), ("shuf", (t_shuf, ptr_shuf, flat_shuf))]:
        m1_l, g1_l, g2t_l, g2n_l = [], [], [], []
        c1_l, c2_l = [], []
        mc_l, y1_l, y2_l, dp_l = [], [], [], []
        for s_idx, i0 in enumerate(chosen):
            t0 = float(time[i0])
            lo = int(np.searchsorted(tt, t0))
            hi = int(np.searchsorted(tt, t0 + deadline * 1.02))
            if hi - lo < 6:
                continue
            seg_t = tt[lo:hi] - t0
            seg_ptr = pp[lo:hi + 1] - pp[lo]
            seg_flat = ff[pp[lo]:pp[hi]]
            first = min(max(1, int(np.searchsorted(seg_t, max(0.1 * deadline, 1e-9)))), len(seg_ptr) - 1)
            active = np.unique(seg_flat[:seg_ptr[first]])
            if len(active) == 0:
                continue
            for c_idx in range(8):
                s_seed = seed + 1000 * s_idx + c_idx
                source = int(np.random.default_rng(s_seed).choice(active))
                m1, g1, g2t, g2n = causal_two_step_operator(seg_t, seg_ptr, seg_flat, n, deadline, source, p)
                m1_l.append(m1); g1_l.append(g1); g2t_l.append(g2t); g2n_l.append(g2n)
                mc, y1, y2, dp = dyad_multiplicity_psi12(seg_t, seg_ptr, seg_flat, n, deadline, source, p, p2)
                mc_l.append(mc); y1_l.append(y1); y2_l.append(y2); dp_l.append(dp)
                c1 = contagion_simple(seg_t, seg_ptr, seg_flat, n, p, deadline, source, s_seed)
                c2 = coincidence_cascade(seg_t, seg_ptr, seg_flat, n, tau_c, deadline, source)
                c1_l.append(float(c1))
                c2_l.append(float(c2 - 1))
        if not m1_l:
            return None
        res[f"m1_{kind}"] = float(np.mean(m1_l))
        res[f"g1_{kind}"] = float(np.mean(g1_l))
        res[f"g2_tree_{kind}"] = float(np.mean(g2t_l))
        res[f"g2_net_{kind}"] = float(np.mean(g2n_l))
        res[f"N2_{kind}"] = 1.0 + res[f"g1_{kind}"] + res[f"g2_net_{kind}"]
        res[f"N2_unsat_{kind}"] = 1.0 + res[f"m1_{kind}"] + res[f"g2_tree_{kind}"]
        res[f"N_master_{kind}"] = n_master_closure(res[f"g1_{kind}"], res[f"g2_net_{kind}"], n)
        res[f"N_casc1_{kind}"] = float(np.mean(c1_l))
        res[f"N_coinc2_{kind}"] = float(np.mean(c2_l))
        mc_mean = max(float(np.mean(mc_l)), 1e-9)
        res[f"contacts_{kind}"] = float(np.mean(mc_l))
        res[f"distinct_partners_{kind}"] = float(np.mean(dp_l))
        res[f"psi1_yield_{kind}"] = float(np.mean(y1_l))
        res[f"psi2_yield_{kind}"] = float(np.mean(y2_l))
        res[f"kap_sat_{kind}"] = min(float(np.mean(y1_l)) / (p * mc_mean), 1.0)
        res[f"kap_psi2_{kind}"] = float(np.mean(y2_l)) / ((p2 ** 2) * mc_mean)

    res["K_cone_orig"] = res["N2_orig"] / max(res["N2_unsat_orig"], 1e-9)
    res["K_cone_shuf"] = res["N2_shuf"] / max(res["N2_unsat_shuf"], 1e-9)
    res["S_cone"] = math.log(max(res["K_cone_shuf"], 1e-9) / max(res["K_cone_orig"], 1e-9))
    res["B_tree"] = math.log(max(res["N2_unsat_orig"], 1e-9) / max(res["N2_unsat_shuf"], 1e-9))
    res["pred_log_shuf_orig"] = math.log(res["N_master_shuf"] / res["N_master_orig"])
    res["obs_log_shuf_orig"] = math.log(max(res["N_casc1_shuf"], 1.0) / max(res["N_casc1_orig"], 1.0))
    res["inv_kap_sat"] = 1.0 / max(res["kap_sat_orig"], 1e-6)
    res["omega_orig"] = res["g2_net_orig"] / max(res["g2_tree_orig"], 1e-9)
    res["S_psi1"] = math.log(max(res["kap_sat_shuf"], 1e-9) / max(res["kap_sat_orig"], 1e-9))
    res["S_psi2"] = math.log(max(res["kap_psi2_shuf"] + 1e-6, 1e-9) / max(res["kap_psi2_orig"] + 1e-6, 1e-9))
    res["coinc_boost_orig_vs_shuf"] = math.log(max(res["N_coinc2_orig"] + 0.25, 1e-9) / max(res["N_coinc2_shuf"] + 0.25, 1e-9))
    return res


# ---------------------------------------------------------------------------
# Build all clean, source-faithful paired intervention contrasts
# ---------------------------------------------------------------------------
def find_shard(bn: str) -> Path:
    matches = list((LOCAL_ATLAS / "01_Processed_networks").rglob(bn))
    if matches:
        return matches[0]
    p2 = LOCAL_ATLAS / "shards" / bn
    if p2.exists():
        return p2
    raise FileNotFoundError(bn)


def load_raw_csr_and_meta(bn: str, max_events: int | None = None):
    p = find_shard(bn)
    with np.load(p, allow_pickle=False) as z:
        md = json.loads(str(z["metadata_json"])) if "metadata_json" in z else {}
        t = np.asarray(z["time"], dtype=np.float64)
        ph = np.asarray(z["phase"]) if "phase" in z else np.zeros(len(t), dtype=np.int32)
        ph_lbl = [str(x) for x in z["phase_labels"]] if "phase_labels" in z else ["observed"]
        ly = np.asarray(z["layer"]) if "layer" in z else np.zeros(len(t), dtype=np.int32)
        ly_lbl = [str(x) for x in z["layer_labels"]] if "layer_labels" in z else ["default"]
        if "event_ptr" in z and "event_nodes" in z and len(z["event_ptr"]) == len(t) + 1 and len(z["event_nodes"]) > 0:
            ep = np.asarray(z["event_ptr"], dtype=np.int64)
            en = np.asarray(z["event_nodes"], dtype=np.int64)
            groups = [tuple(sorted(set(int(x) for x in en[ep[i]:ep[i + 1]]))) for i in range(len(t))]
        else:
            src = np.asarray(z["src"], dtype=np.int64)
            dst = np.asarray(z["dst"], dtype=np.int64)
            groups = [(int(min(a, b)), int(max(a, b))) if a != b else (int(a),) for a, b in zip(src, dst)]
    return t, groups, ph, ph_lbl, ly, ly_lbl, md


def build_all_contrasts() -> list[dict]:
    """Assemble paired (phase_A, phase_B) CSR streams with shared node IDs per system."""
    contrasts = []

    def add_pair(cid, system, category, role, label_a, label_b, t_a, g_a, t_b, g_b, cap=120_000):
        # Cap large phases using contiguous undecimated blocks (QC Rule 3)
        if len(t_a) > cap:
            t_a = t_a[-cap:]; g_a = g_a[-cap:]
        if len(t_b) > cap:
            t_b = t_b[:cap]; g_b = g_b[:cap]
        all_nodes = sorted({u for g in g_a for u in g if len(g) >= 2} | {u for g in g_b for u in g if len(g) >= 2})
        if len(all_nodes) < 10:
            return
        nmap = {u: i for i, u in enumerate(all_nodes)}
        ga_m = [tuple(nmap[u] for u in g) for g in g_a if len(g) >= 2]
        ta_m = np.asarray([t for t, g in zip(t_a, g_a) if len(g) >= 2], dtype=np.float64)
        gb_m = [tuple(nmap[u] for u in g) for g in g_b if len(g) >= 2]
        tb_m = np.asarray([t for t, g in zip(t_b, g_b) if len(g) >= 2], dtype=np.float64)
        csr_a = make_csr(ta_m, ga_m, n_nodes=len(all_nodes))
        csr_b = make_csr(tb_m, gb_m, n_nodes=len(all_nodes))
        if csr_a is not None and csr_b is not None:
            contrasts.append(dict(
                contrast_id=cid, system=system, category=category, role=role,
                phase_a=label_a, phase_b=label_b, csr_a=csr_a, csr_b=csr_b
            ))

    # 1. Wild songbird selective RFID feeder (Firth & Sheldon 2015): pre -> during + pre-half sham!
    t, g, ph, ph_lbl, ly, ly_lbl, md = load_raw_csr_and_meta("bio-intervention-songbird-selective-feeder.npz")
    idx_pre = [i for i, p in enumerate(ph) if ph_lbl[p] == "pre"]
    idx_dur = [i for i, p in enumerate(ph) if ph_lbl[p] == "during"]
    t_pre = t[idx_pre]; g_pre = [g[i] for i in idx_pre]
    t_dur = t[idx_dur]; g_dur = [g[i] for i in idx_dur]
    add_pair("songbird_selective_feeder", "Wild songbird RFID feeder", "topology_access", "treatment",
             "pre_open", "during_selective", t_pre, g_pre, t_dur[:25000], g_dur[:25000])
    mid = len(t_pre) // 2
    add_pair("songbird_pre_sham", "Wild songbird RFID feeder", "sham_control", "sham",
             "pre_half1", "pre_half2", t_pre[:mid], g_pre[:mid], t_pre[mid:], g_pre[mid:])

    # 2. Rhesus macaque staged enclosure fission: Baseline -> Corridor -> Restricted -> Separated + Baseline sham!
    t, g, ph, ph_lbl, _, _, _ = load_raw_csr_and_meta("dryad-rhesus-macaque-enclosure-fission.npz")
    by_ph = {lab: ([t[i] for i in range(len(t)) if ph_lbl[ph[i]] == lab],
                   [g[i] for i in range(len(t)) if ph_lbl[ph[i]] == lab]) for lab in ph_lbl}
    for stg in ["Corridor", "Restricted", "Separated"]:
        add_pair(f"macaque_Baseline_to_{stg}", "Rhesus macaque enclosure fission", "topology_access", "treatment",
                 "Baseline", stg, np.asarray(by_ph["Baseline"][0]), by_ph["Baseline"][1],
                 np.asarray(by_ph[stg][0]), by_ph[stg][1])
    tb0, gb0 = np.asarray(by_ph["Baseline"][0]), by_ph["Baseline"][1]
    m_mac = len(tb0) // 2
    add_pair("macaque_baseline_sham", "Rhesus macaque enclosure fission", "sham_control", "sham",
             "Baseline_h1", "Baseline_h2", tb0[:m_mac], gb0[:m_mac], tb0[m_mac:], gb0[m_mac:])

    # 3. Wild great-tit flockmate removal (Firth et al.): pre weeks (2->3, 3->4 sham) vs removal (4->5, 4->6) & recovery (5->8)
    t, g, ph, ph_lbl, _, _, _ = load_raw_csr_and_meta("dryad-wild-bird-flockmate-removal.npz")
    by_wk = {lab: (np.asarray([t[i] for i in range(len(t)) if ph_lbl[ph[i]] == lab]),
                   [g[i] for i in range(len(t)) if ph_lbl[ph[i]] == lab]) for lab in ph_lbl}
    add_pair("great_tit_sham_wk2_wk3", "Wild great-tit flockmate removal", "sham_control", "sham",
             "week_2_pre", "week_3_pre", *by_wk["week_2"], *by_wk["week_3"])
    add_pair("great_tit_sham_wk3_wk4", "Wild great-tit flockmate removal", "sham_control", "sham",
             "week_3_pre", "week_4_pre", *by_wk["week_3"], *by_wk["week_4"])
    add_pair("great_tit_removal_wk4_wk5", "Wild great-tit flockmate removal", "topology_access", "treatment",
             "week_4_pre", "week_5_removal", *by_wk["week_4"], *by_wk["week_5"])
    add_pair("great_tit_removal_wk4_wk6", "Wild great-tit flockmate removal", "topology_access", "treatment",
             "week_4_pre", "week_6_removal", *by_wk["week_4"], *by_wk["week_6"])

    # 4. Domestic sheep parasite intervention (12 replicate groups: 4 Control, 4 Partial, 4 Parasitised)
    # Pool within each treatment arm across pre_parasite vs source_patent_parasite & source_parasite (excluding day64)
    t, g, ph, ph_lbl, ly, ly_lbl, _ = load_raw_csr_and_meta("bio-intervention-domestic-sheep-parasite.npz")
    t_max_valid = t.min() + 63.0 * 86400.0  # exclude ambiguous day 64 per SHEEP_PHASE_AUDIT.json
    for arm_prefix, arm_role, arm_cat in [
        ("Control_", "sham", "sham_control"),
        ("Partial_Parasitised_", "treatment", "clock_physiology"),
        ("Parasitised_", "treatment", "clock_physiology"),
    ]:
        # Evaluate pooled arm AND individual groups if large enough
        idx_arm_pre = [i for i in range(len(t)) if ly_lbl[ly[i]].startswith(arm_prefix) and ph_lbl[ph[i]] == "pre_parasite" and t[i] < t_max_valid]
        idx_arm_inf = [i for i in range(len(t)) if ly_lbl[ly[i]].startswith(arm_prefix) and ph_lbl[ph[i]] == "source_parasite" and t[i] < t_max_valid]
        idx_arm_post = [i for i in range(len(t)) if ly_lbl[ly[i]].startswith(arm_prefix) and ph_lbl[ph[i]] == "post_parasite" and t[i] < t_max_valid]
        add_pair(f"sheep_{arm_prefix.rstrip('_')}_active", f"Domestic sheep ({arm_prefix.rstrip('_')})", arm_cat, arm_role,
                 "pre_parasite", "parasite_active", t[idx_arm_pre], [g[i] for i in idx_arm_pre],
                 t[idx_arm_inf[:35000]], [g[i] for i in idx_arm_inf[:35000]])
        add_pair(f"sheep_{arm_prefix.rstrip('_')}_post", f"Domestic sheep ({arm_prefix.rstrip('_')})", arm_cat, arm_role,
                 "pre_parasite", "post_parasite", t[idx_arm_pre], [g[i] for i in idx_arm_pre],
                 t[idx_arm_post[:35000]], [g[i] for i in idx_arm_post[:35000]])

    # 5. Honeybee trophallaxis with mid-trial forager removal (5 replicate trials + pre-removal sham per trial!)
    hb_table = [(1, "2013-07-03", 8, 29), (2, "2013-07-16", 7, 46), (3, "2013-08-06", 7, 35),
                (4, "2013-09-16", 7, 13), (5, "2013-09-30", 9, 21)]
    raw_dir = LOCAL_ATLAS / "raw_interventions"
    for trial, date_s, r_day, pct in hb_table:
        zp = raw_dir / f"honeybee_trial{trial}.zip"
        if zp.exists():
            with zipfile.ZipFile(zp) as zf:
                txt_name = next(n for n in zf.namelist() if n.endswith(".txt"))
                df_hb = pd.read_csv(zf.open(txt_name))
            tt = df_hb["begin"].to_numpy(dtype=np.float64) / 1000.0
            gg = list(zip(df_hb["id1"].to_numpy(dtype=np.int64), df_hb["id2"].to_numpy(dtype=np.int64)))
            onset = (pd.Timestamp(date_s, tz="UTC") + pd.Timedelta(days=r_day - 1)).timestamp()
            # Use protocol windows: pre = [onset - 3.5d, onset - 0.5d], post = [onset + 0.5d, onset + 2.5d]
            m_pre = (tt >= onset - 3.5 * 86400) & (tt < onset - 0.5 * 86400)
            m_post = (tt >= onset + 0.5 * 86400) & (tt < onset + 2.5 * 86400)
            idx_p = np.flatnonzero(m_pre); idx_q = np.flatnonzero(m_post)
            if len(idx_p) >= 2000 and len(idx_q) >= 2000:
                add_pair(f"honeybee_removal_T{trial}", f"Honeybee forager removal T{trial} ({pct}%)", "clock_physiology", "treatment",
                         "pre_removal", "post_removal", tt[idx_p], [gg[i] for i in idx_p], tt[idx_q], [gg[i] for i in idx_q], cap=60_000)
                mid_hb = len(idx_p) // 2
                if mid_hb >= 2000:
                    add_pair(f"honeybee_sham_T{trial}", f"Honeybee pre-removal sham T{trial}", "sham_control", "sham",
                             "pre_h1", "pre_h2", tt[idx_p[:mid_hb]], [gg[i] for i in idx_p[:mid_hb]],
                             tt[idx_p[mid_hb:]], [gg[i] for i in idx_p[mid_hb:]], cap=40_000)

    # 6. Fish lateral-line sensory ablation across school sizes (intact vs neomycin, school sizes 30, 45, 60)
    t, g, ph, ph_lbl, ly, ly_lbl, _ = load_raw_csr_and_meta("dryad-fish-flow-sensing-schools.npz")
    for sz_lbl in ["school_size_30", "school_size_45", "school_size_60"]:
        i_int = [i for i in range(len(t)) if ly_lbl[ly[i]] == sz_lbl and ph_lbl[ph[i]] == "intact"]
        i_neo = [i for i in range(len(t)) if ly_lbl[ly[i]] == sz_lbl and ph_lbl[ph[i]] == "neomycin"]
        add_pair(f"fish_{sz_lbl}_neomycin", f"Fish lateral-line ablation ({sz_lbl})", "clock_physiology", "treatment",
                 "intact", "neomycin", t[i_int], [g[i] for i in i_int], t[i_neo], [g[i] for i in i_neo])

    # 7. Rewilded mouse parasite challenge (block 1 & block 2: pre_challenge -> post_challenge)
    t, g, ph, ph_lbl, ly, ly_lbl, _ = load_raw_csr_and_meta("bio-intervention-rewilded-mouse-infection.npz")
    for blk in ["block1", "block2"]:
        i_pre = [i for i in range(len(t)) if ly_lbl[ly[i]] == blk and ph_lbl[ph[i]] == "pre_challenge"]
        i_pst = [i for i in range(len(t)) if ly_lbl[ly[i]] == blk and ph_lbl[ph[i]] == "post_challenge"]
        add_pair(f"mouse_infection_{blk}", f"Rewilded mouse parasite ({blk})", "clock_physiology", "treatment",
                 "pre_challenge", "post_challenge", t[i_pre], [g[i] for i in i_pre], t[i_pst], [g[i] for i in i_pst])

    # 8. Byzantine robot-swarm blockchain token economy (Strobel et al. Sci. Robotics 2023):
    #    Use corrected per-run records in robot_corrected_records.csv.gz (Experiment_G1, 24 robots, 0 vs 2,3,4,6,9 Byzantine!)
    rob_csv = HAZARD_REPO / "datasets/atlas_consolidation/outputs/perturbation_response/robot_corrected_records.csv.gz"
    if rob_csv.exists():
        df_rob = pd.read_csv(rob_csv)
        df_g1 = df_rob[df_rob["family"] == "Experiment_G1"].copy()
        # Concatenate runs of each Byzantine count with clean gap offsets > max horizon so no run bridges another!
        by_byz = {}
        for nb in [0, 2, 3, 4, 6, 9]:
            sub = df_g1[df_g1["condition"].str.startswith(f"24rob-{nb}byz-")].copy()
            t_list, g_list = [], []
            offset = 0.0
            for cond, grp in sub.groupby("condition", sort=True):
                grp = grp.sort_values("run_local_time")
                for r_node, rt, peers_s in zip(grp["robot"], grp["run_local_time"], grp["buffer_peers"]):
                    if isinstance(peers_s, str) and peers_s.strip():
                        ps = [int(x) for x in peers_s.split(";") if x.strip().isdigit()]
                        if ps:
                            t_list.append(float(rt) + offset)
                            g_list.append(tuple(sorted({int(r_node)} | set(ps))))
                if t_list:
                    offset = max(t_list) + 1e6  # 10^6 s gap prevents any cross-run window leakage!
            by_byz[nb] = (np.asarray(t_list, dtype=np.float64), g_list)
        # Split 0_byzantine odd vs even reps as sham control!
        sub0 = df_g1[df_g1["condition"].str.startswith("24rob-0byz-")].copy()
        conds0 = sorted(sub0["condition"].unique())
        t0a, g0a, t0b, g0b = [], [], [], []
        off_a, off_b = 0.0, 0.0
        for idx_c, cond in enumerate(conds0):
            grp = sub0[sub0["condition"] == cond].sort_values("run_local_time")
            for r_node, rt, peers_s in zip(grp["robot"], grp["run_local_time"], grp["buffer_peers"]):
                if isinstance(peers_s, str) and peers_s.strip():
                    ps = [int(x) for x in peers_s.split(";") if x.strip().isdigit()]
                    if ps:
                        if idx_c % 2 == 0:
                            t0a.append(float(rt) + off_a); g0a.append(tuple(sorted({int(r_node)} | set(ps))))
                        else:
                            t0b.append(float(rt) + off_b); g0b.append(tuple(sorted({int(r_node)} | set(ps))))
            if t0a: off_a = max(t0a) + 1e6
            if t0b: off_b = max(t0b) + 1e6
        add_pair("robot_swarm_0byz_sham", "Byzantine robot blockchain (0 vs 0 sham)", "sham_control", "sham",
                 "0_byz_even", "0_byz_odd", np.asarray(t0a), g0a, np.asarray(t0b), g0b)
        for nb in [2, 3, 4, 6, 9]:
            add_pair(f"robot_swarm_0_to_{nb}byz", f"Byzantine robot blockchain (0 -> {nb}/24 Byz)", "engineered_cyber", "treatment",
                     "0_byzantine", f"{nb}_byzantine", *by_byz[0], *by_byz[nb])

    # 9. UNSW ToN-IoT: normal baseline vs specific attack modes (ddos, dos, backdoor, scanning, ransomware, password)
    t, g, ph, ph_lbl, ly, ly_lbl, _ = load_raw_csr_and_meta("rescan-unsw-ton-iot.npz")
    i_norm = [i for i in range(len(t)) if ly_lbl[ly[i]] == "normal"][:80_000]
    t_norm = t[i_norm]; g_norm = [g[i] for i in i_norm]
    m_tn = len(t_norm) // 2
    add_pair("ton_iot_normal_sham", "UNSW ToN-IoT (benign sham)", "sham_control", "sham",
             "normal_h1", "normal_h2", t_norm[:m_tn], g_norm[:m_tn], t_norm[m_tn:], g_norm[m_tn:])
    for atk in ["ddos", "dos", "backdoor", "scanning", "ransomware", "password"]:
        i_atk = [i for i in range(len(t)) if ly_lbl[ly[i]] == atk][:80_000]
        if len(i_atk) >= 5000:
            add_pair(f"ton_iot_normal_to_{atk}", f"UNSW ToN-IoT ({atk} attack)", "engineered_cyber", "treatment",
                     "normal", atk, t_norm, g_norm, t[i_atk], [g[i] for i in i_atk])

    # 10. Industrial PLC fault injection (RIUBU DAYPSCI v1) & Wind Farm Dynamic Yaw / AeroUp
    t, g, ph, ph_lbl, _, _, _ = load_raw_csr_and_meta("riubu-daypsci-v1.npz")
    i_nom = [i for i in range(len(t)) if ph_lbl[ph[i]] == "nominal"]
    i_act = [i for i in range(len(t)) if ph_lbl[ph[i]] in ("perturbation_active", "fault_state")]
    add_pair("daypsci_plc_fault", "DAYPSCI industrial PLC fault", "engineered_cyber", "treatment",
             "nominal", "fault_active", t[i_nom], [g[i] for i in i_nom], t[i_act], [g[i] for i in i_act])

    t, g, ph, ph_lbl, _, _, _ = load_raw_csr_and_meta("zenodo-hill-of-towie-wind-farm.npz")
    i_yoff = [i for i in range(len(t)) if ph_lbl[ph[i]] == "dynamic_yaw_off"]
    i_yon = [i for i in range(len(t)) if ph_lbl[ph[i]] == "dynamic_yaw_on"]
    add_pair("wind_dynamic_yaw_on_off", "Wind farm Dynamic Yaw controller", "engineered_cyber", "treatment",
             "yaw_off", "yaw_on", t[i_yoff], [g[i] for i in i_yoff], t[i_yon], [g[i] for i in i_yon])
    i_apre = [i for i in range(len(t)) if ph_lbl[ph[i]] == "pre_aeroup"][-80_000:]
    i_apst = [i for i in range(len(t)) if ph_lbl[ph[i]] == "post_aeroup"][:80_000]
    add_pair("wind_aeroup_upgrade", "Wind farm AeroUp blade retrofit", "engineered_cyber", "treatment",
             "pre_aeroup", "post_aeroup", t[i_apre], [g[i] for i in i_apre], t[i_apst], [g[i] for i in i_apst])

    # 11. Exogenous Global Rate / Market Shocks (Higgs 8.5x surge, Terra collapse, Ethereum Merge, Enron SEC inquiry)
    # Higgs announcement: 2012-07-04 08:00:00 UTC (shard starts 2012-07-01 00:00:00 UTC = 1341100800)
    t, g, _, _, _, _, md = load_raw_csr_and_meta("snap-higgs-twitter.npz")
    orig_h = float(md.get("time_origin_unix") or 1341100800.0)
    abs_h = t + orig_h if t.max() < 1e9 else t
    cut_h = pd.Timestamp("2012-07-04 08:00:00", tz="UTC").timestamp()
    ip_h = np.flatnonzero(abs_h < cut_h - 1800)[-80_000:]
    iq_h = np.flatnonzero(abs_h > cut_h + 1800)[:80_000]
    if len(ip_h) >= 2000 and len(iq_h) >= 2000:
        add_pair("higgs_announcement_surge", "Higgs Twitter 8.5x announcement", "exogenous_rate_shock", "shock",
                 "pre_announcement", "post_announcement", abs_h[ip_h], [g[i] for i in ip_h], abs_h[iq_h], [g[i] for i in iq_h])

    # ERC20 Stablecoins: Terra collapse (2022-05-09) & Ethereum Merge (2022-09-15)
    t, g, _, _, _, _, md = load_raw_csr_and_meta("snap-erc20-stablecoins.npz")
    orig_s = float(md.get("time_origin_unix") or 0.0)
    abs_s = t + orig_s if t.max() < 1e9 else t
    for cid_s, title_s, dt_s in [
        ("stablecoins_terra_collapse", "ERC-20 Terra/UST panic", "2022-05-09"),
        ("stablecoins_ethereum_merge", "ERC-20 Ethereum Merge", "2022-09-15"),
    ]:
        cut_s = pd.Timestamp(dt_s, tz="UTC").timestamp()
        i0 = int(np.searchsorted(abs_s, cut_s))
        lo_p = max(0, i0 - 80_000); hi_q = min(len(abs_s), i0 + 80_000)
        add_pair(cid_s, title_s, "exogenous_rate_shock", "shock",
                 f"pre_{dt_s}", f"post_{dt_s}", abs_s[lo_p:i0], g[lo_p:i0], abs_s[i0:hi_q], g[i0:hi_q])

    # Enron employees: SEC inquiry (2001-10-22)
    t, g, _, _, _, _, md = load_raw_csr_and_meta("network-repository-ia-enron-employees.npz")
    orig_e = float(md.get("time_origin_unix") or 0.0)
    abs_e = t + orig_e if t.max() < 1e9 else t
    cut_e = pd.Timestamp("2001-10-22", tz="UTC").timestamp()
    ip_e = np.flatnonzero(abs_e < cut_e)[-25_000:]
    iq_e = np.flatnonzero(abs_e >= cut_e)[:25_000]
    if len(ip_e) >= 1000 and len(iq_e) >= 1000:
        add_pair("enron_sec_inquiry", "Enron SEC investigation", "exogenous_rate_shock", "shock",
                 "pre_SEC", "post_SEC", abs_e[ip_e], [g[i] for i in ip_e], abs_e[iq_e], [g[i] for i in iq_e])

    return contrasts


def run_single_contrast(c: dict) -> dict | None:
    csr_a, csr_b = c["csr_a"], c["csr_b"]
    mu_a = compute_mu(csr_a["time"], csr_a["ptr"], csr_a["flat"])
    mu_b = compute_mu(csr_b["time"], csr_b["ptr"], csr_b["flat"])
    if not (np.isfinite(mu_a) and mu_a > 0 and np.isfinite(mu_b) and mu_b > 0):
        return None

    kap_a = estimate_entity_kappa(csr_a["time"], csr_a["ptr"], csr_a["flat"])
    kap_b = estimate_entity_kappa(csr_b["time"], csr_b["ptr"], csr_b["flat"])

    # 1. Fixed physical deadline D0 = 10 * mu_a (calibrated strictly on baseline phase A!)
    span_a = compute_within_segment_span(csr_a["time"])
    span_b = compute_within_segment_span(csr_b["time"])
    D0 = 10.0 * mu_a
    max_d0 = 0.30 * min(span_a, span_b)
    D_phys = min(D0, max_d0)
    tau_phys = 0.5 * (D_phys / 10.0)

    ev_a_phys = evaluate_stream_at_deadline(csr_a, D_phys, tau_phys, seed=20260911)
    ev_b_phys = evaluate_stream_at_deadline(csr_b, D_phys, tau_phys, seed=20260911)

    # 2. Intrinsic phase deadline D_phase = 10 * mu_phase (within-phase burstiness regime shift!)
    Da_own = min(10.0 * mu_a, 0.30 * span_a)
    Db_own = min(10.0 * mu_b, 0.30 * span_b)
    ev_a_own = evaluate_stream_at_deadline(csr_a, Da_own, 0.5 * (Da_own / 10.0), seed=20260921)
    ev_b_own = evaluate_stream_at_deadline(csr_b, Db_own, 0.5 * (Db_own / 10.0), seed=20260921)

    if ev_a_phys is None or ev_b_phys is None or ev_a_own is None or ev_b_own is None:
        return None

    rate_a = len(csr_a["time"]) / max(float(csr_a["time"][-1]), 1e-9)
    rate_b = len(csr_b["time"]) / max(float(csr_b["time"][-1]), 1e-9)

    row = dict(
        contrast_id=c["contrast_id"],
        system=c["system"],
        category=c["category"],
        role=c["role"],
        phase_a=c["phase_a"],
        phase_b=c["phase_b"],
        nodes=csr_a["n"],
        events_a=len(csr_a["time"]),
        events_b=len(csr_b["time"]),
        log_rate_ratio=math.log(rate_b / rate_a),
        mu_a=mu_a,
        mu_b=mu_b,
        kappa_a=kap_a,
        kappa_b=kap_b,
        d_kappa=kap_b - kap_a if (np.isfinite(kap_a) and np.isfinite(kap_b)) else np.nan,
        # --- BACKTEST 1A: Direct Pre->Post Outbreak Size Change at Fixed Physical Horizon D_phys ---
        D_phys=D_phys,
        N_orig_a=ev_a_phys["N_casc1_orig"],
        N_orig_b=ev_b_phys["N_casc1_orig"],
        obs_d_ln_N_orig=math.log(max(ev_b_phys["N_casc1_orig"], 1.0) / max(ev_a_phys["N_casc1_orig"], 1.0)),
        pred_d_ln_N_master=math.log(ev_b_phys["N_master_orig"] / ev_a_phys["N_master_orig"]),
        naive_d_ln_N_linear=math.log((1.0 + ev_b_phys["m1_orig"]) / (1.0 + ev_a_phys["m1_orig"])),
        # --- BACKTEST 1B: Shift in Within-Phase Burstiness Effect ln(N_shuf / N_orig) ---
        obs_burst_eff_a=ev_a_own["obs_log_shuf_orig"],
        obs_burst_eff_b=ev_b_own["obs_log_shuf_orig"],
        obs_d_burst_eff=ev_b_own["obs_log_shuf_orig"] - ev_a_own["obs_log_shuf_orig"],
        pred_burst_eff_a=ev_a_own["pred_log_shuf_orig"],
        pred_burst_eff_b=ev_b_own["pred_log_shuf_orig"],
        pred_d_burst_eff=ev_b_own["pred_log_shuf_orig"] - ev_a_own["pred_log_shuf_orig"],
        # --- BACKTEST 2: Orthogonal Mechanism Coordinates ---
        S_cone_a=ev_a_own["S_cone"],
        S_cone_b=ev_b_own["S_cone"],
        d_S_cone=ev_b_own["S_cone"] - ev_a_own["S_cone"],
        B_tree_a=ev_a_own["B_tree"],
        B_tree_b=ev_b_own["B_tree"],
        d_B_tree=ev_b_own["B_tree"] - ev_a_own["B_tree"],
        inv_kap_sat_a=ev_a_phys["inv_kap_sat"],
        inv_kap_sat_b=ev_b_phys["inv_kap_sat"],
        d_ln_inv_kap_sat=math.log(ev_b_phys["inv_kap_sat"] / ev_a_phys["inv_kap_sat"]),
        omega_a=ev_a_phys["omega_orig"],
        omega_b=ev_b_phys["omega_orig"],
        # --- BACKTEST 3: Critical Phase-Boundary Crossing (S_cone = B_tree) ---
        phase_sign_flip=bool(np.sign(ev_a_own["obs_log_shuf_orig"]) != np.sign(ev_b_own["obs_log_shuf_orig"])
                             and abs(ev_a_own["obs_log_shuf_orig"]) > 0.03 and abs(ev_b_own["obs_log_shuf_orig"]) > 0.03),
        pred_sign_flip=bool(np.sign(ev_a_own["pred_log_shuf_orig"]) != np.sign(ev_b_own["pred_log_shuf_orig"])),
        # --- BACKTEST 4: Convex-Concave Intervention Mirror Duality (Psi_1 vs Psi_2 at Fixed Physical D_phys) ---
        kap_psi1_a=ev_a_phys["kap_sat_orig"],
        kap_psi1_b=ev_b_phys["kap_sat_orig"],
        d_ln_kap_psi1=math.log(max(ev_b_phys["kap_sat_orig"], 1e-6) / max(ev_a_phys["kap_sat_orig"], 1e-6)),
        kap_psi2_a=ev_a_phys["kap_psi2_orig"],
        kap_psi2_b=ev_b_phys["kap_psi2_orig"],
        d_ln_kap_psi2=math.log(max(ev_b_phys["kap_psi2_orig"] + 1e-5, 1e-6) / max(ev_a_phys["kap_psi2_orig"] + 1e-5, 1e-6)),
        obs_d_ln_coinc2=math.log(max(ev_b_phys["N_coinc2_orig"] + 0.25, 1e-6) / max(ev_a_phys["N_coinc2_orig"] + 0.25, 1e-6)),
        coinc_boost_a=ev_a_own["coinc_boost_orig_vs_shuf"],
        coinc_boost_b=ev_b_own["coinc_boost_orig_vs_shuf"],
    )
    return row


def main():
    print("Building source-faithful perturbation contrasts...")
    contrasts = build_all_contrasts()
    print(f"Constructed {len(contrasts)} paired contrasts across all 4 perturbation classes + sham controls.")

    # Warm up Numba JIT on tiny dummy arrays before fork/pool
    dt = np.array([0.0, 1.0, 2.0], dtype=np.float64)
    dp = np.array([0, 2, 4, 6], dtype=np.int64)
    df_ = np.array([0, 1, 1, 2, 0, 2], dtype=np.int64)
    causal_two_step_operator(dt, dp, df_, 4, 2.5, 0, 0.2)
    dyad_multiplicity_psi12(dt, dp, df_, 4, 2.5, 0, 0.2, 0.2)
    contagion_simple(dt, dp, df_, 4, 0.2, 2.5, 0, 42)
    coincidence_cascade(dt, dp, df_, 4, 0.5, 2.5, 0)

    rows = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=12) as ex:
        for r in ex.map(run_single_contrast, contrasts):
            if r is not None:
                rows.append(r)
                print(f"  [OK] {r['contrast_id']:32s} | d_ln_N_obs={r['obs_d_ln_N_orig']:+.3f} vs pred={r['pred_d_ln_N_master']:+.3f} (naive={r['naive_d_ln_N_linear']:+.3f}) | d_burst_obs={r['obs_d_burst_eff']:+.3f} vs pred={r['pred_d_burst_eff']:+.3f}")

    df = pd.DataFrame(rows)
    df.to_csv(OUT_DIR / "perturbation_backtest_results.csv", index=False)
    df.to_csv(LATEX_DATA / "perturbation_backtest_results.csv", index=False)

    print("\n" + "=" * 88)
    print(f"SUMMARY OF ALL 4 CAUSAL PERTURBATION BACKTESTS (N = {len(df)} contrasts)")
    print("=" * 88)

    # Backtest 1A: Pre->Post Cascade Reach Change at Fixed Physical Horizon
    r_m, p_m = stats.pearsonr(df["pred_d_ln_N_master"], df["obs_d_ln_N_orig"])
    rho_m, ps_m = stats.spearmanr(df["pred_d_ln_N_master"], df["obs_d_ln_N_orig"])
    r_n, p_n = stats.pearsonr(df["naive_d_ln_N_linear"], df["obs_d_ln_N_orig"])
    mae_m = float(np.mean(np.abs(df["pred_d_ln_N_master"] - df["obs_d_ln_N_orig"])))
    mae_n = float(np.mean(np.abs(df["naive_d_ln_N_linear"] - df["obs_d_ln_N_orig"])))
    active_chg = df[np.abs(df["obs_d_ln_N_orig"]) > 0.05]
    sign_m = float(np.mean(np.sign(active_chg["pred_d_ln_N_master"]) == np.sign(active_chg["obs_d_ln_N_orig"])))
    print(f"[BACKTEST 1A] Pre->Post Outbreak Shift Delta ln N_orig(D0) across {len(df)} contrasts:")
    print(f"  Zero-Param Master Law : Pearson r = {r_m:+.4f} (p = {p_m:.2e}), Spearman rho = {rho_m:+.4f} (p = {ps_m:.2e}), MAE = {mae_m:.3f}, Sign Acc (|d|>0.05, n={len(active_chg)}) = {sign_m*100:.1f}%")
    print(f"  Naive Contact-Rate Law: Pearson r = {r_n:+.4f} (p = {p_n:.2e}), MAE = {mae_n:.3f} ({mae_n/max(mae_m,1e-9):.2f}x larger error!)")

    # Backtest 1B: Shift in Burstiness Regime Delta ln(N_shuf / N_orig)
    rb, pb = stats.pearsonr(df["pred_d_burst_eff"], df["obs_d_burst_eff"])
    rhob, psb = stats.spearmanr(df["pred_d_burst_eff"], df["obs_d_burst_eff"])
    act_b = df[np.abs(df["obs_d_burst_eff"]) > 0.05]
    sign_b = float(np.mean(np.sign(act_b["pred_d_burst_eff"]) == np.sign(act_b["obs_d_burst_eff"])))
    print(f"\n[BACKTEST 1B] Pre->Post Shift in Burstiness Effect Delta ln(N_shuf/N_orig):")
    print(f"  Zero-Param (Delta S_cone - Delta B_tree): Pearson r = {rb:+.4f} (p = {pb:.2e}), Spearman rho = {rhob:+.4f} (p = {psb:.2e}), Sign Acc (n={len(act_b)}) = {sign_b*100:.1f}%")

    # Sham vs Real Treatment Magnitude Check!
    shams = df[df["role"] == "sham"]
    treats = df[df["role"] == "treatment"]
    print(f"\n[SHAM SELECTIVITY CHECK] Sham Controls (n={len(shams)}) vs Imposed Treatments (n={len(treats)}):")
    print(f"  Median |obs_d_ln_N_orig| : Sham = {np.median(np.abs(shams['obs_d_ln_N_orig'])):.3f}  vs  Treatment = {np.median(np.abs(treats['obs_d_ln_N_orig'])):.3f}")
    print(f"  Median |pred_d_ln_N_mast|: Sham = {np.median(np.abs(shams['pred_d_ln_N_master'])):.3f}  vs  Treatment = {np.median(np.abs(treats['pred_d_ln_N_master'])):.3f}")
    print(f"  Median |obs_d_burst_eff| : Sham = {np.median(np.abs(shams['obs_d_burst_eff'])):.3f}  vs  Treatment = {np.median(np.abs(treats['obs_d_burst_eff'])):.3f}")

    # Backtest 2: Orthogonal Mechanism Attribution by Category
    print("\n[BACKTEST 2] Orthogonal Mechanism Shifts by Perturbation Category (median shifts):")
    for cat, grp in df.groupby("category"):
        print(f"  {cat:22s} (n={len(grp):2d}): med|d_S_cone|={np.median(np.abs(grp['d_S_cone'])):.3f}, med|d_B_tree|={np.median(np.abs(grp['d_B_tree'])):.3f}, med|d_kappa|={np.nanmedian(np.abs(grp['d_kappa'])):.3f}, med|d_ln(1/kap_sat)|={np.median(np.abs(grp['d_ln_inv_kap_sat'])):.3f}")

    # Backtest 3: Empirical Crossing of the Critical Phase Boundary (S_cone = B_tree)
    flips = df[df["phase_sign_flip"]]
    print(f"\n[BACKTEST 3] Interventions Crossing the Critical Sign-Flip Boundary (n = {len(flips)}):")
    for _, r in flips.iterrows():
        print(f"  * {r['contrast_id']:30s}: obs {r['obs_burst_eff_a']:+.3f} -> {r['obs_burst_eff_b']:+.3f} | pred {r['pred_burst_eff_a']:+.3f} -> {r['pred_burst_eff_b']:+.3f} (pred_flip={r['pred_sign_flip']})")

    # Backtest 4: Convex-Concave Mirror Duality Under Partner Concentration Shifts
    # Whenever an intervention increases tie repetition (d_ln_kap_psi1 < -0.02, i.e., concave efficiency drops),
    # does convex 2-hit efficiency kap_psi2 move in the OPPOSITE direction (d_ln_kap_psi2 > 0)?
    sig_sat = df[np.abs(df["d_ln_kap_psi1"]) > 0.02].copy()
    opp_sign = np.mean(np.sign(sig_sat["d_ln_kap_psi1"]) == -np.sign(sig_sat["d_ln_kap_psi2"]))
    r_dual, p_dual = stats.spearmanr(sig_sat["d_ln_kap_psi1"], sig_sat["d_ln_kap_psi2"])
    print(f"\n[BACKTEST 4] Convex-Concave Intervention Mirror Duality (|Delta ln kap_Psi1| > 0.02, n = {len(sig_sat)}):")
    print(f"  Opposite-sign efficiency response (Delta ln kap_Psi1 vs Delta ln kap_Psi2): {opp_sign*100:.1f}% opposite! Spearman rho = {r_dual:+.4f} (p = {p_dual:.2e})")
    for _, r in sig_sat.sort_values("d_ln_kap_psi1").head(8).iterrows():
        print(f"    {r['contrast_id']:30s}: d_ln_kap_Psi1 (concave r=1) = {r['d_ln_kap_psi1']:+.3f}  <-->  d_ln_kap_Psi2 (convex r=2) = {r['d_ln_kap_psi2']:+.3f} | d_ln_N1={r['obs_d_ln_N_orig']:+.3f}, d_ln_N2_coinc={r['obs_d_ln_coinc2']:+.3f}")


if __name__ == "__main__":
    main()
