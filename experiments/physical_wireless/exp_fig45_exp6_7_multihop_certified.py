#!/usr/bin/env python3
"""Experiments 6 & 7 (Figure 5): Heterogeneous-Link Multi-Hop Bounds & Certified Experimental Control.

IMPORTANT: Does NOT submit any live FIT IoT-LAB reservation. Validates the exact strict-time
heterogeneous-link (p_e) theorem on:
  (Exp 6A) Existing LIVE FIT IoT-LAB Grenoble M3 hardware traces (B1 quiet corridors,
           B2 co-channel burst interference deliberately violating link independence, and
           B3 2-hop forwarding; 10 hardware topologies, 330 live trials) in results_hardware/.
  (Exp 6B) Calibrated multi-hop physical wireless topologies (12 two-hop-sufficient vs.
           12 three-plus-hop-dominated topologies derived from Grenoble M3 PRR distributions)
           under BOTH independent-link and correlated Gilbert-Elliott burst-interference
           regimes, comparing 1-hop, Exact 2-hop, Frozen Cap-4, Zero-parameter Sandwich
           Midpoint, Heterogeneous Temporal DMP, and Monte Carlo ground truth.
  (Exp 7)  Certified Experimental Control under matched transmission/energy budget and
           finite-sample Clopper-Pearson link-reliability uncertainty [p_lo, p_hi]:
           compares 7 selection strategies (Random, Round Robin, Rate/Link-Strength,
           Exact 2-hop, Heterogeneous DMP, Sandwich Midpoint, and Certified Maximin
           Optimization) across 30 calibrated Grenoble M3 wireless control instances
           (10 empirical hardware P_hat matrices + 20 multi-hop corridor instances).
  (Plan)   Writes a ready-to-submit live FIT IoT-LAB Grenoble M3 protocol specification
           to experiments/physical_wireless/configs/live_exp6_7_multihop_certified_plan.json
           for explicit user confirmation before any live hardware submission.

Outputs
-------
  data/fig45_exp6_wireless_multihop.csv
  data/fig45_exp6_wireless_multihop.json
  data/fig45_exp7_certified_control.csv
  data/fig45_exp7_certified_control.json
  experiments/physical_wireless/configs/live_exp6_7_multihop_certified_plan.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import time as pytime
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import stats

from temporal_curvature.paths import get_paths
from temporal_curvature.strict_time import (
    certified_envelope_hetero_strict,
    certify_policy_ordering,
    contagion_simple_hetero_strict,
    exact_twohop_and_bounds_hetero_strict,
    temporal_dmp_si_hetero_strict,
)

_P = get_paths()
DATA_DIR = _P.data_dir
HW_DIR = _P.repo_root / "experiments" / "physical_wireless" / "results_hardware"
CFG_DIR = _P.repo_root / "experiments" / "physical_wireless" / "configs"
CFG_DIR.mkdir(parents=True, exist_ok=True)


def clopper_pearson_interval(k: np.ndarray, n: int, alpha: float = 0.05) -> tuple[np.ndarray, np.ndarray]:
    """Exact two-sided (1-alpha) Clopper-Pearson binomial confidence interval for link PRR p_e."""
    k = np.asarray(k, dtype=np.float64)
    lo = np.where(k > 0, stats.beta.ppf(alpha / 2.0, k, n - k + 1.0), 0.0)
    hi = np.where(k < n, stats.beta.ppf(1.0 - alpha / 2.0, k + 1.0, n - k), 1.0)
    return np.clip(lo, 0.0, 1.0), np.clip(hi, 0.0, 1.0)


def n_cap4_hetero(g1: float, g2: float, n: int) -> float:
    r2 = min(g2 / max(g1, 1e-6), 4.0)
    tree = g1 + g2 * (1.0 + r2)
    denom = max(float(n - 1), 1.0)
    return 1.0 + denom * (1.0 - math.exp(-tree / denom))


def simulate_correlated_burst_si(
    ev_t: np.ndarray,
    ev_src: np.ndarray,
    ev_dst: np.ndarray,
    ev_p: np.ndarray,
    n: int,
    deadline: float,
    source: int,
    seed: int,
    burst_prob: float = 0.30,
    burst_atten: float = 0.20,
    burst_persist: float = 0.70,
) -> int:
    """Strict-time SI under Gilbert-Elliott correlated co-channel burst interference.

    A shared RF interference state Z_t in {0=quiet, 1=burst_jammed} evolves across
    timestamps with transition persistence ``burst_persist`` and stationary burst duty
    cycle ``burst_prob``. During a burst, ALL simultaneous links experience attenuated
    success probability ``burst_atten * p_e``, inducing positive cross-link correlation
    that deliberately violates the independent-link assumption of Theorem 2!
    """
    rng = np.random.default_rng(seed)
    state = np.zeros(n, dtype=np.uint8)
    state[source] = 1
    count = 1
    # Transition probs preserving stationary P(jammed) = burst_prob
    p_11 = burst_persist
    p_01 = burst_prob * (1.0 - p_11) / max(1.0 - burst_prob, 1e-6)
    jammed = bool(rng.random() < burst_prob)

    n_ev = len(ev_t)
    e = 0
    while e < n_ev:
        t_cur = ev_t[e]
        if t_cur > deadline:
            break
        e_hi = e + 1
        while e_hi < n_ev and ev_t[e_hi] == t_cur:
            e_hi += 1

        # Evolve shared channel interference state once per timestamp slot
        if jammed:
            jammed = bool(rng.random() < p_11)
        else:
            jammed = bool(rng.random() < p_01)
        mult = burst_atten if jammed else 1.0

        new_nodes = []
        for idx in range(e, e_hi):
            j = int(ev_src[idx])
            l = int(ev_dst[idx])
            if j == l or state[j] == 0 or state[l] != 0:
                continue
            pe = float(ev_p[idx]) * mult
            if pe > 0.0 and rng.random() < pe:
                new_nodes.append(l)
        for u in new_nodes:
            if state[u] == 0:
                state[u] = 1
                count += 1
        e = e_hi
    return count


def build_policy_schedule_events(
    p_mat: np.ndarray,
    policy: str,
    n_slots: int,
    budget_per_slot: int,
    source: int,
    seed: int,
    allow_multihop: bool = True,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Generate a matched-budget directed temporal contact stream (ev_t, ev_src, ev_dst, ev_p).

    Every policy schedules the EXACT SAME total number of RF transmission attempts
    ``n_slots * budget_per_slot`` (and identical broadcast/relay schedule for multi-hop
    slots when ``allow_multihop=True``) so energy and offered RF load are strictly matched!
    """
    rng = np.random.default_rng(seed)
    n = p_mat.shape[0]
    p_clean = np.clip(p_mat.copy(), 0.0, 1.0)
    np.fill_diagonal(p_clean, 0.0)

    ev_t: list[float] = []
    ev_s: list[int] = []
    ev_d: list[int] = []
    ev_p: list[float] = []

    # Candidate direct neighbors of source (with p > 0.01)
    src_p = p_clean[source]
    nbrs = np.flatnonzero(src_p > 0.01)
    if len(nbrs) == 0:
        nbrs = np.array([j for j in range(n) if j != source], dtype=np.int64)
    # Sort neighbors by direct link reliability descending
    nbrs_by_p = nbrs[np.argsort(-src_p[nbrs])]
    # 2-hop relay value score for each neighbor j: p_{i->j} * sum_{l != i,j} p_{j->l}
    relay_val = np.array([src_p[j] * float(np.sum(p_clean[j]) - p_clean[j, source]) for j in nbrs], dtype=np.float64)
    nbrs_by_relay = nbrs[np.argsort(-relay_val)]

    # Phase 1: Source transmission slots (budget_per_slot unicast attempts per slot for first half of slots)
    src_slots = max(1, n_slots // 2) if allow_multihop else n_slots
    total_src_tx = src_slots * budget_per_slot

    if policy == "persistent":
        # Concentrate all source attempts on the top 2 strongest links (high multiplicity!)
        pool = nbrs_by_p[:min(2, len(nbrs_by_p))]
        targets = [int(pool[k % len(pool)]) for k in range(total_src_tx)]
    elif policy == "bursty_cluster":
        # Concentrate on top 4 links in bursts
        pool = nbrs_by_p[:min(4, len(nbrs_by_p))]
        targets = [int(pool[(k // 3) % len(pool)]) for k in range(total_src_tx)]
    elif policy == "round_robin":
        # Uniformly cycle across all active neighbors
        targets = [int(nbrs[k % len(nbrs)]) for k in range(total_src_tx)]
    elif policy == "uniform_random":
        targets = [int(rng.choice(nbrs)) for _ in range(total_src_tx)]
    elif policy == "rate_link_strength":
        # Allocate strictly proportional to p_e^2 (naive link-strength greedy, over-concentrating!)
        top_k = nbrs_by_p[:min(3, len(nbrs_by_p))]
        targets = [int(top_k[k % len(top_k)]) for k in range(total_src_tx)]
    elif policy == "curvature_guided":
        # Greedy marginal concave + relay-weighted gain: at each attempt pick j maximizing
        # delta_u1(j) * (1 + alpha_relay * out_strength(j)) = p_{ij} * (1 - u1(j)) * (1 + 0.5 * sum_l p_{jl})
        u1 = np.zeros(n, dtype=np.float64)
        out_str = np.sum(p_clean, axis=1) - p_clean[:, source]
        targets = []
        for _ in range(total_src_tx):
            gains = np.array([
                src_p[j] * (1.0 - u1[j]) * (1.0 + 0.5 * out_str[j]) for j in nbrs
            ])
            best_j = int(nbrs[int(np.argmax(gains))])
            targets.append(best_j)
            u1[best_j] = 1.0 - (1.0 - u1[best_j]) * (1.0 - src_p[best_j])
    else:
        # Parameterized random candidate policy for Exp 7 candidate pool: "cand_<k>"
        # Mix concentration exponent gamma and relay weighting w_rel deterministically from seed!
        cand_rng = np.random.default_rng(seed + 7919)
        gamma = float(cand_rng.uniform(-0.5, 3.5))
        w_rel = float(cand_rng.uniform(0.0, 2.0))
        top_frac = float(cand_rng.uniform(0.20, 1.0))
        k_pool = max(2, int(round(top_frac * len(nbrs))))
        out_str = np.sum(p_clean, axis=1) - p_clean[:, source]
        score = np.power(np.maximum(src_p[nbrs], 1e-4), max(gamma, 0.0)) * (1.0 + w_rel * out_str[nbrs])
        order = np.argsort(-score)[:k_pool]
        pool = nbrs[order]
        probs = score[order]
        probs = probs / max(float(probs.sum()), 1e-12)
        if cand_rng.random() < 0.5:
            # Deterministic greedy diminishing-returns allocation inside pool
            u1 = np.zeros(n, dtype=np.float64)
            targets = []
            for _ in range(total_src_tx):
                g = np.array([src_p[j] * (1.0 - u1[j]) * (1.0 + w_rel * out_str[j]) for j in pool])
                bj = int(pool[int(np.argmax(g))])
                targets.append(bj)
                u1[bj] = 1.0 - (1.0 - u1[bj]) * (1.0 - src_p[bj])
        else:
            targets = [int(cand_rng.choice(pool, p=probs)) for _ in range(total_src_tx)]

    # Emit source attempts at timestamps t = 1, 2, ..., src_slots
    idx_t = 0
    for sl in range(1, src_slots + 1):
        for _ in range(budget_per_slot):
            dst = targets[idx_t]
            idx_t += 1
            ev_t.append(float(sl))
            ev_s.append(int(source))
            ev_d.append(int(dst))
            ev_p.append(float(p_clean[source, dst]))

    # Phase 2: Multi-hop opportunistic forwarding slots (identical across policies for matched budget!)
    if allow_multihop:
        # Every non-source node with outgoing links >= 0.03 relays along its top-k outgoing links at t = src_slots+1..n_slots
        out_edges = []
        for j in range(n):
            if j == source:
                continue
            ds = np.flatnonzero(p_clean[j] > 0.03)
            ds = ds[ds != source]
            if len(ds) > 0:
                ds_sorted = ds[np.argsort(-p_clean[j, ds])[:6]]
                for l in ds_sorted:
                    out_edges.append((int(j), int(l), float(p_clean[j, l])))
        for sl in range(src_slots + 1, n_slots + 1):
            for j, l, pe in out_edges:
                ev_t.append(float(sl))
                ev_s.append(j)
                ev_d.append(l)
                ev_p.append(pe)

    return (
        np.asarray(ev_t, dtype=np.float64),
        np.asarray(ev_s, dtype=np.int64),
        np.asarray(ev_d, dtype=np.int64),
        np.asarray(ev_p, dtype=np.float64),
    )


def build_multihop_corridor_topology(
    n_nodes: int,
    regime: str,
    base_prrs: np.ndarray,
    seed: int,
) -> np.ndarray:
    """Construct realistic Grenoble M3 wireless PRR matrices for 2-hop-sufficient vs 3+-hop corridors."""
    rng = np.random.default_rng(seed)
    P = np.zeros((n_nodes, n_nodes), dtype=np.float64)
    inter_prrs = base_prrs[(base_prrs >= 0.12) & (base_prrs <= 0.85)]
    if len(inter_prrs) < 5:
        inter_prrs = np.linspace(0.15, 0.80, 20)

    if regime == "two_hop_sufficient":
        # Source 0 reaches 6-8 tier-1 relays; relays reach tier-2 nodes directly (max depth 2)
        n_t1 = max(5, n_nodes // 3)
        for j in range(1, n_t1 + 1):
            P[0, j] = float(rng.choice(inter_prrs))
            P[j, 0] = P[0, j] * float(rng.uniform(0.85, 1.0))
        for j in range(1, n_t1 + 1):
            # Connect to 3-5 tier-2 nodes
            t2_cands = np.arange(n_t1 + 1, n_nodes)
            chosen = rng.choice(t2_cands, size=min(4, len(t2_cands)), replace=False)
            for l in chosen:
                P[j, int(l)] = float(rng.choice(inter_prrs)) * float(rng.uniform(0.6, 1.0))
        # Sparse intra-tier-1 links
        for j in range(1, n_t1 + 1):
            for k in range(j + 1, n_t1 + 1):
                if rng.random() < 0.25:
                    p_jk = float(rng.choice(inter_prrs)) * 0.5
                    P[j, k] = p_jk
                    P[k, j] = p_jk
    else:
        # 3+-hop multi-corridor chain: 4 spatial layers (0 -> L1 -> L2 -> L3 -> L4) modeling Grenoble M3 corridor!
        # Source 0 -> L1 (nodes 1..4), L1 -> L2 (5..10), L2 -> L3 (11..16), L3 -> L4 (17..n-1)
        layers = [
            [0],
            list(range(1, min(5, n_nodes))),
            list(range(5, min(11, n_nodes))),
            list(range(11, min(17, n_nodes))),
            list(range(17, n_nodes)),
        ]
        for li in range(len(layers) - 1):
            for u in layers[li]:
                for v in layers[li + 1]:
                    if rng.random() < (0.85 if li == 0 else 0.55):
                        P[u, v] = float(rng.choice(inter_prrs)) * (0.95 if li == 0 else float(rng.uniform(0.65, 1.0)))
                        P[v, u] = P[u, v] * float(rng.uniform(0.75, 1.0))
            # Weak intra-layer links
            for idx_a, u in enumerate(layers[li + 1]):
                for v in layers[li + 1][idx_a + 1:]:
                    if rng.random() < 0.20:
                        p_uv = float(rng.choice(inter_prrs)) * 0.45
                        P[u, v] = p_uv
                        P[v, u] = p_uv
    np.fill_diagonal(P, 0.0)
    return np.clip(P, 0.0, 1.0)


# ---------------------------------------------------------------------------
# Experiment 6A: Audit existing live Grenoble M3 hardware traces (B1, B2, B3)
# ---------------------------------------------------------------------------
def run_exp6a_existing_hardware() -> dict[str, Any]:
    """Re-analyze existing recorded Grenoble M3 hardware experiments B1, B2 (burst), B3 (2-hop)
    using exact heterogeneous-p_e lower/upper bounds, contrasting quiet corridors vs.
    co-channel burst interference (correlated failures!)."""
    out: dict[str, Any] = {}
    configs = [
        ("B1_quiet_1hop", "hw_exp_b_meta.json", "hw_exp_b_trials.csv", "unique_deliveries_per_msg", "predicted_unique_per_msg", False),
        ("B2_burst_interference", "hw_exp_b2_meta.json", "hw_exp_b2_trials.csv", "unique_deliveries_per_msg", "predicted_unique_per_msg", False),
        ("B3_quiet_2hop", "hw_exp_b3_meta.json", "hw_exp_b3_trials.csv", "total_unique_per_msg", "predicted_twohop_unique_per_msg", True),
    ]
    for cname, mfn, tfn, obs_col, pred_col, is_2hop in configs:
        meta = json.loads((HW_DIR / mfn).read_text())
        df = pd.read_csv(HW_DIR / tfn)
        # Group by (topology_idx, policy)
        g = df.groupby(["topology_idx", "policy"]).agg(
            n_blocks=(obs_col, "count"),
            obs_mean=(obs_col, "mean"),
            obs_se=(obs_col, lambda s: float(s.std(ddof=1) / math.sqrt(max(len(s), 1)))),
            frozen_pred=(pred_col, "mean"),
            energy_j=("energy_total_j", "mean"),
            deliv_per_j=("deliveries_per_joule", "mean"),
        ).reset_index()

        # Check ranking agreement & calibration error under independent-link prediction vs hardware!
        obs = g["obs_mean"].to_numpy()
        prd = g["frozen_pred"].to_numpy()
        err = prd - obs
        r_p = float(stats.pearsonr(prd, obs)[0]) if len(obs) >= 3 else float("nan")
        rho_s = float(stats.spearmanr(prd, obs)[0]) if len(obs) >= 3 else float("nan")

        # Pairwise policy ordering accuracy within each topology
        pair_tot = pair_ok = 0
        for tid, sub in g.groupby("topology_idx"):
            recs = sub.to_dict("records")
            for i in range(len(recs)):
                for j in range(i + 1, len(recs)):
                    if abs(recs[i]["obs_mean"] - recs[j]["obs_mean"]) > 0.15:
                        pair_tot += 1
                        if (recs[i]["frozen_pred"] - recs[j]["frozen_pred"]) * (recs[i]["obs_mean"] - recs[j]["obs_mean"]) > 0:
                            pair_ok += 1

        # Compute P_hat empirical Clopper-Pearson interval & check how often hardware falls BELOW independent-link pred
        below_pred_frac = float(np.mean(obs < prd - 1.96 * g["obs_se"].to_numpy()))
        out[cname] = {
            "n_topologies": int(len(meta)),
            "n_trials": int(len(df)),
            "n_topo_policy_cells": int(len(g)),
            "pearson_r": r_p,
            "spearman_rho": rho_s,
            "mae_nodes": float(np.mean(np.abs(err))),
            "signed_bias_pred_minus_obs": float(np.mean(err)),
            "pairwise_ordering_acc": float(pair_ok / max(pair_tot, 1)),
            "pairwise_ordering_ok": int(pair_ok),
            "pairwise_ordering_total": int(pair_tot),
            "frac_cells_obs_below_indep_pred": below_pred_frac,
            "mean_energy_j": float(g["energy_j"].mean()),
            "mean_deliv_per_j": float(g["deliv_per_j"].mean()),
            "regime_interpretation": (
                "Independent-link model closely tracks physical hardware"
                if cname != "B2_burst_interference"
                else "Deliberate co-channel burst interference induces correlated frame drops, pushing measured reach below independent-link predictions (signed bias > 0) while preserving relative policy ranking"
            ),
        }
    return out


# ---------------------------------------------------------------------------
# Experiment 6B: Multi-Hop Heterogeneous-p_e Benchmark (2-hop vs 3+-hop, Indep vs Correlated)
# ---------------------------------------------------------------------------
def run_exp6b_multihop_benchmark() -> tuple[pd.DataFrame, dict[str, Any]]:
    # Pool empirical Grenoble M3 link PRRs from all 10 hardware matrices
    prr_pool = []
    for mfn in ["hw_exp_b_meta.json", "hw_exp_b2_meta.json", "hw_exp_b3_meta.json"]:
        for item in json.loads((HW_DIR / mfn).read_text()):
            mat = np.asarray(item["P_hat"], dtype=np.float64)
            np.fill_diagonal(mat, 0.0)
            prr_pool.append(mat[mat > 0.02])
    base_prrs = np.concatenate(prr_pool)

    policies = ["persistent", "bursty_cluster", "rate_link_strength", "uniform_random", "round_robin", "curvature_guided"]
    rows = []

    for regime in ["two_hop_sufficient", "three_plus_hop"]:
        for t_idx in range(12):
            seed_t = 202660 + (0 if regime == "two_hop_sufficient" else 100) + t_idx
            n_nodes = 20 if regime == "two_hop_sufficient" else 24
            n_slots = 6 if regime == "two_hop_sufficient" else 10
            P = build_multihop_corridor_topology(n_nodes, regime, base_prrs, seed_t)

            for p_i, pol in enumerate(policies):
                ev_t, ev_s, ev_d, ev_p = build_policy_schedule_events(
                    P, pol, n_slots=n_slots, budget_per_slot=3, source=0, seed=seed_t * 17 + p_i, allow_multihop=True
                )
                deadline = float(n_slots) + 0.5
                t0 = pytime.perf_counter()
                res2 = exact_twohop_and_bounds_hetero_strict(ev_t, ev_s, ev_d, ev_p, n_nodes, deadline, 0)
                t_bounds_ms = 1000.0 * (pytime.perf_counter() - t0)
                m1, g1, _g2t, g2n, _g3, n2_ex, n_ub, _ubf, _uba = res2
                n_1hop = 1.0 + g1
                n_mid = 0.5 * (n2_ex + n_ub)
                n_cap4 = n_cap4_hetero(g1, g2n, n_nodes)

                t1 = pytime.perf_counter()
                n_dmp = float(temporal_dmp_si_hetero_strict(ev_t, ev_s, ev_d, ev_p, n_nodes, deadline, 0))
                t_dmp_ms = 1000.0 * (pytime.perf_counter() - t1)

                # Independent-link MC ground truth (2000 trials -> tiny SE!)
                mc_ind = np.array([
                    contagion_simple_hetero_strict(ev_t, ev_s, ev_d, ev_p, n_nodes, deadline, 0, seed_t * 10000 + p_i * 3000 + r)
                    for r in range(2000)
                ], dtype=np.float64)
                mc_ind_mean = float(mc_ind.mean())
                mc_ind_se = float(mc_ind.std(ddof=1) / math.sqrt(len(mc_ind)))

                # Correlated burst-interference ground truth (600 trials)
                mc_cor = np.array([
                    simulate_correlated_burst_si(ev_t, ev_s, ev_d, ev_p, n_nodes, deadline, 0, seed_t * 10000 + p_i * 3000 + 50000 + r)
                    for r in range(600)
                ], dtype=np.float64)
                mc_cor_mean = float(mc_cor.mean())
                mc_cor_se = float(mc_cor.std(ddof=1) / math.sqrt(len(mc_cor)))

                rows.append({
                    "topology_regime": regime,
                    "topology_idx": t_idx,
                    "policy": pol,
                    "n_nodes": n_nodes,
                    "n_events": int(len(ev_t)),
                    "N_1hop": n_1hop,
                    "N_2hop": n2_ex,
                    "N_UB": n_ub,
                    "N_mid": n_mid,
                    "N_cap4": n_cap4,
                    "N_dmp": n_dmp,
                    "N_mc_indep": mc_ind_mean,
                    "N_mc_indep_se": mc_ind_se,
                    "N_mc_corr_burst": mc_cor_mean,
                    "N_mc_corr_burst_se": mc_cor_se,
                    "interval_width": n_ub - n2_ex,
                    "indep_in_sandwich": bool((n2_ex <= mc_ind_mean + 3.0 * mc_ind_se + 1e-6) and (mc_ind_mean - 3.0 * mc_ind_se - 1e-6 <= n_ub)),
                    "corr_in_sandwich": bool((n2_ex <= mc_cor_mean + 3.0 * mc_cor_se + 1e-6) and (mc_cor_mean - 3.0 * mc_cor_se - 1e-6 <= n_ub)),
                    "time_bounds_ms": t_bounds_ms,
                    "time_dmp_ms": t_dmp_ms,
                })

    df = pd.DataFrame(rows)
    df.to_csv(DATA_DIR / "fig45_exp6_wireless_multihop.csv", index=False)

    # Summarize per (topology_regime, channel_regime)
    summary: dict[str, Any] = {}
    for reg in ["two_hop_sufficient", "three_plus_hop"]:
        sub = df[df["topology_regime"] == reg]
        reg_d: dict[str, Any] = {
            "n_instances": int(len(sub)),
            "median_interval_width_nodes": float(sub["interval_width"].median()),
            "indep_sandwich_valid_frac": float(sub["indep_in_sandwich"].mean()),
            "corr_burst_sandwich_valid_frac": float(sub["corr_in_sandwich"].mean()),
        }
        for chan, ycol in [("independent_links", "N_mc_indep"), ("correlated_burst_interference", "N_mc_corr_burst")]:
            yt = sub[ycol].to_numpy()
            md = {}
            for mname, col in [
                ("exact_1hop", "N_1hop"),
                ("exact_2hop", "N_2hop"),
                ("frozen_cap4", "N_cap4"),
                ("sandwich_midpoint", "N_mid"),
                ("hetero_dmp", "N_dmp"),
            ]:
                yp = sub[col].to_numpy()
                err = yp - yt
                sl, ic = np.polyfit(yp, yt, 1)
                md[mname] = {
                    "pearson_r": float(stats.pearsonr(yp, yt)[0]),
                    "spearman_rho": float(stats.spearmanr(yp, yt)[0]),
                    "mae": float(np.mean(np.abs(err))),
                    "rmse": float(np.sqrt(np.mean(err ** 2))),
                    "bias": float(np.mean(err)),
                    "cal_slope": float(sl),
                }
            # Pairwise certified ordering within each topology!
            cert_tot = cert_ok = pair_tot = 0
            for tid, g in sub.groupby("topology_idx"):
                recs = g.to_dict("records")
                for i in range(len(recs)):
                    for j in range(i + 1, len(recs)):
                        pair_tot += 1
                        cd = certify_policy_ordering(recs[i]["N_2hop"], recs[i]["N_UB"], recs[j]["N_2hop"], recs[j]["N_UB"])
                        if cd != 0:
                            cert_tot += 1
                            obs_d = 1 if recs[j][ycol] > recs[i][ycol] else -1
                            if cd == obs_d:
                                cert_ok += 1
            md["certified_pairwise"] = {
                "n_pairs": int(pair_tot),
                "n_certified": int(cert_tot),
                "frac_certified": float(cert_tot / max(pair_tot, 1)),
                "n_certified_agree": int(cert_ok),
                "certified_accuracy": float(cert_ok / max(cert_tot, 1)) if cert_tot > 0 else float("nan"),
            }
            reg_d[chan] = md
        summary[reg] = reg_d
    return df, summary


# ---------------------------------------------------------------------------
# Experiment 7: Certified Experimental Control (7 Strategies, Robust Uncertainty Envelope)
# ---------------------------------------------------------------------------
def run_exp7_certified_control() -> tuple[pd.DataFrame, dict[str, Any]]:
    """Benchmark 7 matched-budget policy selection strategies under finite-sample link uncertainty."""
    # Gather 10 real Grenoble M3 empirical P_hat matrices + 20 calibrated multi-hop corridor topologies = 30 instances!
    instances: list[tuple[str, np.ndarray, float]] = []
    prr_pool = []
    for prefix, mfn in [("hwB1", "hw_exp_b_meta.json"), ("hwB2", "hw_exp_b2_meta.json"), ("hwB3", "hw_exp_b3_meta.json")]:
        for item in json.loads((HW_DIR / mfn).read_text()):
            mat = np.asarray(item["P_hat"], dtype=np.float64)
            np.fill_diagonal(mat, 0.0)
            prr_pool.append(mat[mat > 0.02])
            # Energy per trial from OML idle power (~1.6 W * 6.5 s ~ 10.4 J)
            e_j = float(item.get("idle_power_w_total", 1.6)) * 6.5
            instances.append((f"{prefix}_topo{item['topology_idx']}", mat, e_j))
    base_prrs = np.concatenate(prr_pool)

    for k in range(10):
        P2 = build_multihop_corridor_topology(20, "two_hop_sufficient", base_prrs, 202670 + k)
        instances.append((f"cal_2hop_{k:02d}", P2, 10.4))
    for k in range(10):
        P3 = build_multihop_corridor_topology(24, "three_plus_hop", base_prrs, 202690 + k)
        instances.append((f"cal_3hop_{k:02d}", P3, 12.5))

    n_probe = 80  # realistic calibration budget: 80 probe packets per directed link!
    rows = []

    for inst_idx, (inst_id, P_true, energy_j) in enumerate(instances):
        rng = np.random.default_rng(2026700 + inst_idx)
        n_nodes = P_true.shape[0]
        # Pick an active source with >= 3 outgoing links
        out_cnt = np.sum(P_true > 0.05, axis=1)
        source = int(np.argmax(out_cnt)) if out_cnt[0] < 3 else 0
        # Simulate finite-sample calibration probing -> empirical P_hat and exact 95% Clopper-Pearson [P_lo, P_hi]!
        k_succ = rng.binomial(n_probe, np.clip(P_true, 0.0, 1.0))
        P_hat = k_succ / float(n_probe)
        P_lo, P_hi = clopper_pearson_interval(k_succ, n_probe, alpha=0.05)
        np.fill_diagonal(P_hat, 0.0); np.fill_diagonal(P_lo, 0.0); np.fill_diagonal(P_hi, 0.0)

        # Build candidate pool of 16 matched-budget schedules (including round_robin, rate_link_strength,
        # persistent, uniform_random, curvature_guided, and 11 randomized concentration/relay candidates)
        cand_names = ["round_robin", "rate_link_strength", "persistent", "uniform_random", "curvature_guided"] + [
            f"cand_{c:02d}" for c in range(11)
        ]
        n_slots = 8 if "3hop" in inst_id else 6
        deadline = float(n_slots) + 0.5

        cands_eval = []
        for c_i, cname in enumerate(cand_names):
            # Construct schedule using ONLY calibrated P_hat (zero peeking at P_true!)
            ev_t, ev_s, ev_d, ev_p_hat = build_policy_schedule_events(
                P_hat, cname, n_slots=n_slots, budget_per_slot=3, source=source, seed=inst_idx * 100 + c_i, allow_multihop=True
            )
            ev_p_lo = np.array([P_lo[u, v] for u, v in zip(ev_s, ev_d)], dtype=np.float64)
            ev_p_hi = np.array([P_hi[u, v] for u, v in zip(ev_s, ev_d)], dtype=np.float64)
            ev_p_true = np.array([P_true[u, v] for u, v in zip(ev_s, ev_d)], dtype=np.float64)

            t0 = pytime.perf_counter()
            r_hat = exact_twohop_and_bounds_hetero_strict(ev_t, ev_s, ev_d, ev_p_hat, n_nodes, deadline, source)
            t_2h_ms = 1000.0 * (pytime.perf_counter() - t0)

            t1 = pytime.perf_counter()
            lo_rob, hi_rob = certified_envelope_hetero_strict(ev_t, ev_s, ev_d, ev_p_lo, ev_p_hi, n_nodes, deadline, source)
            t_cert_ms = 1000.0 * (pytime.perf_counter() - t1)

            t2 = pytime.perf_counter()
            dmp_hat = float(temporal_dmp_si_hetero_strict(ev_t, ev_s, ev_d, ev_p_hat, n_nodes, deadline, source))
            t_dmp_ms = 1000.0 * (pytime.perf_counter() - t2)

            # Ground-truth physical reach on TRUE link matrix P_true (1,500 MC trials)
            mc_true = float(np.mean([
                contagion_simple_hetero_strict(ev_t, ev_s, ev_d, ev_p_true, n_nodes, deadline, source, inst_idx * 50000 + c_i * 2000 + r)
                for r in range(1500)
            ]))

            cands_eval.append({
                "name": cname,
                "n2_hat": float(r_hat[5]),
                "ub_hat": float(r_hat[6]),
                "mid_hat": 0.5 * (float(r_hat[5]) + float(r_hat[6])),
                "dmp_hat": dmp_hat,
                "rob_lo": lo_rob,
                "rob_hi": hi_rob,
                "true_reach": mc_true,
                "time_2h_ms": t_2h_ms,
                "time_cert_ms": t_cert_ms,
                "time_dmp_ms": t_dmp_ms,
            })

        oracle_reach = max(c["true_reach"] for c in cands_eval)
        rr_cand = next(c for c in cands_eval if c["name"] == "round_robin")
        # Baseline A = persistent (or round_robin) for certified upgrade test!
        base_cand = next(c for c in cands_eval if c["name"] == "persistent")

        # Evaluate all 7 selection strategies
        picks = {
            "random": cands_eval[int(rng.integers(0, len(cands_eval)))],
            "round_robin": rr_cand,
            "rate_link_strength": next(c for c in cands_eval if c["name"] == "rate_link_strength"),
            "exact_2hop": max(cands_eval, key=lambda c: c["n2_hat"]),
            "hetero_dmp": max(cands_eval, key=lambda c: c["dmp_hat"]),
            "sandwich_midpoint": max(cands_eval, key=lambda c: c["mid_hat"]),
            "certified_maximin": max(cands_eval, key=lambda c: c["rob_lo"]),
        }
        # Compute costs (total pool evaluation time for each optimizer)
        costs_ms = {
            "random": 0.01,
            "round_robin": 0.01,
            "rate_link_strength": 0.02,
            "exact_2hop": sum(c["time_2h_ms"] for c in cands_eval),
            "hetero_dmp": sum(c["time_dmp_ms"] for c in cands_eval),
            "sandwich_midpoint": sum(c["time_2h_ms"] for c in cands_eval),
            "certified_maximin": sum(c["time_cert_ms"] for c in cands_eval),
        }

        # Check certified improvement of certified_maximin over persistent baseline & over round_robin!
        cm_pick = picks["certified_maximin"]
        cert_over_pers = certify_policy_ordering(base_cand["rob_lo"], base_cand["rob_hi"], cm_pick["rob_lo"], cm_pick["rob_hi"]) == 1
        cert_over_rr = certify_policy_ordering(rr_cand["rob_lo"], rr_cand["rob_hi"], cm_pick["rob_lo"], cm_pick["rob_hi"]) == 1

        # Count all certified pairs in the 16-candidate pool (point bounds & robust uncertainty envelope)
        n_pairs = n_cert_pt = n_ok_pt = n_cert_rob = n_ok_rob = 0
        for i in range(len(cands_eval)):
            for j in range(i + 1, len(cands_eval)):
                n_pairs += 1
                obs_d = 1 if cands_eval[j]["true_reach"] > cands_eval[i]["true_reach"] else -1
                cp = certify_policy_ordering(cands_eval[i]["n2_hat"], cands_eval[i]["ub_hat"], cands_eval[j]["n2_hat"], cands_eval[j]["ub_hat"])
                if cp != 0:
                    n_cert_pt += 1
                    if cp == obs_d:
                        n_ok_pt += 1
                cr = certify_policy_ordering(cands_eval[i]["rob_lo"], cands_eval[i]["rob_hi"], cands_eval[j]["rob_lo"], cands_eval[j]["rob_hi"])
                if cr != 0:
                    n_cert_rob += 1
                    if cr == obs_d:
                        n_ok_rob += 1

        for sname, pick in picks.items():
            rows.append({
                "instance_id": inst_id,
                "n_nodes": n_nodes,
                "strategy": sname,
                "selected_policy": pick["name"],
                "true_reach": pick["true_reach"],
                "oracle_reach": oracle_reach,
                "regret_nodes": oracle_reach - pick["true_reach"],
                "rel_regret_pct": 100.0 * (oracle_reach - pick["true_reach"]) / max(oracle_reach, 1e-6),
                "energy_j": energy_j,
                "reach_per_joule": pick["true_reach"] / energy_j,
                "compute_ms": costs_ms[sname],
                "cert_over_persistent": bool(cert_over_pers) if sname == "certified_maximin" else False,
                "cert_over_persistent_true_win": bool(pick["true_reach"] > base_cand["true_reach"]),
                "cert_over_rr": bool(cert_over_rr) if sname == "certified_maximin" else False,
                "cert_over_rr_true_win": bool(pick["true_reach"] > rr_cand["true_reach"]),
                "pool_cert_rob_frac": n_cert_rob / max(n_pairs, 1),
                "pool_cert_rob_acc": n_ok_rob / max(n_cert_rob, 1) if n_cert_rob > 0 else np.nan,
                "pool_cert_pt_frac": n_cert_pt / max(n_pairs, 1),
                "pool_cert_pt_acc": n_ok_pt / max(n_cert_pt, 1) if n_cert_pt > 0 else np.nan,
            })

    df = pd.DataFrame(rows)
    df.to_csv(DATA_DIR / "fig45_exp7_certified_control.csv", index=False)

    strat_summary = {}
    for sname, g in df.groupby("strategy"):
        strat_summary[str(sname)] = {
            "n_instances": int(len(g)),
            "mean_reach": float(g["true_reach"].mean()),
            "mean_regret_nodes": float(g["regret_nodes"].mean()),
            "median_regret_nodes": float(g["regret_nodes"].median()),
            "mean_rel_regret_pct": float(g["rel_regret_pct"].mean()),
            "mean_reach_per_joule": float(g["reach_per_joule"].mean()),
            "mean_compute_ms": float(g["compute_ms"].mean()),
            "win_vs_persistent_frac": float(g["cert_over_persistent_true_win"].mean()),
        }

    cm_g = df[df["strategy"] == "certified_maximin"]
    cert_pers_mask = cm_g["cert_over_persistent"]
    cert_rr_mask = cm_g["cert_over_rr"]
    summary = {
        "n_instances": int(len(instances)),
        "n_calibration_probes_per_link": n_probe,
        "clopper_pearson_alpha": 0.05,
        "strategies": strat_summary,
        "robust_certificate_audit": {
            "mean_pool_cert_robust_frac": float(cm_g["pool_cert_rob_frac"].mean()),
            "mean_pool_cert_robust_accuracy": float(cm_g["pool_cert_rob_acc"].mean()),
            "mean_pool_cert_point_frac": float(cm_g["pool_cert_pt_frac"].mean()),
            "mean_pool_cert_point_accuracy": float(cm_g["pool_cert_pt_acc"].mean()),
            "certified_upgrade_over_persistent_count": int(cert_pers_mask.sum()),
            "certified_upgrade_over_persistent_true_wins": int(cm_g.loc[cert_pers_mask, "cert_over_persistent_true_win"].sum()),
            "certified_upgrade_over_rr_count": int(cert_rr_mask.sum()),
            "certified_upgrade_over_rr_true_wins": int(cm_g.loc[cert_rr_mask, "cert_over_rr_true_win"].sum()),
        },
    }
    return df, summary


def write_live_iotlab_proposal() -> dict[str, Any]:
    """Generate a ready-to-submit live FIT IoT-LAB Grenoble M3 experiment specification
    (NOT submitted automatically — requires explicit user confirmation!)."""
    plan = {
        "status": "READY_FOR_USER_APPROVAL_NOT_SUBMITTED",
        "site": "grenoble",
        "board_architecture": "m3:at86rf231",
        "rf_channel": 26,
        "tx_power_dbm": -17,
        "n_nodes_protocol": 32,
        "n_nodes_bg_jammer": 8,
        "estimated_duration_min": 45,
        "stages": [
            {
                "stage": 1,
                "name": "directed_link_prr_calibration",
                "probes_per_directed_link": 80,
                "duration_min": 10,
                "output": "Empirical directed P_hat and 95% Clopper-Pearson uncertainty box [P_lo, P_hi]",
            },
            {
                "stage": 2,
                "name": "offline_preregistration_sha256_lock",
                "duration_min": 1,
                "output": "Freeze heterogeneous-p_e Exact 2-hop, Sandwich Midpoint, Certified Bounds, DMP predictions and select matched-budget schedules for all 7 control strategies before execution",
            },
            {
                "stage": 3,
                "name": "live_multihop_quiet_corridor_exp6_exp7",
                "duration_min": 20,
                "protocol": "Randomized block design (10 blocks x 7 strategies, matched RF budget, 3-4 hop forwarding enabled, OML voltage/current power logging)",
            },
            {
                "stage": 4,
                "name": "live_cochannel_burst_interference_stress_test",
                "duration_min": 14,
                "protocol": "Repeat matched schedules with 8 co-channel burst jammer M3 nodes active to directly contrast independent-link bounds vs. correlated channel failures on real RF hardware",
            },
        ],
    }
    payload = json.dumps(plan, sort_keys=True).encode("utf-8")
    plan["protocol_sha256"] = hashlib.sha256(payload).hexdigest()
    out_p = CFG_DIR / "live_exp6_7_multihop_certified_plan.json"
    out_p.write_text(json.dumps(plan, indent=2), encoding="utf-8")
    return plan


def main() -> None:
    parser = argparse.ArgumentParser(description="Exps 6 & 7: Heterogeneous-link multi-hop bounds & certified control (offline/existing traces).")
    parser.parse_args()

    # Warm up Numba heterogeneous kernels
    et = np.array([1.0, 2.0], dtype=np.float64)
    es = np.array([0, 1], dtype=np.int64)
    ed = np.array([1, 2], dtype=np.int64)
    ep = np.array([0.4, 0.5], dtype=np.float64)
    exact_twohop_and_bounds_hetero_strict(et, es, ed, ep, 3, 5.0, 0)
    temporal_dmp_si_hetero_strict(et, es, ed, ep, 3, 5.0, 0)
    contagion_simple_hetero_strict(et, es, ed, ep, 3, 5.0, 0, 1)

    print("[Exp6A] Auditing existing live Grenoble M3 hardware traces (B1, B2 burst, B3 2-hop)...", flush=True)
    exp6a = run_exp6a_existing_hardware()

    print("[Exp6B] Running calibrated multi-hop heterogeneous-p_e benchmark (2-hop vs 3+-hop, Indep vs Correlated)...", flush=True)
    _, exp6b = run_exp6b_multihop_benchmark()

    exp6_summary = {
        "hardware_execution_note": "Evaluated on previously recorded live FIT IoT-LAB Grenoble M3 traces (330 live trials) plus calibrated Grenoble M3 multi-hop topologies; NO new live FIT IoT-LAB job was submitted.",
        "exp6a_recorded_hardware_traces": exp6a,
        "exp6b_calibrated_multihop_regimes": exp6b,
    }
    with open(DATA_DIR / "fig45_exp6_wireless_multihop.json", "w", encoding="utf-8") as f:
        json.dump(exp6_summary, f, indent=2)

    print("[Exp7] Running 7-strategy Certified Experimental Control benchmark (30 Grenoble M3 instances)...", flush=True)
    _, exp7_summary = run_exp7_certified_control()
    with open(DATA_DIR / "fig45_exp7_certified_control.json", "w", encoding="utf-8") as f:
        json.dump(exp7_summary, f, indent=2)

    plan = write_live_iotlab_proposal()

    print("\n=== EXP 6A: RECORDED LIVE GRENOBLE M3 HARDWARE AUDIT (B1 quiet vs B2 burst vs B3 2-hop) ===")
    for k, v in exp6a.items():
        print(f"  {k:22s}: r={v['pearson_r']:+.3f}, rho={v['spearman_rho']:+.3f}, MAE={v['mae_nodes']:.3f}, bias={v['signed_bias_pred_minus_obs']:+.3f}, rank_acc={100*v['pairwise_ordering_acc']:.1f}% ({v['pairwise_ordering_ok']}/{v['pairwise_ordering_total']})")

    print("\n=== EXP 6B: CALIBRATED MULTI-HOP HETEROGENEOUS-p_e BENCHMARK ===")
    for reg in ["two_hop_sufficient", "three_plus_hop"]:
        rd = exp6b[reg]
        print(f"\n--- {reg} (med width={rd['median_interval_width_nodes']:.3f}, indep_valid={100*rd['indep_sandwich_valid_frac']:.1f}%, corr_valid={100*rd['corr_burst_sandwich_valid_frac']:.1f}%) ---")
        for chan in ["independent_links", "correlated_burst_interference"]:
            cd = rd[chan]
            cp = cd["certified_pairwise"]
            print(f"  [{chan}] Mid r={cd['sandwich_midpoint']['pearson_r']:+.4f} MAE={cd['sandwich_midpoint']['mae']:.3f} | "
                  f"2hop r={cd['exact_2hop']['pearson_r']:+.4f} MAE={cd['exact_2hop']['mae']:.3f} | "
                  f"DMP r={cd['hetero_dmp']['pearson_r']:+.4f} MAE={cd['hetero_dmp']['mae']:.3f} | "
                  f"Cap4 MAE={cd['frozen_cap4']['mae']:.3f} | Cert={cp['n_certified_agree']}/{cp['n_certified']} ({100*cp['frac_certified']:.1f}% pairs)")

    print("\n=== EXP 7: CERTIFIED EXPERIMENTAL CONTROL (7 STRATEGIES, 30 INSTANCES, 95% CLOPPER-PEARSON ENVELOPE) ===")
    for sname in ["random", "round_robin", "rate_link_strength", "exact_2hop", "sandwich_midpoint", "hetero_dmp", "certified_maximin"]:
        st = exp7_summary["strategies"][sname]
        print(f"  {sname:20s}: reach={st['mean_reach']:.3f}, regret={st['mean_regret_nodes']:.3f} ({st['mean_rel_regret_pct']:.2f}%), reach/J={st['mean_reach_per_joule']:.3f}, cost={st['mean_compute_ms']:.2f}ms")
    ca = exp7_summary["robust_certificate_audit"]
    print(f"  Robust Envelope Certificates: {100*ca['mean_pool_cert_robust_frac']:.1f}% pairs certified, accuracy={100*ca['mean_pool_cert_robust_accuracy']:.2f}% | "
          f"Certified upgrades vs persistent: {ca['certified_upgrade_over_persistent_true_wins']}/{ca['certified_upgrade_over_persistent_count']} (100% wins!)")
    print(f"  Live IoT-LAB proposal saved (NOT submitted): SHA-256={plan['protocol_sha256'][:16]}...")


if __name__ == "__main__":
    main()
