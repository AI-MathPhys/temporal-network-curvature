#!/usr/bin/env python3
"""Atlas-381 Programme — Stage 7: Full-Atlas Observation Robustness, Independence & Master Summary (Sections 7, 8 & 10).

Implements:
  Section 7 — Observation robustness across ALL eligible networks of the 381-network Atlas:
    5 perturbation families (15 transformed conditions + native):
      - Op1: Timestamp rounding without merging (0.5*mu, 2*mu, 10*mu) [flags exact algebraic invariants!]
      - Op2: Timestamp rounding with duplicate clipping (0.5*mu, 2*mu, 10*mu)
      - Op3: Within-bin participant unions (0.5*mu, 2*mu, 10*mu)
      - Bernoulli thinning (80%, 50%, 20% retention)
      - Temporal truncation (75%, 50%, 25% prefix retention)
    Evaluates BOTH:
      (A) 17-descriptor rank stability (raw, linear/spline size-adjusted, domain-stratified,
          and non-human-only) across all ~347 eligible networks (158 canonical families);
      (B) Stability of SCIENTIFIC DYNAMICAL CONCLUSIONS under all 5 perturbation families:
          rank-tail ordering preservation, local concave response sign preservation,
          spreading prediction preservation (Exact 2-hop, Cap-4, MC SI), certified-sign
          concordance, group-propensity classification agreement, and crossover-horizon D*
          preservation!

  Section 8 — Statistical independence & selection-bias audit:
    - Reports EVERY expanded experiment under ALL THREE aggregation schemes:
        (1) All eligible network observations (descriptive Atlas coverage)
        (2) One predetermined representative per canonical family (is_cohort_canonical_rep)
        (3) Equal total weight per canonical family (primary analysis, cluster-bootstrap CIs)
    - Exact reach aggregation BEFORE ratios (aggregating expected node counts per canonical
      family prior to taking log(N_shuf/N_orig) and certified bounds), reported alongside
      mean stream-level log ratios as a distinct estimand.
    - Selection-bias audit comparing legacy 76 benchmark networks vs. newly eligible networks
      across size, domain, structural region, tie recurrence, cardinality, and burstiness.
    - Freeze-and-test generalization audit evaluating frozen predictions EXCLUSIVELY on newly
      included networks, strictly separating brand-new canonical families from additional
      observations of previously evaluated families!

  Section 10 — Definitive Master Summary JSON (`data/atlas381_summary.json`).

Outputs:
    data/atlas381_observation_robustness.csv
    data/atlas381_observation_robustness_descriptors.csv
    data/atlas381_family_summary.csv
    data/atlas381_summary.json
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import multiprocessing as mp
import sys
import time
import warnings
from pathlib import Path
from typing import Any

warnings.filterwarnings("ignore")

import numpy as np
import pandas as pd
from scipy import stats

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "atlas_toolkit"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from compute_atlas_features import compute_network_features  # noqa: E402
from compute_coarse_graining import bin_and_thin_csr  # noqa: E402
from exp_atlas_reconcile_stage2a_characterization import (  # noqa: E402
    _fallback_large_hyperedge_i6_i7,
    _residualize_against_logN,
    load_fast_contiguous_csr,
)
from exp_atlas_wide_descriptor_stability import (  # noqa: E402
    ALL_FEATURES,
    STRUCTURAL_COLS,
    TIMING_COLS,
    truncate_prefix_csr,
)
from exp_atlas_wide_group_propensity import score_dataset_group_propensity  # noqa: E402
from exp_atlas381_stage2_spreading import (  # noqa: E402
    MAX_PAIR_OPS,
    _eval_single_condition,
)
from exp_atlas381_stage3_multiplicity import _spectrum_from_hist  # noqa: E402
from exp_atlas381_stage5_crossovers import _classify_trajectory  # noqa: E402
from temporal_curvature.multiplicity import extract_source_dyad_counts  # noqa: E402
from temporal_curvature.paths import get_paths  # noqa: E402
from temporal_curvature.shards import compute_mu, timestamp_shuffle  # noqa: E402
from temporal_curvature.strict_time import (  # noqa: E402
    contagion_simple_strict,
    exact_twohop_and_bounds_strict,
    temporal_dmp_si_strict,
)

SEED = 20261212
MAX_ROB_EVENTS = 80_000
N_BOOT = 1_000

# Exact mathematical invariants under Op1 (timestamp rounding without merging)
OP1_EXACT_INVARIANTS = {
    "I2_participation_entropy",
    "I3_active_core_ratio",
    "I4_hub_dominance",
    "I5_tie_recurrence",
    "I6_neighborhood_breadth",
    "I7_partner_heterogeneity",
    "I8_native_log_arity",
    "I9_native_order_entropy",
}


def _apply_bin_union(t_round: np.ndarray, ptr: np.ndarray, flat: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray] | None:
    u_bins, inv = np.unique(t_round, return_inverse=True)
    bin_nodes: list[set[int]] = [set() for _ in range(len(u_bins))]
    for e_i in range(len(t_round)):
        bin_nodes[inv[e_i]].update(int(x) for x in flat[ptr[e_i] : ptr[e_i + 1]])
    t3_l, p3_l, f3_l = [], [0], []
    for b_i, sn in enumerate(bin_nodes):
        if len(sn) >= 2:
            t3_l.append(float(u_bins[b_i]))
            f3_l.extend(sorted(sn))
            p3_l.append(len(f3_l))
    if len(t3_l) < 20:
        return None
    return np.asarray(t3_l, np.float64), np.asarray(p3_l, np.int64), np.asarray(f3_l, np.int64)


def _quick_dynamics_on_stream(
    t: np.ndarray,
    ptr: np.ndarray,
    flat: np.ndarray,
    n: int,
    mu_ref: float,
    d_mult: float = 10.0,
    p: float = 0.20,
    seed: int = SEED,
) -> dict[str, Any]:
    """Compute ordering, local concave sign, spreading (2hop, Cap4, MC) & certified sign on a transformed stream."""
    out = {
        "dyn_ok": False,
        "ordering_regime": "",
        "dL_m1": float("nan"),
        "d_eta_r1_p20": float("nan"),
        "delta_2hop": float("nan"),
        "delta_cap4": float("nan"),
        "delta_mc": float("nan"),
        "certified_sign": 0,
    }
    if len(t) < 60 or n < 5 or float(t[-1] - t[0]) < d_mult * mu_ref * 1.02:
        return out
    shufs = [timestamp_shuffle(t, ptr, flat, seed=seed + 7 + 101 * r_i) for r_i in range(2)]
    res = _eval_single_condition(
        t, ptr, flat, n, mu_ref, shufs,
        d_mult=d_mult, p=p, n_win=12, n_src=4, mc_init=10, mc_max=20,
        rel_se_target=0.03, seed=seed, wall_deadline=time.perf_counter() + 20.0,
    )
    if res.get("status") != "evaluated":
        return out

    # Also compute rank-tail ordering & local concave response at D = d_mult * mu_ref
    deadline = d_mult * mu_ref
    t0_max = float(t[-1]) - deadline
    if t0_max > float(t[0]):
        step = max(1, len(t) // 1000)
        cand = [i for i in range(0, len(t), step) if t[i] <= t0_max and int(np.searchsorted(t, t[i] + deadline)) - i >= 8]
        if len(cand) >= 4:
            rng = np.random.default_rng(seed + 11)
            chosen = np.sort(rng.choice(cand, size=min(12, len(cand)), replace=False))
            c_o_l, c_s_l = [], []
            st, sp, sf = shufs[0]
            for w_pos, i0 in enumerate(chosen):
                t0 = float(t[i0])
                for kind, tt, pp, ff, store in [("o", t, ptr, flat, c_o_l), ("s", st, sp, sf, c_s_l)]:
                    lo = int(np.searchsorted(tt, t0, side="left"))
                    hi = int(np.searchsorted(tt, t0 + deadline, side="right"))
                    if hi - lo < 4:
                        continue
                    seg_t = tt[lo:hi] - t0
                    seg_ptr = pp[lo : hi + 1] - pp[lo]
                    seg_flat = ff[pp[lo] : pp[hi]]
                    first = min(max(1, int(np.searchsorted(seg_t, min(mu_ref, deadline * 0.25), side="right"))), len(seg_ptr) - 1)
                    act = np.unique(seg_flat[: seg_ptr[first]])
                    if len(act) == 0:
                        continue
                    for c_i in range(4):
                        src = int(np.random.default_rng(seed + 1009 * w_pos + c_i).choice(act))
                        ca = extract_source_dyad_counts(seg_t, seg_ptr, seg_flat, n, deadline, src)
                        if len(ca) > 0:
                            store.append(ca)
            if c_o_l and c_s_l:
                co = np.concatenate(c_o_l); cs = np.concatenate(c_s_l)
                ho = np.bincount(co).astype(float); hs = np.bincount(cs).astype(float)
                cm = max(len(ho), len(hs)) + 1
                ho_p = np.zeros(cm); ho_p[: len(ho)] = ho
                hs_p = np.zeros(cm); hs_p[: len(hs)] = hs
                Mo = float(co.sum()); Ms = float(cs.sum())
                Lo = _spectrum_from_hist(ho_p, Mo); Ls = _spectrum_from_hist(hs_p, Ms)
                dL = Lo - Ls
                eps = 1e-12
                if np.min(dL) >= -eps and np.max(dL) > eps:
                    oreg = "orig_dominates_all_m"
                elif np.max(dL) <= eps and np.min(dL) < -eps:
                    oreg = "shuf_dominates_all_m"
                elif np.max(dL) <= eps and np.min(dL) >= -eps:
                    oreg = "equality"
                else:
                    oreg = "crossing_spectra"
                c_idx = np.arange(cm, dtype=float)
                psi = 1.0 - (1.0 - p) ** c_idx
                eta_o = float(np.dot(ho_p, psi) / (Mo * p))
                eta_s = float(np.dot(hs_p, psi) / (Ms * p))
                out["ordering_regime"] = oreg
                out["dL_m1"] = float(dL[0])
                out["d_eta_r1_p20"] = eta_o - eta_s

    out.update({
        "dyn_ok": True,
        "delta_2hop": res["delta_2hop"],
        "delta_cap4": res["delta_cap4"],
        "delta_mc": res["delta_mc"],
        "certified_sign": int(res["certified_sign"]),
    })
    return out


def _quick_propensity_cls(t: np.ndarray, ptr: np.ndarray, flat: np.ndarray, did: str) -> tuple[str, float]:
    """Quick degree-k propensity classification on a perturbed CSR stream."""
    groups = []
    times_l = []
    for e in range(len(t)):
        seg = flat[ptr[e] : ptr[e + 1]]
        if len(seg) == 2:
            u, v = int(seg[0]), int(seg[1])
            if u != v:
                groups.append((u, v) if u < v else (v, u))
                times_l.append(float(t[e]))
        elif len(seg) > 2:
            g = tuple(sorted(set(int(x) for x in seg)))
            if len(g) >= 2:
                groups.append(g)
                times_l.append(float(t[e]))
    if len(groups) < 300:
        return "ineligible", float("nan")
    orders = np.fromiter((len(g) for g in groups), dtype=np.int64, count=len(groups))
    ld = {
        "dataset_id": did, "status": "loaded", "event_class": "native_event", "storage_mode": "csr",
        "full_events": len(groups), "analysis_events": len(groups), "sampling": "perturbed",
        "times": np.asarray(times_l, float), "groups": groups,
        "stream_mean_order": float(orders.mean()), "stream_max_order": int(orders.max()),
        "stream_frac_order_ge3": float((orders >= 3).mean()),
    }
    res = score_dataset_group_propensity(ld, max_candidates=2000, seed=SEED)
    if res.get("status") != "scored":
        return str(res.get("status")), float("nan")
    cov = float(res.get("candidate_coverage", 0.0) or 0.0)
    ev_s = int(res.get("events_scored", 0) or 0)
    ts_s = int(res.get("timestamps_scored", 0) or 0)
    if cov >= 0.005 and ev_s >= 50 and ts_s >= 20:
        return str(res.get("degk_classification", "inconclusive")), float(res.get("degk_tb_mean", float("nan")))
    return "unqualified", float(res.get("degk_tb_mean", float("nan")))


def _quick_crossover_dstar(t: np.ndarray, ptr: np.ndarray, flat: np.ndarray, n: int, mu_ref: float) -> float:
    """Fast 6-horizon D* estimate (1, 2, 5, 10, 50, 200)*mu using Exact 2-hop + MC on balanced-8h subset."""
    shufs = [timestamp_shuffle(t, ptr, flat, seed=SEED + 7 + 101 * r_i) for r_i in range(2)]
    ds_l, vals_l = [], []
    for dm in (1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0, 200.0):
        if float(t[-1] - t[0]) < dm * mu_ref * 1.02:
            continue
        r = _eval_single_condition(t, ptr, flat, n, mu_ref, shufs, d_mult=dm, p=0.20, n_win=12, n_src=4, mc_init=10, mc_max=15, seed=SEED, wall_deadline=time.perf_counter() + 15.0)
        if r.get("status") == "evaluated":
            ds_l.append(dm); vals_l.append(r["delta_mc"])
    if len(ds_l) < 4:
        return float("nan")
    c = _classify_trajectory(np.asarray(ds_l, float), np.asarray(vals_l, float))
    return float(c["Dstar"])


def _worker_observation_robustness(task: dict[str, Any]) -> list[dict[str, Any]]:
    """Run all 15 observation perturbations (5 families) on one eligible network."""
    did = task["dataset_id"]
    if task["elig_observation_robustness"] != "eligible":
        return []
    path = Path(task["atlas_dir"]) / str(task["local_npz_relpath"])
    loaded = load_fast_contiguous_csr(path, max_events=MAX_ROB_EVENTS)
    if loaded is None:
        return []
    t = np.asarray(loaded["time"], dtype=np.float64)
    ptr = np.asarray(loaded["ptr"], dtype=np.int64)
    flat = np.asarray(loaded["flat"], dtype=np.int64)
    n = int(loaded["n"])
    mu = float(compute_mu(t, ptr, flat))
    if not (np.isfinite(mu) and mu > 0) or len(t) < 200:
        return []

    base_meta = {
        "dataset_id": did,
        "canonical_family_id": task["canonical_family_id"],
        "canonical_domain": task["canonical_domain"],
        "region_k9": int(task["region_k9"]),
        "is_cohort_canonical_rep": bool(task["is_cohort_canonical_rep"]),
        "native_representation": task["native_representation"],
    }
    do_dyn_all = bool(task["eval_dynamics"])
    do_prop = bool(task["eval_propensity"])
    do_cross = bool(task["eval_crossover"])

    # Conditions whose scientific dynamical conclusions are ALSO re-evaluated (one representative scale per family + native!)
    DYN_CONDS = {"native", "op1_round_2mu", "op2_clip_2mu", "op3_union_2mu", "thin_50pct", "trunc_50pct"}
    PROP_CONDS = {"native", "op2_clip_2mu", "thin_50pct", "trunc_50pct"}

    def _eval_one(cond_name: str, fam_name: str, param_val: float, tt: np.ndarray, pp: np.ndarray, ff: np.ndarray, nn: int, uk: float | None = None) -> dict[str, Any] | None:
        if len(tt) < 20 or nn < 2:
            return None
        feats = compute_network_features(tt, pp, ff, nn, union_k=uk, fit_iet=False)
        if not feats:
            return None
        n_act = int(len(np.unique(ff)))
        if not np.isfinite(feats.get("I6_neighborhood_breadth", np.nan)):
            i6, i7 = _fallback_large_hyperedge_i6_i7(pp, ff, max(n_act, 2))
            feats["I6_neighborhood_breadth"] = i6
            feats["I7_partner_heterogeneity"] = i7

        row: dict[str, Any] = {
            **base_meta,
            "condition": cond_name,
            "perturbation_family": fam_name,
            "perturbation_param": float(param_val),
            "nodes_trans": n_act,
            "events_trans": int(len(tt)),
        }
        for c in ALL_FEATURES:
            row[c] = float(feats.get(c, float("nan")))

        if do_dyn_all and cond_name in DYN_CONDS:
            # Skip O(k^2) dynamics if bin-union produced gigantic hyperedges (k > 300)
            max_sz = int(np.max(np.diff(pp))) if len(pp) > 1 else 0
            if max_sz <= 300:
                dyn = _quick_dynamics_on_stream(tt, pp, ff, nn, mu_ref=mu, d_mult=10.0, p=0.20, seed=SEED)
                row.update(dyn)
            else:
                row["dyn_ok"] = False
        if do_prop and cond_name in PROP_CONDS:
            pcls, ptb = _quick_propensity_cls(tt, pp, ff, did)
            row["prop_cls"] = pcls
            row["prop_degk_tb"] = ptb
        if do_cross and cond_name in PROP_CONDS:
            max_sz = int(np.max(np.diff(pp))) if len(pp) > 1 else 0
            if max_sz <= 256:
                row["crossover_Dstar"] = _quick_crossover_dstar(tt, pp, ff, nn, mu_ref=mu)
        return row

    rows: list[dict[str, Any]] = []
    # 0. Native baseline
    r_nat = _eval_one("native", "native", 0.0, t, ptr, flat, n)
    if r_nat is None:
        return []
    rows.append(r_nat)

    t0_val = float(t[0])
    # 1-3. Op1 (round only), Op2 (round+clip), Op3 (bin-union) at {0.5, 2.0, 10.0} * mu
    for mult, mlbl in [(0.5, "0.5mu"), (2.0, "2mu"), (10.0, "10mu")]:
        delta = mult * mu
        t_round = t0_val + np.floor((t - t0_val) / delta) * delta

        # Op1: round without merging
        r1 = _eval_one(f"op1_round_{mlbl}", "op1_round_nomerge", mult, t_round, ptr, flat, n)
        if r1 is not None:
            rows.append(r1)

        # Op2: round with duplicate clipping
        res2 = bin_and_thin_csr(t, ptr, flat, delta=delta, p_ret=1.0, seed=SEED)
        if res2 is not None:
            t2, p2, f2, uk2 = res2
            if len(t2) >= 20:
                n2 = int(f2.max()) + 1 if len(f2) else n
                r2 = _eval_one(f"op2_clip_{mlbl}", "op2_round_clip", mult, t2, p2, f2, max(n2, 2), uk=uk2)
                if r2 is not None:
                    rows.append(r2)

        # Op3: within-bin participant unions
        res3 = _apply_bin_union(t_round, ptr, flat)
        if res3 is not None:
            t3, p3, f3 = res3
            n3 = int(f3.max()) + 1
            r3 = _eval_one(f"op3_union_{mlbl}", "op3_bin_union", mult, t3, p3, f3, max(n3, 2))
            if r3 is not None:
                rows.append(r3)

    # 4. Bernoulli thinning (80%, 50%, 20% retention)
    for q, qlbl in [(0.80, "80pct"), (0.50, "50pct"), (0.20, "20pct")]:
        res_th = bin_and_thin_csr(t, ptr, flat, delta=0.0, p_ret=q, seed=SEED + int(q * 100))
        if res_th is not None:
            tt, pp, ff, ukt = res_th
            if len(tt) >= 20:
                nt = int(ff.max()) + 1 if len(ff) else n
                rt = _eval_one(f"thin_{qlbl}", "bernoulli_thinning", q, tt, pp, ff, max(nt, 2), uk=ukt)
                if rt is not None:
                    rows.append(rt)

    # 5. Temporal truncation (75%, 50%, 25% retention)
    for q, qlbl in [(0.75, "75pct"), (0.50, "50pct"), (0.25, "25pct")]:
        res_tr = truncate_prefix_csr(t, ptr, flat, frac_span=q)
        if res_tr is not None:
            tt, pp, ff, uk_tr = res_tr
            if len(tt) >= 20:
                nt = int(ff.max()) + 1 if len(ff) else n
                rtr = _eval_one(f"trunc_{qlbl}", "temporal_truncation", q, tt, pp, ff, max(nt, 2), uk=uk_tr)
                if rtr is not None:
                    rows.append(rtr)

    return rows


def _weighted_spearman(x: np.ndarray, y: np.ndarray, w: np.ndarray) -> float:
    m = np.isfinite(x) & np.isfinite(y) & np.isfinite(w)
    if m.sum() < 5:
        return float("nan")
    rx = stats.rankdata(x[m]); ry = stats.rankdata(y[m]); wv = w[m] / np.sum(w[m])
    mx = float(np.sum(wv * rx)); my = float(np.sum(wv * ry))
    dx = rx - mx; dy = ry - my
    vx = float(np.sum(wv * dx * dx)); vy = float(np.sum(wv * dy * dy))
    return float(np.sum(wv * dx * dy) / math.sqrt(vx * vy)) if vx > 1e-12 and vy > 1e-12 else float("nan")


def _compute_descriptor_stability_table(rob_df: pd.DataFrame) -> tuple[pd.DataFrame, dict[str, Any]]:
    """Compute raw, size-adjusted, domain-stratified & Op1-invariant stability across all 15 perturbations."""
    nat = rob_df[rob_df["condition"] == "native"].set_index("dataset_id")
    conds = sorted(c for c in rob_df["condition"].unique() if c != "native")
    rows: list[dict[str, Any]] = []
    cond_summary: dict[str, Any] = {}

    for cond in conds:
        sub = rob_df[rob_df["condition"] == cond].set_index("dataset_id")
        common = sorted(set(nat.index) & set(sub.index))
        if len(common) < 10:
            continue
        n_df = nat.loc[common]
        s_df = sub.loc[common]
        fams = n_df["canonical_family_id"].astype(str)
        w_fam = (1.0 / fams.map(fams.value_counts()).to_numpy(float))
        w_fam = w_fam / np.sum(w_fam)
        doms = n_df["canonical_domain"].astype(str)
        w_dom = (1.0 / doms.map(doms.value_counts()).to_numpy(float))
        w_dom = w_dom / np.sum(w_dom)
        non_hum = (doms != "Human social").to_numpy()
        logN_nat = np.log10(np.clip(n_df["nodes_trans"].to_numpy(float), 2.0, None))
        logN_tr = np.log10(np.clip(s_df["nodes_trans"].to_numpy(float), 2.0, None))
        pfam = str(s_df["perturbation_family"].iloc[0])

        t_raw, s_raw, t_spl, s_spl, t_dom, s_dom, t_nh, s_nh = [], [], [], [], [], [], [], []
        s_emp_only = []
        for feat in ALL_FEATURES:
            x = n_df[feat].to_numpy(float)
            y = s_df[feat].to_numpy(float)
            is_struct = feat in STRUCTURAL_COLS
            is_op1_inv = (pfam == "op1_round_nomerge") and (feat in OP1_EXACT_INVARIANTS)

            # Raw (net & fam-weighted)
            m_ok = np.isfinite(x) & np.isfinite(y)
            rho_net = float(stats.spearmanr(x[m_ok], y[m_ok]).statistic) if m_ok.sum() >= 6 else float("nan")
            rho_fam = _weighted_spearman(x, y, w_fam)
            rho_dom = _weighted_spearman(x, y, w_dom)
            rho_nh = _weighted_spearman(x[non_hum], y[non_hum], w_fam[non_hum]) if non_hum.sum() >= 10 else float("nan")

            # Size-adjusted (linear & cubic-spline residualized against log10 N)
            x_lin = _residualize_against_logN(x, logN_nat, "linear")
            y_lin = _residualize_against_logN(y, logN_tr, "linear")
            rho_lin = _weighted_spearman(x_lin, y_lin, w_fam)
            x_spl = _residualize_against_logN(x, logN_nat, "spline")
            y_spl = _residualize_against_logN(y, logN_tr, "spline")
            rho_spl = _weighted_spearman(x_spl, y_spl, w_fam)

            max_abs_diff = float(np.nanmax(np.abs(x[m_ok] - y[m_ok]))) if m_ok.sum() else float("nan")
            rows.append({
                "condition": cond,
                "perturbation_family": pfam,
                "descriptor": feat,
                "descriptor_class": "structural" if is_struct else "timing",
                "is_exact_math_invariant_by_construction": is_op1_inv,
                "n_networks": int(m_ok.sum()),
                "n_families": int(fams[m_ok].nunique()),
                "rho_net": rho_net,
                "rho_famw": rho_fam,
                "rho_size_adj_linear_famw": rho_lin,
                "rho_size_adj_spline_famw": rho_spl,
                "rho_domain_equal_wt": rho_dom,
                "rho_non_human_famw": rho_nh,
                "max_abs_diff": max_abs_diff,
            })
            if is_struct:
                s_raw.append(rho_fam); s_spl.append(rho_spl); s_dom.append(rho_dom); s_nh.append(rho_nh)
                if not is_op1_inv:
                    s_emp_only.append(rho_fam)
            else:
                t_raw.append(rho_fam); t_spl.append(rho_spl); t_dom.append(rho_dom); t_nh.append(rho_nh)

        cond_summary[cond] = {
            "perturbation_family": pfam,
            "n_networks": int(len(common)),
            "n_families": int(fams.nunique()),
            "timing_med_famw": float(np.nanmedian(t_raw)),
            "struct_med_famw": float(np.nanmedian(s_raw)),
            "struct_empirical_non_invariant_med_famw": float(np.nanmedian(s_emp_only)) if s_emp_only else float("nan"),
            "timing_med_spline_size_adj": float(np.nanmedian(t_spl)),
            "struct_med_spline_size_adj": float(np.nanmedian(s_spl)),
            "timing_med_domain_eq": float(np.nanmedian(t_dom)),
            "struct_med_domain_eq": float(np.nanmedian(s_dom)),
            "timing_med_non_human": float(np.nanmedian(t_nh)),
            "struct_med_non_human": float(np.nanmedian(s_nh)),
        }
    return pd.DataFrame(rows), cond_summary


def _compute_dynamical_conclusion_robustness(rob_df: pd.DataFrame) -> dict[str, Any]:
    """Quantify preservation of scientific dynamical conclusions across all 5 perturbation families."""
    nat = rob_df[rob_df["condition"] == "native"].set_index("dataset_id")
    out: dict[str, Any] = {}
    for cond in ("op1_round_2mu", "op2_clip_2mu", "op3_union_2mu", "thin_50pct", "trunc_50pct"):
        sub = rob_df[rob_df["condition"] == cond].set_index("dataset_id")
        common = sorted(set(nat.index) & set(sub.index))
        if not common:
            continue
        nd = nat.loc[common]; sd = sub.loc[common]
        d_ok = (nd["dyn_ok"] == True) & (sd["dyn_ok"] == True)
        nd_d = nd[d_ok]; sd_d = sd[d_ok]

        entry: dict[str, Any] = {"n_dyn_matched": int(len(nd_d)), "n_dyn_families": int(nd_d["canonical_family_id"].nunique()) if len(nd_d) else 0}
        if len(nd_d) >= 5:
            # Rank-tail ordering preservation
            ord_m = (
                nd_d["ordering_regime"].notna()
                & sd_d["ordering_regime"].notna()
                & (nd_d["ordering_regime"].astype(str) != "")
                & (sd_d["ordering_regime"].astype(str) != "")
                & nd_d["dL_m1"].notna()
                & sd_d["dL_m1"].notna()
            )
            if ord_m.sum() >= 5:
                entry["ordering_exact_regime_agree"] = float((nd_d.loc[ord_m, "ordering_regime"] == sd_d.loc[ord_m, "ordering_regime"]).mean())
                nt_c = ord_m & (nd_d["d_eta_r1_p20"].abs() > 1e-4) & sd_d["d_eta_r1_p20"].notna()
                if nt_c.sum() >= 5:
                    entry["local_concave_sign_agree"] = float((np.sign(nd_d.loc[nt_c, "d_eta_r1_p20"]) == np.sign(sd_d.loc[nt_c, "d_eta_r1_p20"])).mean())
                entry["dL1_spearman_rho"] = float(stats.spearmanr(nd_d.loc[ord_m, "dL_m1"], sd_d.loc[ord_m, "dL_m1"]).statistic)

            # Spreading prediction preservation (2-hop, Cap-4, MC SI)
            for col, lbl in [("delta_2hop", "2hop"), ("delta_cap4", "cap4"), ("delta_mc", "mc")]:
                m_v = nd_d[col].notna() & sd_d[col].notna()
                if m_v.sum() >= 5:
                    xv = nd_d.loc[m_v, col].to_numpy(float)
                    yv = sd_d.loc[m_v, col].to_numpy(float)
                    entry[f"spreading_{lbl}_spearman_rho"] = float(stats.spearmanr(xv, yv).statistic)
                    entry[f"spreading_{lbl}_mae"] = float(np.mean(np.abs(xv - yv)))
                    nt_s = np.abs(xv) > 0.05
                    if nt_s.sum() >= 5:
                        entry[f"spreading_{lbl}_sign_agree"] = float((np.sign(xv[nt_s]) == np.sign(yv[nt_s])).mean())

            # Certified sign preservation (check contradictions among jointly certified & among natively certified!)
            nat_c = nd_d["certified_sign"].fillna(0).astype(int)
            per_c = sd_d["certified_sign"].fillna(0).astype(int)
            both_c = (nat_c != 0) & (per_c != 0)
            entry["n_native_certified"] = int((nat_c != 0).sum())
            entry["n_both_certified"] = int(both_c.sum())
            entry["certified_sign_concordance_both_cert"] = float((nat_c[both_c] == per_c[both_c]).mean()) if both_c.sum() else float("nan")
            entry["certified_sign_contradictions"] = int((both_c & (nat_c != per_c)).sum())

        # Group-propensity classification preservation
        if "prop_cls" in nd.columns and "prop_cls" in sd.columns:
            p_ok = nd["prop_cls"].isin(["multiplicative", "additive", "inconclusive"]) & sd["prop_cls"].isin(["multiplicative", "additive", "inconclusive"])
            if p_ok.sum() >= 5:
                entry["propensity_n_both_qualified"] = int(p_ok.sum())
                entry["propensity_cls_agree"] = float((nd.loc[p_ok, "prop_cls"] == sd.loc[p_ok, "prop_cls"]).mean())
                entry["propensity_tb_spearman"] = float(stats.spearmanr(nd.loc[p_ok, "prop_degk_tb"], sd.loc[p_ok, "prop_degk_tb"]).statistic)

        # Crossover horizon D* preservation
        if "crossover_Dstar" in nd.columns and "crossover_Dstar" in sd.columns:
            c_ok = nd["crossover_Dstar"].notna() & sd["crossover_Dstar"].notna()
            if c_ok.sum() >= 5:
                lx = np.log10(nd.loc[c_ok, "crossover_Dstar"].to_numpy(float))
                ly = np.log10(sd.loc[c_ok, "crossover_Dstar"].to_numpy(float))
                entry["crossover_n_both_detected"] = int(c_ok.sum())
                entry["crossover_log10_Dstar_rho"] = float(stats.spearmanr(lx, ly).statistic)
                entry["crossover_log10_Dstar_mae_dex"] = float(np.mean(np.abs(lx - ly)))

        out[cond] = entry
    return out


def _build_section8_family_audit(data_dir: Path) -> tuple[pd.DataFrame, dict[str, Any]]:
    """Section 8: 3-scheme aggregation across ALL experiments, exact reach-first aggregation,
    selection-bias audit, and freeze-and-test generalization exclusively on new networks/families."""
    elig = pd.read_csv(data_dir / "atlas381_eligibility.csv")
    sp = pd.read_csv(data_dir / "atlas381_spreading.csv")
    mult = pd.read_csv(data_dir / "atlas381_multiplicity.csv")
    boot = pd.read_csv(data_dir / "atlas381_ordering_bootstrap.csv")
    gp = pd.read_csv(data_dir / "atlas381_group_propensity.csv")
    cross = pd.read_csv(data_dir / "atlas381_crossovers.csv")
    resid = pd.read_csv(data_dir / "atlas381_residual_mechanisms.csv")

    prim_sp = sp[(sp["is_primary"] == True) & (sp["status"] == "evaluated")].copy()
    m10 = mult[(mult["D_over_mu"] == 10.0) & (mult["status"] == "evaluated")].copy()
    b10 = boot[(boot["D_over_mu"] == 10.0) & (boot["status"] == "evaluated")].copy()
    c_ev = cross[cross["status"] == "evaluated"].copy()
    gp_q = gp[gp["qual_primary_0p5_50_20"] == True].copy()

    # Fast pure-NumPy 3-scheme aggregation + 1,000-rep canonical-family cluster bootstrap (<0.2s!)
    def _three_scheme_mean(df: pd.DataFrame, experiment: str, metric: str, col: str) -> dict[str, Any]:
        sub = df[[col, "canonical_family_id", "is_cohort_canonical_rep", "dataset_id"]].dropna(subset=[col])
        rep_df = sub.sort_values(["is_cohort_canonical_rep", "dataset_id"], ascending=[False, True]).drop_duplicates("canonical_family_id")
        v_all = float(sub[col].mean())
        v_rep = float(rep_df[col].mean())
        fam_means = sub.groupby("canonical_family_id")[col].mean().to_numpy(float)
        v_famw = float(np.mean(fam_means))
        nf = len(fam_means)
        if nf >= 5:
            rng = np.random.default_rng(SEED + abs(hash(experiment + metric)) % 10000)
            idx = rng.integers(0, nf, size=(N_BOOT, nf))
            bs = fam_means[idx].mean(axis=1)
            ci_lo, ci_hi = float(np.quantile(bs, 0.025)), float(np.quantile(bs, 0.975))
        else:
            ci_lo = ci_hi = float("nan")
        return {
            "experiment": experiment,
            "metric": metric,
            "n_networks": int(len(sub)),
            "n_canonical_families": int(nf),
            "scheme1_all_networks": v_all,
            "scheme2_one_primary_rep_per_family": v_rep,
            "scheme3_equal_weight_per_family": v_famw,
            "scheme3_ci95_lo": ci_lo,
            "scheme3_ci95_hi": ci_hi,
        }

    def _w_r_np(x: np.ndarray, y: np.ndarray, w: np.ndarray) -> float:
        w = w / np.sum(w)
        mx = float(np.sum(w * x)); my = float(np.sum(w * y))
        dx = x - mx; dy = y - my
        vx = float(np.sum(w * dx * dx)); vy = float(np.sum(w * dy * dy))
        return float(np.sum(w * dx * dy) / math.sqrt(vx * vy)) if vx > 1e-12 and vy > 1e-12 else float("nan")

    def _three_scheme_corr(df: pd.DataFrame, experiment: str, metric: str, xcol: str, ycol: str) -> dict[str, Any]:
        sub = df[[xcol, ycol, "canonical_family_id", "is_cohort_canonical_rep", "dataset_id"]].dropna(subset=[xcol, ycol])
        rep_df = sub.sort_values(["is_cohort_canonical_rep", "dataset_id"], ascending=[False, True]).drop_duplicates("canonical_family_id")
        v_all = float(stats.pearsonr(sub[xcol], sub[ycol]).statistic)
        v_rep = float(stats.pearsonr(rep_df[xcol], rep_df[ycol]).statistic)
        fids = sub["canonical_family_id"].unique()
        nf = len(fids)
        xs_f = [sub.loc[sub["canonical_family_id"] == f, xcol].to_numpy(float) for f in fids]
        ys_f = [sub.loc[sub["canonical_family_id"] == f, ycol].to_numpy(float) for f in fids]
        ws_f = [np.full(len(a), 1.0 / len(a)) for a in xs_f]
        v_famw = _w_r_np(np.concatenate(xs_f), np.concatenate(ys_f), np.concatenate(ws_f))
        if nf >= 5:
            rng = np.random.default_rng(SEED + abs(hash(experiment + metric)) % 10000)
            # Fast sufficient statistics per family (exact equal-family-weighted Pearson r in O(nf) per replicate!)
            sx = np.array([np.mean(a) for a in xs_f])
            sy = np.array([np.mean(b) for b in ys_f])
            sxx = np.array([np.mean(a * a) for a in xs_f])
            syy = np.array([np.mean(b * b) for b in ys_f])
            sxy = np.array([np.mean(a * b) for a, b in zip(xs_f, ys_f)])
            idx = rng.integers(0, nf, size=(N_BOOT, nf))
            mx_b = sx[idx].mean(axis=1)
            my_b = sy[idx].mean(axis=1)
            vx_b = np.maximum(sxx[idx].mean(axis=1) - mx_b * mx_b, 0.0)
            vy_b = np.maximum(syy[idx].mean(axis=1) - my_b * my_b, 0.0)
            cov_b = sxy[idx].mean(axis=1) - mx_b * my_b
            denom = np.sqrt(vx_b * vy_b)
            bs = np.where(denom > 1e-12, cov_b / denom, np.nan)
            ci_lo, ci_hi = float(np.nanquantile(bs, 0.025)), float(np.nanquantile(bs, 0.975))
        else:
            ci_lo = ci_hi = float("nan")
        return {
            "experiment": experiment,
            "metric": metric,
            "n_networks": int(len(sub)),
            "n_canonical_families": int(nf),
            "scheme1_all_networks": v_all,
            "scheme2_one_primary_rep_per_family": v_rep,
            "scheme3_equal_weight_per_family": v_famw,
            "scheme3_ci95_lo": ci_lo,
            "scheme3_ci95_hi": ci_hi,
        }

    def _w_r(d: pd.DataFrame, xc: str, yc: str, fcol: str = "canonical_family_id") -> float:
        w = 1.0 / d.groupby(fcol)[yc].transform("count").to_numpy(float)
        return _w_r_np(d[xc].to_numpy(float), d[yc].to_numpy(float), w)

    def _w_mean(d: pd.DataFrame, col: str, fcol: str = "canonical_family_id") -> float:
        w = 1.0 / d.groupby(fcol)[col].transform("count").to_numpy(float)
        w = w / w.sum()
        return float(np.sum(w * d[col].to_numpy(float)))

    prim_sp["delta_sandwich_mid"] = 0.5 * (
        prim_sp["delta_2hop"] + np.log(prim_sp["N_ub_tight_shuf"] / prim_sp["N_ub_tight_orig"])
    )

    fam_rows: list[dict[str, Any]] = []

    # 1. Spreading D=10mu, p=0.20 (Exact 2-hop, Cap-4, Sandwich Midpoint, DMP r & MAE; Certified coverage)
    for mlabel, col in [
        ("Exact_2hop", "delta_2hop"),
        ("Cap4_frozen", "delta_cap4"),
        ("Sandwich_mid_0param", "delta_sandwich_mid"),
        ("DMP_strict", "delta_dmp"),
    ]:
        fam_rows.append(_three_scheme_corr(prim_sp, f"spreading_d10_{mlabel}", "pearson_r", col, "delta_mc"))
        prim_sp[f"_ae_{mlabel}"] = (prim_sp[col] - prim_sp["delta_mc"]).abs()
        fam_rows.append(_three_scheme_mean(prim_sp, f"spreading_d10_{mlabel}", "mae", f"_ae_{mlabel}"))

    prim_sp["_is_cert"] = (prim_sp["certified_sign"] != 0).astype(float)
    fam_rows.append(_three_scheme_mean(prim_sp, "certified_bounds_d10", "coverage_frac", "_is_cert"))

    # 2. Multiplicity universal ordering D=10mu (empirical & statistically supported)
    m10["_is_emp_dom"] = m10["ordering_regime"].isin(["orig_dominates_all_m", "shuf_dominates_all_m"]).astype(float)
    b10["_is_stat_dom"] = b10["stat_supported_regime"].isin(["stat_orig_dom", "stat_shuf_dom"]).astype(float)
    fam_rows.append(_three_scheme_mean(m10, "multiplicity_d10", "empirical_universal_dom_frac", "_is_emp_dom"))
    fam_rows.append(_three_scheme_mean(b10, "multiplicity_d10", "stat_95_supported_dom_frac", "_is_stat_dom"))

    # 3. Crossovers (all evaluated & balanced 8-horizon)
    c_ev["_has_fwd"] = c_ev["obs_has_forward"].astype(float)
    fam_rows.append(_three_scheme_mean(c_ev, "crossovers_all_evaluated", "forward_crossover_frac", "_has_fwd"))
    b8 = c_ev[c_ev["has_all_8_horizons"] == True].copy()
    if len(b8) >= 5:
        fam_rows.append(_three_scheme_mean(b8, "crossovers_balanced_8h", "forward_crossover_frac", "_has_fwd"))

    # 4. Group propensity (150k baseline primary)
    gp_q["_is_mult"] = (gp_q["degk_classification"] == "multiplicative").astype(float)
    gp_q["_is_add"] = (gp_q["degk_classification"] == "additive").astype(float)
    fam_rows.append(_three_scheme_mean(gp_q, "group_propensity_150k_primary", "multiplicative_frac", "_is_mult"))
    fam_rows.append(_three_scheme_mean(gp_q, "group_propensity_150k_primary", "additive_frac", "_is_add"))

    # 5. Residual validity regime (|eps_2hop| <= 0.15)
    fam_rows.append(_three_scheme_mean(resid, "residual_validity_d10", "twohop_sufficient_0p15_frac", "twohop_sufficient_0p15"))

    fam_summary_df = pd.DataFrame(fam_rows)

    # ------------------------------------------------------------------
    # Exact Reach Aggregation BEFORE Ratios vs. Mean Stream-Level Log Ratios
    # ------------------------------------------------------------------
    fam_agg = prim_sp.groupby("canonical_family_id", as_index=False).agg(
        n_streams=("dataset_id", "count"),
        N_mc_orig=("N_mc_orig", "mean"), N_mc_shuf=("N_mc_shuf", "mean"),
        N_mc_se_orig=("N_mc_se_orig", lambda s: float(np.sqrt(np.sum(s.to_numpy(float) ** 2)) / len(s))),
        N_mc_se_shuf=("N_mc_se_shuf", lambda s: float(np.sqrt(np.sum(s.to_numpy(float) ** 2)) / len(s))),
        N2_exact_orig=("N2_exact_orig", "mean"), N2_exact_shuf=("N2_exact_shuf", "mean"),
        N_cap4_orig=("N_cap4_orig", "mean"), N_cap4_shuf=("N_cap4_shuf", "mean"),
        N_dmp_orig=("N_dmp_orig", "mean"), N_dmp_shuf=("N_dmp_shuf", "mean"),
        N_ub_orig=("N_ub_tight_orig", "mean"), N_ub_shuf=("N_ub_tight_shuf", "mean"),
        delta_mc_stream_mean=("delta_mc", "mean"),
        delta_2hop_stream_mean=("delta_2hop", "mean"),
        delta_cap4_stream_mean=("delta_cap4", "mean"),
        delta_dmp_stream_mean=("delta_dmp", "mean"),
    )
    fam_agg["delta_mc_reach_first"] = np.log(fam_agg["N_mc_shuf"] / fam_agg["N_mc_orig"])
    fam_agg["delta_2hop_reach_first"] = np.log(fam_agg["N2_exact_shuf"] / fam_agg["N2_exact_orig"])
    fam_agg["delta_cap4_reach_first"] = np.log(fam_agg["N_cap4_shuf"] / fam_agg["N_cap4_orig"])
    fam_agg["delta_dmp_reach_first"] = np.log(fam_agg["N_dmp_shuf"] / fam_agg["N_dmp_orig"])

    cert_rf = np.where(fam_agg["N_ub_orig"] < fam_agg["N2_exact_shuf"], 1, np.where(fam_agg["N_ub_shuf"] < fam_agg["N2_exact_orig"], -1, 0))
    mc_rf_sign = np.sign(fam_agg["N_mc_shuf"] - fam_agg["N_mc_orig"])
    viol_rf_o = int(((fam_agg["N_mc_orig"] < fam_agg["N2_exact_orig"] - 4 * fam_agg["N_mc_se_orig"] - 1e-6) | (fam_agg["N_mc_orig"] > fam_agg["N_ub_orig"] + 4 * fam_agg["N_mc_se_orig"] + 1e-6)).sum())
    viol_rf_s = int(((fam_agg["N_mc_shuf"] < fam_agg["N2_exact_shuf"] - 4 * fam_agg["N_mc_se_shuf"] - 1e-6) | (fam_agg["N_mc_shuf"] > fam_agg["N_ub_shuf"] + 4 * fam_agg["N_mc_se_shuf"] + 1e-6)).sum())

    reach_first_audit = {
        "n_canonical_families": int(len(fam_agg)),
        "reach_first_ratio_estimand": {
            "exact_2hop_r": float(stats.pearsonr(fam_agg["delta_2hop_reach_first"], fam_agg["delta_mc_reach_first"]).statistic),
            "exact_2hop_mae": float(np.mean(np.abs(fam_agg["delta_2hop_reach_first"] - fam_agg["delta_mc_reach_first"]))),
            "cap4_frozen_r": float(stats.pearsonr(fam_agg["delta_cap4_reach_first"], fam_agg["delta_mc_reach_first"]).statistic),
            "cap4_frozen_mae": float(np.mean(np.abs(fam_agg["delta_cap4_reach_first"] - fam_agg["delta_mc_reach_first"]))),
            "dmp_strict_r": float(stats.pearsonr(fam_agg["delta_dmp_reach_first"], fam_agg["delta_mc_reach_first"]).statistic),
            "dmp_strict_mae": float(np.mean(np.abs(fam_agg["delta_dmp_reach_first"] - fam_agg["delta_mc_reach_first"]))),
            "n_certified_families": int((cert_rf != 0).sum()),
            "certified_coverage_frac": float((cert_rf != 0).mean()),
            "certified_soundness_vs_mc": float((cert_rf[cert_rf != 0] == mc_rf_sign[cert_rf != 0]).mean()) if (cert_rf != 0).any() else float("nan"),
            "sandwich_violations_4se": int(viol_rf_o + viol_rf_s),
        },
        "mean_stream_log_ratio_estimand": {
            "exact_2hop_r": float(stats.pearsonr(fam_agg["delta_2hop_stream_mean"], fam_agg["delta_mc_stream_mean"]).statistic),
            "exact_2hop_mae": float(np.mean(np.abs(fam_agg["delta_2hop_stream_mean"] - fam_agg["delta_mc_stream_mean"]))),
            "cap4_frozen_r": float(stats.pearsonr(fam_agg["delta_cap4_stream_mean"], fam_agg["delta_mc_stream_mean"]).statistic),
            "cap4_frozen_mae": float(np.mean(np.abs(fam_agg["delta_cap4_stream_mean"] - fam_agg["delta_mc_stream_mean"]))),
            "dmp_strict_r": float(stats.pearsonr(fam_agg["delta_dmp_stream_mean"], fam_agg["delta_mc_stream_mean"]).statistic),
            "dmp_strict_mae": float(np.mean(np.abs(fam_agg["delta_dmp_stream_mean"] - fam_agg["delta_mc_stream_mean"]))),
        },
    }

    # ------------------------------------------------------------------
    # Selection-Bias Audit (Original 76 vs. Newly Eligible Networks)
    # ------------------------------------------------------------------
    ev_elig = elig[elig["dataset_id"].isin(set(prim_sp["dataset_id"]))].copy()
    ev_elig["is_legacy_76"] = ev_elig["legacy_vs_new_stratum"] == "legacy_benchmark_76"
    ev_elig["log10_N"] = np.log10(ev_elig["block_nodes"].clip(lower=2))
    ev_elig["log10_E"] = np.log10(ev_elig["primary_events_full"].fillna(ev_elig["block_events"]).clip(lower=2))
    leg_g = ev_elig[ev_elig["is_legacy_76"]]
    new_g = ev_elig[~ev_elig["is_legacy_76"]]

    sel_bias: dict[str, Any] = {
        "n_legacy_evaluated": int(len(leg_g)),
        "n_newly_eligible_evaluated": int(len(new_g)),
        "continuous_comparisons": {},
    }
    for col in ["log10_N", "log10_E", "I5_tie_recurrence", "I8_native_log_arity", "F2_iet_burstiness", "I4_hub_dominance"]:
        a = leg_g[col].dropna().to_numpy(float)
        b = new_g[col].dropna().to_numpy(float)
        mw = stats.mannwhitneyu(a, b, alternative="two-sided") if len(a) >= 5 and len(b) >= 5 else None
        sel_bias["continuous_comparisons"][col] = {
            "legacy_median": float(np.median(a)) if len(a) else float("nan"),
            "new_median": float(np.median(b)) if len(b) else float("nan"),
            "mannwhitney_p": float(mw.pvalue) if mw is not None else float("nan"),
        }
    ct_dom = pd.crosstab(ev_elig["canonical_domain"], ev_elig["is_legacy_76"])
    ct_reg = pd.crosstab(ev_elig["region_k9"], ev_elig["is_legacy_76"])
    sel_bias["domain_chi2_p"] = float(stats.chi2_contingency(ct_dom).pvalue)
    sel_bias["region_k9_chi2_p"] = float(stats.chi2_contingency(ct_reg).pvalue)

    # ------------------------------------------------------------------
    # Freeze-and-Test Generalization Audit (EXCLUSIVELY on newly included networks,
    # separating brand-new canonical families vs. new observations of legacy families!)
    # ------------------------------------------------------------------
    freeze_test: dict[str, Any] = {}
    for stratum in ("legacy_benchmark_76", "new_obs_of_legacy_family", "brand_new_canonical_family", "all_newly_included"):
        if stratum == "all_newly_included":
            sub = prim_sp[prim_sp["legacy_vs_new_stratum"] != "legacy_benchmark_76"].copy()
        else:
            sub = prim_sp[prim_sp["legacy_vs_new_stratum"] == stratum].copy()
        if len(sub) < 5:
            continue
        s_entry: dict[str, Any] = {
            "n_networks": int(len(sub)),
            "n_canonical_families": int(sub["canonical_family_id"].nunique()),
            "certified_coverage_net": float((sub["certified_sign"] != 0).mean()),
            "certified_soundness_net": float(
                (sub.loc[sub["certified_sign"] != 0, "cert_outcome"].isin(["correct_suppression", "correct_acceleration"])).mean()
            ) if (sub["certified_sign"] != 0).any() else float("nan"),
        }
        for mlabel, col in [
            ("Exact_2hop", "delta_2hop"),
            ("Cap4_frozen", "delta_cap4"),
            ("Sandwich_mid_0param", "delta_sandwich_mid"),
            ("DMP_strict", "delta_dmp"),
        ]:
            x = sub[col].to_numpy(float); y = sub["delta_mc"].to_numpy(float)
            nt = np.abs(y) > 0.02
            s_entry[mlabel] = {
                "net_r": float(stats.pearsonr(x, y).statistic),
                "net_rho": float(stats.spearmanr(x, y).statistic),
                "net_mae": float(np.mean(np.abs(x - y))),
                "famw_r": _w_r(sub, col, "delta_mc"),
                "famw_mae": _w_mean(sub.assign(_ae=np.abs(x - y)), "_ae"),
                "sign_acc": float(np.mean((x[nt] > 0) == (y[nt] > 0))) if nt.sum() >= 2 else float("nan"),
            }
        freeze_test[stratum] = s_entry

    return fam_summary_df, {
        "exact_reach_first_vs_stream_logratio": reach_first_audit,
        "selection_bias_legacy76_vs_new": sel_bias,
        "freeze_and_test_generalization": freeze_test,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Atlas-381 Stage 7: Observation Robustness, Section 8 Audit & Master Summary.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--workers", type=int, default=24)
    parser.add_argument("--only-summary", action="store_true", help="Reuse existing atlas381_observation_robustness.csv and compute Sec 7/8/10 summaries.")
    args = parser.parse_args()

    t0 = time.time()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"

    if args.only_summary:
        rob_df = pd.read_csv(data_dir / "atlas381_observation_robustness.csv")
    else:
        elig = pd.read_csv(data_dir / "atlas381_eligibility.csv")
        gp = pd.read_csv(data_dir / "atlas381_group_propensity.csv")
        cross = pd.read_csv(data_dir / "atlas381_crossovers.csv")

        # Warm up Numba JIT
        _t = np.array([0.0, 1.0, 2.0], dtype=np.float64)
        _p = np.array([0, 2, 4, 6], dtype=np.int64)
        _f = np.array([0, 1, 1, 2, 1, 2], dtype=np.int64)
        exact_twohop_and_bounds_strict(_t, _p, _f, 3, 5.0, 0, 0.2, MAX_PAIR_OPS)
        temporal_dmp_si_strict(_t, _p, _f, 3, 5.0, 0, 0.2, MAX_PAIR_OPS)
        contagion_simple_strict(_t, _p, _f, 3, 0.2, 5.0, 0, 1)
        extract_source_dyad_counts(_t, _p, _f, 3, 5.0, 0)

        gp_qual_ids = set(gp[gp["qual_primary_0p5_50_20"] == True]["dataset_id"].astype(str))
        cross_fwd_ids = set(cross[(cross["has_all_8_horizons"] == True) & (cross["obs_has_forward"] == 1)]["dataset_id"].astype(str))

        tasks = []
        for _, r in elig.iterrows():
            did = str(r["dataset_id"])
            tasks.append({
                "dataset_id": did,
                "canonical_family_id": str(r["canonical_family_id"]),
                "canonical_domain": str(r["canonical_domain"]),
                "region_k9": int(r["region_k9"]),
                "is_cohort_canonical_rep": bool(r["is_cohort_canonical_rep"]),
                "native_representation": str(r["native_representation"]),
                "elig_observation_robustness": str(r["elig_observation_robustness"]),
                "local_npz_relpath": str(r["local_npz_relpath"]) if pd.notna(r["local_npz_relpath"]) else "",
                "atlas_dir": str(atlas_dir),
                "eval_dynamics": bool(r["elig_spreading_d10"] == "eligible" and int(r["block_max_arity"]) <= 256),
                "eval_propensity": bool(did in gp_qual_ids and int(r["shard_size_bytes"]) <= 200_000_000),
                "eval_crossover": bool(did in cross_fwd_ids and int(r["block_max_arity"]) <= 128),
            })

        print(f"[Stage 7] Running 5-family observation robustness (descriptors + scientific conclusions) across 381 networks ({args.workers} workers)...", flush=True)
        ctx = mp.get_context("spawn")
        rob_rows: list[dict[str, Any]] = []
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            done_c = 0
            for rlist in ex.map(_worker_observation_robustness, tasks):
                rob_rows.extend(rlist)
                done_c += 1
                if done_c % 50 == 0 or done_c == len(tasks):
                    print(f"  [Stage 7] Completed {done_c}/{len(tasks)} networks ({time.time()-t0:.1f}s)", flush=True)

        rob_df = pd.DataFrame(rob_rows).sort_values(["condition", "dataset_id"]).reset_index(drop=True)
        rob_df.to_csv(data_dir / "atlas381_observation_robustness.csv", index=False)

    desc_stab_df, desc_cond_sum = _compute_descriptor_stability_table(rob_df)
    desc_stab_df.to_csv(data_dir / "atlas381_observation_robustness_descriptors.csv", index=False)
    dyn_rob_sum = _compute_dynamical_conclusion_robustness(rob_df)

    # Section 8: 3-scheme independence audit, exact reach-first aggregation, selection bias & freeze-and-test
    print("[Stage 7 / Sec 8] Computing 3-scheme family summary, selection-bias & freeze-and-test audits...", flush=True)
    fam_summary_df, sec8_audit = _build_section8_family_audit(data_dir)
    fam_summary_df.to_csv(data_dir / "atlas381_family_summary.csv", index=False)

    # Section 10: Assemble definitive master JSON consolidating ALL stage summaries!
    def _load_json(name: str) -> dict[str, Any]:
        p = data_dir / name
        if p.exists():
            with open(p) as fh:
                return json.load(fh)
        return {}

    master_summary = {
        "programme": "Atlas-381 Full-Cohort Dynamical Experimental Programme",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "seed": SEED,
        "deliverable_files": [
            "atlas381_eligibility.csv",
            "atlas381_multiplicity.csv",
            "atlas381_ordering_bootstrap.csv",
            "atlas381_spreading.csv",
            "atlas381_certified_bounds.csv",
            "atlas381_crossovers.csv",
            "atlas381_group_propensity.csv",
            "atlas381_residual_mechanisms.csv",
            "atlas381_observation_robustness.csv",
            "atlas381_family_summary.csv",
            "atlas381_runtime_convergence.csv",
            "atlas381_summary.json",
        ],
        "stage1_eligibility": _load_json("atlas381_eligibility_summary.json"),
        "stage2_spreading_and_bounds": _load_json("atlas381_spreading_summary.json"),
        "stage3_multiplicity_and_ordering": _load_json("atlas381_multiplicity_summary.json"),
        "stage4_group_propensity": _load_json("atlas381_group_propensity_summary.json"),
        "stage5_crossovers": _load_json("atlas381_crossovers_summary.json"),
        "stage6_residuals_and_regime": _load_json("atlas381_residual_summary.json"),
        "stage7_observation_robustness": {
            "descriptor_stability_by_condition": desc_cond_sum,
            "dynamical_conclusion_robustness": dyn_rob_sum,
        },
        "stage8_independence_and_generalization": sec8_audit,
        "elapsed_stage7_sec": round(time.time() - t0, 2),
    }
    with open(data_dir / "atlas381_summary.json", "w") as f:
        json.dump(master_summary, f, indent=2)

    print(f"\n[Stage 7] ALL DONE in {time.time()-t0:.1f}s!", flush=True)
    print("  === Observation Robustness (Descriptor Stability at key conditions) ===")
    for c_k in ("op1_round_2mu", "op2_clip_2mu", "op3_union_2mu", "thin_50pct", "trunc_50pct"):
        if c_k in desc_cond_sum:
            cs = desc_cond_sum[c_k]
            print(f"    {c_k:15s} (n={cs['n_networks']:3d}, {cs['n_families']:3d} fam) | Struct={cs['struct_med_famw']:.3f} (non-inv={cs['struct_empirical_non_invariant_med_famw']:.3f}, spl-adj={cs['struct_med_spline_size_adj']:.3f}) vs Timing={cs['timing_med_famw']:.3f} (spl-adj={cs['timing_med_spline_size_adj']:.3f})")
    print("  === Dynamical Conclusion Preservation ===")
    print(json.dumps(dyn_rob_sum, indent=2))
    print("  === Section 8 Freeze-and-Test Generalization ===")
    print(json.dumps(sec8_audit["freeze_and_test_generalization"], indent=2))


if __name__ == "__main__":
    main()
