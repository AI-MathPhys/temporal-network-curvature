#!/usr/bin/env python3
"""Tasks 5 & 6 of the Final Atlas Validation Programme.

Task 5 — Final Group-Propensity Robustness Analysis on Definitive Canonical Hierarchy:
  - Full qualification sensitivity grid over:
      min candidate coverage in {0.5%, 1%, 2%, 5%, 10%}
      min scored events in {50, 100, 200}
      min scored timestamps in {20, 50, 100}
      bootstrap method: timestamp blocks vs chronological coarse blocks
      additive model: exact degree-k primary vs legacy degree-1 sensitivity
      representation: dyadic-only vs native higher-order
  - Candidate-set cap sensitivity: directly re-score canonical families with
    max_candidates in {500, 1000, 2000, 5000}
  - Selection-bias audit comparing the 84 qualified vs 92 excluded canonical
    families across size (log10 N, log10 E), tie recurrence I5, burstiness B,
    domain and representation stratum
  - Explicit reconciliation of the 7 higher-order label flips vs 11 -> 5 additive shift.

Task 6 — Complete Structural Robustness Controls & Three Observation Operators:
  - Direct algebraic verification of all 17 individual descriptor medians (explaining
    exact invariance of class median when dropping I8 & I9)
  - Paired canonical-family bootstrap 95% CIs for Delta_rho = rho_struct - rho_timing
  - Equal-domain-weighted and non-human-only stability comparisons
  - Leave-one-descriptor-out sensitivity across all 17 descriptors
  - Size-adjusted comparison using BOTH fixed native log10(N_native) AND post-transform log10(N_trans)
  - Explicit separation of THREE distinct observation operators across all 157 canonical families:
      Op1: Timestamp rounding WITHOUT merging/deduplication (pure temporal-precision loss;
           explicitly flags exact mathematical invariants!)
      Op2: Timestamp rounding WITH duplicate edge/group clipping (main benchmark operator)
      Op3: Within-bin participant unions (apparent hyperedge order mixing).

Outputs:
    data/val5_propensity_sensitivity_grid.csv
    data/val5_propensity_cap_sensitivity.csv
    data/val5_propensity_selection_audit.json
    data/val6_structural_controls_full.json
    data/val6_three_operators_17descriptors.csv
    data/val6_leave_one_out.csv
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import math
import multiprocessing
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import stats
from sklearn.linear_model import LinearRegression
from sklearn.preprocessing import SplineTransformer

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "atlas_toolkit"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from compute_atlas_features import compute_network_features  # noqa: E402
from compute_coarse_graining import bin_and_thin_csr  # noqa: E402
from exp_atlas_reconcile_stage2a_characterization import (  # noqa: E402
    _fallback_large_hyperedge_i6_i7,
    _residualize_against_logN,
    _spearman_boot_fast,
    load_fast_contiguous_csr,
)
from exp_atlas_wide_descriptor_stability import (  # noqa: E402
    ALL_FEATURES,
    STRUCTURAL_COLS,
    TIMING_COLS,
)
from exp_atlas_wide_group_propensity import _worker as gp_worker  # noqa: E402
from temporal_curvature.paths import get_paths  # noqa: E402

SEED = 20261211
N_BOOT = 1_000


def run_task5_propensity(atlas_dir: Path, data_dir: Path, workers: int = 24) -> dict[str, Any]:
    gp = pd.read_csv(data_dir / "atlas_definitive_group_propensity_families.csv")
    char = pd.read_csv(data_dir / "atlas_definitive_structural_descriptors.csv")
    fams = pd.read_csv(data_dir / "atlas_definitive_families.csv")

    # 1. Full qualification sensitivity grid (coverage x min_events x min_ts x bootstrap x model x stratum)
    grid_rows = []
    cov_grid = [0.005, 0.01, 0.02, 0.05, 0.10]
    ev_grid = [50, 100, 200]
    ts_grid = [20, 50, 100]

    # One-way sweeps around baseline (cov=0.01, ev=100, ts=50) + full factorial for key combinations
    configs = []
    for cov in cov_grid:
        configs.append(("cov_sweep", cov, 100, 50))
    for ev in ev_grid:
        if ev != 100:
            configs.append(("ev_sweep", 0.01, ev, 50))
    for ts in ts_grid:
        if ts != 50:
            configs.append(("ts_sweep", 0.01, 100, ts))
    # Also strict joint threshold
    configs.append(("strict_joint", 0.05, 200, 100))
    configs.append(("lenient_joint", 0.005, 50, 20))

    for sweep_name, min_cov, min_ev, min_ts in configs:
        q_mask = (
            (gp["status"] == "scored")
            & (gp["candidate_coverage"].fillna(0) >= min_cov)
            & (gp["events_scored"].fillna(0) >= min_ev)
            & (gp["timestamps_scored"].fillna(0) >= min_ts)
        )
        for stratum in ["all", "higher_order_k_ge_3", "dyadic_only"]:
            sm = np.ones(len(gp), dtype=bool) if stratum == "all" else (gp["family_representation_stratum"] == stratum)
            sub_q = gp[q_mask & sm]
            for model, cls_col, score_col in [
                ("degk_ts_boot", "degk_classification", "degk_tb_mean"),
                ("degk_coarse_boot", "degk_coarse_classification", "degk_tb_mean"),
                ("deg1_ts_boot", "deg1_classification", "deg1_tb_mean"),
            ]:
                vc = sub_q[cls_col].value_counts().to_dict() if len(sub_q) else {}
                n_q = int(len(sub_q))
                grid_rows.append({
                    "sweep": sweep_name,
                    "min_cov": min_cov,
                    "min_events": min_ev,
                    "min_timestamps": min_ts,
                    "stratum": stratum,
                    "model": model,
                    "n_evaluated": int(sm.sum()),
                    "n_qualified": n_q,
                    "elig_frac": float(n_q / max(int(sm.sum()), 1)),
                    "n_multiplicative": int(vc.get("multiplicative", 0)),
                    "n_additive": int(vc.get("additive", 0)),
                    "n_inconclusive": int(vc.get("inconclusive", 0)),
                    "frac_multiplicative": float(vc.get("multiplicative", 0) / n_q) if n_q else np.nan,
                    "frac_additive": float(vc.get("additive", 0) / n_q) if n_q else np.nan,
                    "median_tb_contrast": float(sub_q[score_col].median()) if n_q else np.nan,
                })
    grid_df = pd.DataFrame(grid_rows)
    grid_df.to_csv(data_dir / "val5_propensity_sensitivity_grid.csv", index=False)

    # 2. Candidate-set cap sensitivity: directly re-score all 113 scored canonical families at cap in {500, 1000, 2000, 5000}
    scored_fams = gp[gp["status"] == "scored"][["canonical_family_id", "dataset_id", "family_representation_stratum"]].merge(
        fams[["canonical_family_id", "primary_local_npz_relpath"]], on="canonical_family_id", how="left"
    )
    cap_rows = []
    cap_results_by_cap: dict[int, pd.DataFrame] = {}
    # Baseline cap=2000 already computed in gp!
    cap_results_by_cap[2000] = gp[gp["status"] == "scored"].set_index("canonical_family_id")
    mp_ctx = multiprocessing.get_context("spawn")
    for cap in [500, 1000, 5000]:
        tasks = [(str(r["dataset_id"]), atlas_dir / str(r["primary_local_npz_relpath"]), cap) for _, r in scored_fams.iterrows()]
        print(f"[Task 5] Re-scoring {len(tasks)} scored canonical families at max_candidates={cap}...", flush=True)
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers, mp_context=mp_ctx) as ex:
            res_list = list(ex.map(gp_worker, tasks))
        rdf = pd.DataFrame(res_list)
        rdf["canonical_family_id"] = scored_fams["canonical_family_id"].values
        rdf["family_representation_stratum"] = scored_fams["family_representation_stratum"].values
        cap_results_by_cap[cap] = rdf.set_index("canonical_family_id")

    base_q_ids = set(gp[gp["coverage_qualified"] == True]["canonical_family_id"])
    base_cls = gp.set_index("canonical_family_id")["degk_classification"]
    for cap in [500, 1000, 2000, 5000]:
        rdf = cap_results_by_cap[cap]
        q_sub = rdf[rdf["coverage_qualified"] == True]
        vc = q_sub["degk_classification"].value_counts().to_dict()
        common = sorted(base_q_ids & set(q_sub.index))
        agree = float((q_sub.loc[common, "degk_classification"] == base_cls.loc[common]).mean()) if common else np.nan
        r_score = float(stats.spearmanr(q_sub.loc[common, "degk_tb_mean"], gp.set_index("canonical_family_id").loc[common, "degk_tb_mean"]).statistic) if len(common) >= 5 else np.nan
        cap_rows.append({
            "max_candidates": cap,
            "n_qualified": int(len(q_sub)),
            "n_multiplicative": int(vc.get("multiplicative", 0)),
            "n_additive": int(vc.get("additive", 0)),
            "n_inconclusive": int(vc.get("inconclusive", 0)),
            "n_common_with_cap2000": int(len(common)),
            "class_agreement_vs_cap2000": agree,
            "spearman_contrast_vs_cap2000": r_score,
            "median_degk_tb": float(q_sub["degk_tb_mean"].median()) if len(q_sub) else np.nan,
        })
    cap_df = pd.DataFrame(cap_rows)
    cap_df.to_csv(data_dir / "val5_propensity_cap_sensitivity.csv", index=False)

    # 3. Selection-bias audit: 84 qualified vs 92 excluded canonical families
    aud_df = gp.merge(
        char[["canonical_family_id", "primary_nodes_full", "primary_events_full", "I5_tie_recurrence", "F2_iet_burstiness", "I4_hub_dominance", "I6_neighborhood_breadth"]],
        on="canonical_family_id",
        how="left",
    )
    aud_df["log10_N"] = np.log10(np.maximum(aud_df["primary_nodes_full"].fillna(aud_df["events"]).clip(lower=2), 2))
    aud_df["log10_E"] = np.log10(np.maximum(aud_df["primary_events_full"].fillna(aud_df["events"]).clip(lower=2), 2))
    q_yes = aud_df[aud_df["coverage_qualified"] == True]
    q_no = aud_df[aud_df["coverage_qualified"] != True]

    sel_comp = {}
    for col in ["log10_N", "log10_E", "I5_tie_recurrence", "F2_iet_burstiness", "I4_hub_dominance", "I6_neighborhood_breadth"]:
        a = q_yes[col].dropna().values
        b = q_no[col].dropna().values
        mw = stats.mannwhitneyu(a, b, alternative="two-sided") if (len(a) >= 5 and len(b) >= 5) else None
        sel_comp[col] = {
            "qualified_n": int(len(a)),
            "qualified_median": float(np.median(a)) if len(a) else np.nan,
            "qualified_iqr": [float(np.percentile(a, 25)), float(np.percentile(a, 75))] if len(a) else [np.nan, np.nan],
            "excluded_n": int(len(b)),
            "excluded_median": float(np.median(b)) if len(b) else np.nan,
            "excluded_iqr": [float(np.percentile(b, 25)), float(np.percentile(b, 75))] if len(b) else [np.nan, np.nan],
            "mannwhitney_p": float(mw.pvalue) if mw is not None else np.nan,
        }

    # Chi-squared on domain and representation stratum
    ct_dom = pd.crosstab(aud_df["canonical_domain"], aud_df["coverage_qualified"].astype(bool))
    chi2_dom_p = float(stats.chi2_contingency(ct_dom).pvalue)
    ct_str = pd.crosstab(aud_df["family_representation_stratum"], aud_df["coverage_qualified"].astype(bool))
    chi2_str_p = float(stats.chi2_contingency(ct_str).pvalue)

    # 4. Exact transition matrix reconciling the 7 higher-order label flips & 11 -> 5 additive shift!
    ho_q = gp[(gp["coverage_qualified"] == True) & (gp["family_representation_stratum"] == "higher_order_k_ge_3")]
    ho_trans = pd.crosstab(ho_q["deg1_classification"], ho_q["degk_classification"])
    ho_flips = ho_q[ho_q["deg1_classification"] != ho_q["degk_classification"]][
        ["canonical_family_id", "dataset_id", "deg1_classification", "degk_classification", "deg1_tb_mean", "degk_tb_mean"]
    ].to_dict("records")

    # Also exact breakdown of exclusion reasons for the 92 excluded canonical families
    excl_reasons = []
    for _, r in q_no.iterrows():
        if r["status"] != "scored":
            excl_reasons.append(f"unscored:{r['status']}")
        elif float(r.get("candidate_coverage", 0) or 0) < 0.01:
            excl_reasons.append("scored_low_coverage_lt_1pct")
        elif float(r.get("events_scored", 0) or 0) < 100:
            excl_reasons.append("scored_low_events_lt_100")
        elif float(r.get("timestamps_scored", 0) or 0) < 50:
            excl_reasons.append("scored_low_timestamps_lt_50")
        else:
            excl_reasons.append("other")
    excl_counts = dict(collections.Counter(excl_reasons))

    out5 = {
        "n_evaluated": int(len(gp)),
        "n_qualified": int(len(q_yes)),
        "n_excluded": int(len(q_no)),
        "exclusion_breakdown_92": excl_counts,
        "selection_bias_comparisons": sel_comp,
        "domain_qualification_chi2_p": chi2_dom_p,
        "stratum_qualification_chi2_p": chi2_str_p,
        "higher_order_deg1_to_degk_transition_matrix": {
            str(r_idx): {str(c_idx): int(ho_trans.loc[r_idx, c_idx]) for c_idx in ho_trans.columns}
            for r_idx in ho_trans.index
        },
        "higher_order_7_flips_exact_list": ho_flips,
        "cap_sensitivity": cap_rows,
    }
    with open(data_dir / "val5_propensity_selection_audit.json", "w") as f:
        json.dump(out5, f, indent=2)
    return out5


# ---------------------------------------------------------------------------
# Task 6: Three explicit observation operators + paired gap CIs + LOO + native vs post-transform size
# ---------------------------------------------------------------------------
def _apply_three_operators_worker(task: dict[str, Any]) -> list[dict[str, Any]]:
    """Evaluate all 17 descriptors under Op1 (rounding only), Op2 (rounding + dedup), Op3 (within-bin participant union)."""
    path = Path(task["path"])
    loaded = load_fast_contiguous_csr(path, max_events=80_000)
    if loaded is None:
        return []
    t, ptr, flat, n = loaded["time"], loaded["ptr"], loaded["flat"], loaded["n"]
    if len(t) < 1500 or n < 15:
        return []
    span = float(t[-1] - t[0])
    if span <= 0.0:
        return []
    mu = float(loaded["mu"]) if np.isfinite(loaded.get("mu", np.nan)) and loaded.get("mu", 0) > 0 else span / float(len(t))

    base_feat = compute_network_features(t, ptr, flat, n, fit_iet=False)
    if not base_feat:
        return []
    n_act = max(int(len(np.unique(flat))), 2)
    if not np.isfinite(base_feat.get("I6_neighborhood_breadth", np.nan)):
        i6_fb, i7_fb = _fallback_large_hyperedge_i6_i7(ptr, flat, n_act)
        base_feat["I6_neighborhood_breadth"] = i6_fb
        base_feat["I7_partner_heterogeneity"] = i7_fb

    rows = []
    def _mkrow(op_name: str, feat_d: dict[str, Any], n_b: int, e_b: int) -> dict[str, Any]:
        r = {
            "canonical_family_id": task["canonical_family_id"],
            "canonical_domain": task["canonical_domain"],
            "operator": op_name,
            "nodes_block": int(n_b),
            "events_block": int(e_b),
        }
        for c in ALL_FEATURES:
            r[c] = float(feat_d.get(c, np.nan))
        return r

    rows.append(_mkrow("native", base_feat, n_act, len(t)))
    t0 = float(t[0])

    for mult_lbl, mult in [("0.5mu", 0.5), ("2mu", 2.0), ("10mu", 10.0)]:
        delta = mult * mu
        if delta <= 0.0:
            continue
        t_round = t0 + (np.floor((t - t0) / delta) + 1.0) * delta

        # Operator 1: Timestamp rounding WITHOUT merging/deduplication
        # Keeps exact original event list (ptr, flat), ONLY rounds timestamps!
        f_op1 = compute_network_features(t_round, ptr, flat, n, fit_iet=False)
        if f_op1:
            rows.append(_mkrow(f"op1_round_nomerge_{mult_lbl}", f_op1, n_act, len(t)))

        # Operator 2: Timestamp rounding WITH duplicate edge/group clipping (main benchmark operator)
        res_op2 = bin_and_thin_csr(t, ptr, flat, delta=delta, p_ret=1.0, seed=SEED)
        if res_op2 is not None:
            t2, p2, f2, uk2 = res_op2
            if len(t2) >= 20:
                n2 = int(f2.max()) + 1 if len(f2) else n
                f_op2 = compute_network_features(t2, p2, f2, max(n2, 2), union_k=uk2, fit_iet=False)
                if f_op2:
                    rows.append(_mkrow(f"op2_round_clip_{mult_lbl}", f_op2, len(np.unique(f2)), len(t2)))

        # Operator 3: Within-bin participant unions (merges all nodes active in each bin into one hyperedge!)
        u_bins, inv = np.unique(t_round, return_inverse=True)
        bin_nodes: list[set[int]] = [set() for _ in range(len(u_bins))]
        for e_i in range(len(t)):
            bin_nodes[inv[e_i]].update(int(x) for x in flat[ptr[e_i] : ptr[e_i + 1]])
        t3_list, ptr3_list, flat3_list = [], [0], []
        for b_i, s_nodes in enumerate(bin_nodes):
            if len(s_nodes) >= 2:
                t3_list.append(float(u_bins[b_i]))
                sn = sorted(s_nodes)
                flat3_list.extend(sn)
                ptr3_list.append(len(flat3_list))
        if len(t3_list) >= 20:
            t3 = np.asarray(t3_list, dtype=np.float64)
            p3 = np.asarray(ptr3_list, dtype=np.int64)
            f3 = np.asarray(flat3_list, dtype=np.int64)
            n3 = int(f3.max()) + 1
            f_op3 = compute_network_features(t3, p3, f3, max(n3, 2), fit_iet=False)
            if f_op3:
                n3_act = int(len(np.unique(f3)))
                if not np.isfinite(f_op3.get("I6_neighborhood_breadth", np.nan)):
                    i6_fb, i7_fb = _fallback_large_hyperedge_i6_i7(p3, f3, max(n3_act, 2))
                    f_op3["I6_neighborhood_breadth"] = i6_fb
                    f_op3["I7_partner_heterogeneity"] = i7_fb
                rows.append(_mkrow(f"op3_bin_union_{mult_lbl}", f_op3, n3_act, len(t3)))
    return rows


def run_task6_structural_controls(atlas_dir: Path, data_dir: Path, workers: int = 24) -> dict[str, Any]:
    stab_raw = pd.read_csv(data_dir / "atlas_definitive_descriptor_stability_raw.csv")
    fams = pd.read_csv(data_dir / "atlas_definitive_families.csv")
    nat = stab_raw[stab_raw["condition"] == "native"].set_index("canonical_family_id")
    cfams = sorted(nat.index.tolist())
    n_f = len(cfams)
    I_NOMARK = [c for c in STRUCTURAL_COLS if c not in {"I8_native_log_arity", "I9_native_order_entropy"}]

    rng = np.random.default_rng(SEED + 600)
    boot_idx = rng.integers(0, n_f, size=(N_BOOT, n_f))
    logN_nat = np.log10(np.maximum(nat.loc[cfams, "nodes_block"].astype(float).values, 2.0))
    doms = nat.loc[cfams, "canonical_domain"].values

    # 1. Exact verification of individual descriptor medians & paired bootstrap gap CIs!
    paired_controls: dict[str, Any] = {}
    individual_check: dict[str, Any] = {}
    loo_rows = []

    for cond in ["bin_0.5mu", "bin_2mu", "bin_10mu", "thin_p0.2", "trunc_0.25T"]:
        sub = stab_raw[stab_raw["condition"] == cond].set_index("canonical_family_id").reindex(cfams)
        logN_tr = np.log10(np.maximum(sub["nodes_block"].astype(float).values, 2.0))

        # Compute per-descriptor point & 1,000-rep bootstrap arrays across 5 size-adjustment variants:
        # raw, lin_postN, spl_postN, lin_fixedNativeN, spl_fixedNativeN
        modes = {
            "raw": (None, None),
            "lin_postN": ("linear", logN_tr),
            "spl_postN": ("spline", logN_tr),
            "lin_fixedNativeN": ("linear", logN_nat),
            "spl_fixedNativeN": ("spline", logN_nat),
        }
        mode_res: dict[str, Any] = {}
        for mname, (method, logN_y) in modes.items():
            pts_f, bs_f = {}, {}
            for feat in TIMING_COLS + STRUCTURAL_COLS:
                x = nat.loc[cfams, feat].astype(float).values
                y = sub[feat].astype(float).values
                if method is not None:
                    x = _residualize_against_logN(x, logN_nat, method)
                    y = _residualize_against_logN(y, logN_y, method)
                pts_f[feat] = float(_spearman_boot_fast(x, y, np.arange(n_f)[None, :])[0])
                bs_f[feat] = _spearman_boot_fast(x, y, boot_idx)

            if cond == "bin_2mu" and mname == "raw":
                individual_check["bin_2mu_raw_timing_sorted"] = sorted([(f, round(pts_f[f], 4)) for f in TIMING_COLS], key=lambda kv: kv[1])
                individual_check["bin_2mu_raw_struct_all_sorted"] = sorted([(f, round(pts_f[f], 4)) for f in STRUCTURAL_COLS], key=lambda kv: kv[1])
                individual_check["bin_2mu_raw_struct_excl_I8I9_sorted"] = sorted([(f, round(pts_f[f], 4)) for f in I_NOMARK], key=lambda kv: kv[1])

            # Paired bootstrap gap CIs: Delta_rho = median(struct) - median(timing) on SAME bootstrap replicates!
            t_mat = np.vstack([bs_f[f] for f in TIMING_COLS])
            s9_mat = np.vstack([bs_f[f] for f in STRUCTURAL_COLS])
            s7_mat = np.vstack([bs_f[f] for f in I_NOMARK])
            t_bmed = np.nanmedian(t_mat, axis=0)
            s9_bmed = np.nanmedian(s9_mat, axis=0)
            s7_bmed = np.nanmedian(s7_mat, axis=0)
            gap9 = s9_bmed - t_bmed
            gap7 = s7_bmed - t_bmed

            pt_t = float(np.nanmedian([pts_f[f] for f in TIMING_COLS]))
            pt_s9 = float(np.nanmedian([pts_f[f] for f in STRUCTURAL_COLS]))
            pt_s7 = float(np.nanmedian([pts_f[f] for f in I_NOMARK]))
            mode_res[mname] = {
                "timing_med": pt_t,
                "struct_all_med": pt_s9,
                "struct_excl_I8I9_med": pt_s7,
                "paired_gap_all": pt_s9 - pt_t,
                "paired_gap_all_ci95": [float(v) for v in np.nanpercentile(gap9, [2.5, 97.5])],
                "paired_gap_excl_I8I9": pt_s7 - pt_t,
                "paired_gap_excl_I8I9_ci95": [float(v) for v in np.nanpercentile(gap7, [2.5, 97.5])],
            }

            # Leave-one-descriptor-out at bin_2mu and bin_10mu for raw & spl_postN
            if cond in {"bin_2mu", "bin_10mu"} and mname in {"raw", "spl_postN"}:
                for drop_f in STRUCTURAL_COLS:
                    rem = [f for f in STRUCTURAL_COLS if f != drop_f]
                    rem_med = float(np.nanmedian([pts_f[f] for f in rem]))
                    loo_rows.append({"condition": cond, "mode": mname, "dropped_descriptor": drop_f, "group": "structural", "remaining_median_rho": rem_med, "gap_vs_timing": rem_med - pt_t})
                for drop_f in TIMING_COLS:
                    rem = [f for f in TIMING_COLS if f != drop_f]
                    rem_med = float(np.nanmedian([pts_f[f] for f in rem]))
                    loo_rows.append({"condition": cond, "mode": mname, "dropped_descriptor": drop_f, "group": "timing", "remaining_median_rho": rem_med, "gap_vs_struct_excl_I8I9": pt_s7 - rem_med})

        # Equal-domain-weighted & non-human-only stability
        non_hum = np.where(doms != "Human social")[0]
        nh_boot = rng.integers(0, len(non_hum), size=(N_BOOT, len(non_hum)))
        nh_t_pts, nh_s7_pts, nh_t_bs, nh_s7_bs = [], [], [], []
        for f in TIMING_COLS:
            x = nat.loc[cfams, f].astype(float).values[non_hum]
            y = sub[f].astype(float).values[non_hum]
            nh_t_pts.append(float(_spearman_boot_fast(x, y, np.arange(len(non_hum))[None, :])[0]))
            nh_t_bs.append(_spearman_boot_fast(x, y, nh_boot))
        for f in I_NOMARK:
            x = nat.loc[cfams, f].astype(float).values[non_hum]
            y = sub[f].astype(float).values[non_hum]
            nh_s7_pts.append(float(_spearman_boot_fast(x, y, np.arange(len(non_hum))[None, :])[0]))
            nh_s7_bs.append(_spearman_boot_fast(x, y, nh_boot))
        nh_gap = np.nanmedian(np.vstack(nh_s7_bs), axis=0) - np.nanmedian(np.vstack(nh_t_bs), axis=0)
        mode_res["non_human_only"] = {
            "n_families": int(len(non_hum)),
            "timing_med": float(np.nanmedian(nh_t_pts)),
            "struct_excl_I8I9_med": float(np.nanmedian(nh_s7_pts)),
            "paired_gap_excl_I8I9": float(np.nanmedian(nh_s7_pts) - np.nanmedian(nh_t_pts)),
            "paired_gap_ci95": [float(v) for v in np.nanpercentile(nh_gap, [2.5, 97.5])],
        }

        # Equal-weight-per-domain (macro-average across all domains with n >= 5 families)
        def _sp_min5(xv: np.ndarray, yv: np.ndarray) -> float:
            m = np.isfinite(xv) & np.isfinite(yv)
            if int(m.sum()) < 5 or np.std(xv[m]) < 1e-12 or np.std(yv[m]) < 1e-12:
                return float("nan")
            return float(stats.spearmanr(xv[m], yv[m]).statistic)

        dom_t_vals, dom_s7_vals, dom_names_used = [], [], []
        dom_boot_t, dom_boot_s7 = [], []
        for d_lbl in sorted(np.unique(doms)):
            di = np.where(doms == d_lbl)[0]
            if len(di) < 5:
                continue
            dt = [_sp_min5(nat.loc[cfams, f].astype(float).values[di], sub[f].astype(float).values[di]) for f in TIMING_COLS]
            ds = [_sp_min5(nat.loc[cfams, f].astype(float).values[di], sub[f].astype(float).values[di]) for f in I_NOMARK]
            dom_t_vals.append(float(np.nanmedian(dt)))
            dom_s7_vals.append(float(np.nanmedian(ds)))
            dom_names_used.append(str(d_lbl))
            # Within-domain bootstrap for paired macro-average CI
            d_idx = rng.integers(0, len(di), size=(N_BOOT, len(di)))
            bt_d = np.array([
                float(np.nanmedian([_sp_min5(nat.loc[cfams, f].astype(float).values[di][row], sub[f].astype(float).values[di][row]) for f in TIMING_COLS]))
                for row in d_idx
            ])
            bs_d = np.array([
                float(np.nanmedian([_sp_min5(nat.loc[cfams, f].astype(float).values[di][row], sub[f].astype(float).values[di][row]) for f in I_NOMARK]))
                for row in d_idx
            ])
            dom_boot_t.append(bt_d)
            dom_boot_s7.append(bs_d)
        gap_dom_boot = np.nanmean(np.vstack(dom_boot_s7) - np.vstack(dom_boot_t), axis=0)
        mode_res["equal_domain_weighted_n_ge_5"] = {
            "n_domains": int(len(dom_t_vals)),
            "domains": dom_names_used,
            "mean_domain_timing_med": float(np.nanmean(dom_t_vals)),
            "mean_domain_struct_excl_I8I9_med": float(np.nanmean(dom_s7_vals)),
            "mean_domain_gap": float(np.nanmean(np.array(dom_s7_vals) - np.array(dom_t_vals))),
            "mean_domain_gap_ci95": [float(v) for v in np.nanpercentile(gap_dom_boot, [2.5, 97.5])],
            "per_domain_timing": {dn: round(v, 4) for dn, v in zip(dom_names_used, dom_t_vals)},
            "per_domain_struct_excl_I8I9": {dn: round(v, 4) for dn, v in zip(dom_names_used, dom_s7_vals)},
        }

        paired_controls[cond] = mode_res

    pd.DataFrame(loo_rows).to_csv(data_dir / "val6_leave_one_out.csv", index=False)

    # 2. Explicitly separate THREE observation operators across all 157 canonical families!
    op_tasks = []
    fams_lu = fams.set_index("canonical_family_id")
    for cf in cfams:
        op_tasks.append({
            "canonical_family_id": cf,
            "canonical_domain": str(fams_lu.loc[cf, "canonical_domain"]),
            "path": str(atlas_dir / str(fams_lu.loc[cf, "primary_local_npz_relpath"])),
        })
    print(f"[Task 6] Evaluating 3 observation operators (rounding-only, rounding+clip, bin-union) on {len(op_tasks)} canonical families...", flush=True)
    mp_ctx = multiprocessing.get_context("spawn")
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers, mp_context=mp_ctx) as ex:
        nested = list(ex.map(_apply_three_operators_worker, op_tasks))
    op_df = pd.DataFrame([r for sub in nested for r in sub])
    op_nat = op_df[op_df["operator"] == "native"].set_index("canonical_family_id")
    op_ids = sorted(op_nat.index.tolist())

    # Mathematical exact-invariance flag under Op1 (timestamp rounding WITHOUT merging):
    # I2..I9 depend ONLY on the multiset of event participant sets (not timestamps!), so they are
    # mathematically EXACT invariants under Op1! Only I1 (10-bin macro count CV) depends on timestamps.
    EXACT_INV_OP1 = {
        "I2_participation_entropy",
        "I3_active_core_ratio",
        "I4_hub_dominance",
        "I5_tie_recurrence",
        "I6_neighborhood_breadth",
        "I7_partner_heterogeneity",
        "I8_native_log_arity",
        "I9_native_order_entropy",
    }

    op_rows = []
    op_summary: dict[str, Any] = {}
    for op_name in [
        "op1_round_nomerge_0.5mu", "op1_round_nomerge_2mu", "op1_round_nomerge_10mu",
        "op2_round_clip_0.5mu", "op2_round_clip_2mu", "op2_round_clip_10mu",
        "op3_bin_union_0.5mu", "op3_bin_union_2mu", "op3_bin_union_10mu",
    ]:
        sub_o = op_df[op_df["operator"] == op_name].set_index("canonical_family_id").reindex(op_ids)
        t_vals, s9_vals, s7_vals = [], [], []
        for feat in TIMING_COLS + STRUCTURAL_COLS:
            x = op_nat.loc[op_ids, feat].astype(float).values
            y = sub_o[feat].astype(float).values
            rho = float(_spearman_boot_fast(x, y, np.arange(len(op_ids))[None, :])[0])
            m = np.isfinite(x) & np.isfinite(y)
            med_abs = float(np.median(np.abs(y[m] - x[m]))) if m.sum() >= 5 else np.nan
            op_rows.append({
                "operator": op_name,
                "descriptor": feat,
                "group": "timing" if feat in TIMING_COLS else ("structural_mark" if feat in {"I8_native_log_arity", "I9_native_order_entropy"} else "structural_nonmark"),
                "exact_math_invariant_by_construction": bool(op_name.startswith("op1_") and feat in EXACT_INV_OP1),
                "n_valid": int(m.sum()),
                "spearman_rho": rho,
                "median_abs_diff": med_abs,
            })
            if feat in TIMING_COLS:
                t_vals.append(rho)
            if feat in STRUCTURAL_COLS:
                s9_vals.append(rho)
            if feat in I_NOMARK:
                s7_vals.append(rho)
        op_summary[op_name] = {
            "n_families": int(len(op_ids)),
            "timing_F1_F8_med_rho": float(np.nanmedian(t_vals)),
            "struct_all_I1_I9_med_rho": float(np.nanmedian(s9_vals)),
            "struct_excl_I8I9_med_rho": float(np.nanmedian(s7_vals)),
        }
    pd.DataFrame(op_rows).to_csv(data_dir / "val6_three_operators_17descriptors.csv", index=False)

    out6 = {
        "n_canonical_families": n_f,
        "individual_median_verification": individual_check,
        "paired_bootstrap_controls": paired_controls,
        "three_observation_operators_summary": op_summary,
    }
    with open(data_dir / "val6_structural_controls_full.json", "w") as f:
        json.dump(out6, f, indent=2)
    return out6


def main() -> None:
    parser = argparse.ArgumentParser(description="Tasks 5 & 6: Propensity robustness & structural controls.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    parser.add_argument("--workers", type=int, default=24)
    args = parser.parse_args()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    data_dir = REPO_ROOT / "data"

    t0 = time.time()
    print("[V3] Running Task 5 (Group-propensity qualification grid, cap sweep & selection audit)...", flush=True)
    out5 = run_task5_propensity(atlas_dir, data_dir, workers=args.workers)
    print("Task 5 cap sensitivity:", pd.DataFrame(out5["cap_sensitivity"]).to_string(index=False), flush=True)
    print("Task 5 higher-order deg1->degk matrix:", json.dumps(out5["higher_order_deg1_to_degk_transition_matrix"]), flush=True)

    print("\n[V3] Running Task 6 (Paired gap CIs, LOO, native-vs-post size & 3 observation operators)...", flush=True)
    out6 = run_task6_structural_controls(atlas_dir, data_dir, workers=args.workers)
    print("Task 6 three operators summary:", json.dumps(out6["three_observation_operators_summary"], indent=2), flush=True)
    print("Task 6 bin_2mu paired controls:", json.dumps(out6["paired_bootstrap_controls"]["bin_2mu"], indent=2), flush=True)
    print(f"[V3] ALL DONE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
