#!/usr/bin/env python3
"""Stage 3 of the Definitive Atlas Reconciliation Programme.

Reaggregates ALL dynamical spreading, rank-tail ordering, phase-diagram,
two-hop / DMP / certified-bound, horizon-crossover, and alternative-reference
benchmarks onto the single provenance-audited `canonical_family_id` (and
secondary `mirror_dedup_family_id`), WITHOUT redoing identical Monte Carlo runs,
and refits region-specific spreading responses and strict full-refit OOS + LODO
prediction models against the definitive Stage 2A UMAP + consensus regions.

Reads:
    data/atlas_definitive_catalogue.csv
    data/atlas_definitive_umap_consensus.csv
    data/atlas_definitive_structural_descriptors.csv
    data/multiplicity_ordering_dominance.csv
    data/multiplicity_ordering_bootstrap_stability.csv
    data/multiplicity_spectrum_phase_diagram.csv
    data/same_vs_distinct_partner_contagion.csv
    data/two_step_exact_dmp_collapse.csv
    data/certified_bounds_atlas.csv
    data/atlas_contagion_165_short.csv
    data/atlas_contagion_76_long.csv
    data/horizon_crossover_dstar.csv
    data/horizon_crossover_failure_audit.csv
    data/horizon_ladder_curves.csv
    data/exp1_alt_reference_models.csv

Outputs:
    data/atlas_definitive_stage3_dynamics_summary.json
    data/atlas_definitive_stage3_table.csv
    data/atlas_definitive_region_dynamics.csv
    data/atlas_definitive_exp1_canonical.csv
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
from scipy import stats
from scipy.cluster.hierarchy import fcluster
from sklearn.linear_model import Ridge
from sklearn.model_selection import KFold
from sklearn.preprocessing import OneHotEncoder, StandardScaler

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))

from exp_atlas_geometry import I_COLS, build_representation, run_consensus_clustering  # noqa: E402
from exp_atlas_region_dynamics import assign_oos_regions_weighted_knn, eval_metrics  # noqa: E402

SEED = 20261211


def _corr_pair(x: np.ndarray, y: np.ndarray) -> dict[str, Any]:
    m = np.isfinite(x) & np.isfinite(y)
    n = int(m.sum())
    if n < 5 or np.std(x[m]) < 1e-12 or np.std(y[m]) < 1e-12:
        return {"n": n, "pearson_r": np.nan, "spearman_rho": np.nan, "mae": np.nan, "sign_acc": np.nan}
    r = float(stats.pearsonr(x[m], y[m]).statistic)
    rho = float(stats.spearmanr(x[m], y[m]).statistic)
    mae = float(np.mean(np.abs(x[m] - y[m])))
    nz = y[m] != 0
    sa = float(np.mean(np.sign(x[m][nz]) == np.sign(y[m][nz]))) if nz.any() else np.nan
    return {"n": n, "pearson_r": r, "spearman_rho": rho, "mae": mae, "sign_acc": sa}


def _agg_family(df: pd.DataFrame, fam_col: str, num_cols: list[str], extra_group_cols: list[str] | None = None) -> pd.DataFrame:
    """Aggregate stream-level evaluations onto family-level means (1 equal vote per family)."""
    gcols = [fam_col] + (extra_group_cols or [])
    agg_dict = {c: "mean" for c in num_cols if c in df.columns}
    out = df.groupby(gcols, as_index=False).agg(agg_dict)
    return out


def _primary_rep_dedup(df: pd.DataFrame, fam_col: str, extra_cols: list[str] | None = None) -> pd.DataFrame:
    """Pick deterministic primary representative row per family (preferring primary_family_rep)."""
    sort_cols = ["is_primary_family_rep", "dataset_id"]
    asc = [False, True]
    sub_cols = [fam_col] + (extra_cols or [])
    return df.sort_values(sort_cols, ascending=asc).drop_duplicates(sub_cols).reset_index(drop=True)


def run_stage3() -> dict[str, Any]:
    data_dir = REPO_ROOT / "data"
    t0 = time.time()

    master = pd.read_csv(data_dir / "atlas_definitive_catalogue.csv")
    fam_map = master[
        [
            "dataset_id",
            "canonical_family_id",
            "mirror_dedup_family_id",
            "legacy_curated_family",
            "legacy_analysis_family",
            "canonical_domain",
            "is_primary_family_rep",
            "is_composite_bundle",
        ]
    ].drop_duplicates("dataset_id")

    def attach(df: pd.DataFrame) -> pd.DataFrame:
        out = df.merge(fam_map, on="dataset_id", how="left")
        out["canonical_family_id"] = out["canonical_family_id"].fillna(out["dataset_id"])
        out["mirror_dedup_family_id"] = out["mirror_dedup_family_id"].fillna(out["dataset_id"])
        out["is_primary_family_rep"] = out["is_primary_family_rep"].fillna(False)
        out["is_composite_bundle"] = out["is_composite_bundle"].fillna(False)
        # Drop redundant composite bundle if present
        return out[~out["is_composite_bundle"]].copy()

    results: dict[str, Any] = {}
    table_rows: list[dict[str, Any]] = []

    # ------------------------------------------------------------------
    # 1. Rank-tail dominance & bootstrap stability (D = 10*mu and pooled 10*mu + 100*mu)
    # ------------------------------------------------------------------
    dom_df = attach(pd.read_csv(data_dir / "multiplicity_ordering_dominance.csv"))
    boot_df = attach(pd.read_csv(data_dir / "multiplicity_ordering_bootstrap_stability.csv"))

    dom_10 = dom_df[dom_df["deadline_mult"] == 10.0].copy()
    dom_10_cf = _primary_rep_dedup(dom_10, "canonical_family_id")
    dom_all_cf = _primary_rep_dedup(dom_df, "canonical_family_id", ["deadline_mult"])

    def _dom_rates(d: pd.DataFrame) -> dict[str, Any]:
        vc = d["ordering_regime"].value_counts().to_dict()
        n = len(d)
        n_dom = int(vc.get("orig_dominates_all_m", 0) + vc.get("shuf_dominates_all_m", 0) + vc.get("orig_dominates", 0) + vc.get("shuf_dominates", 0))
        n_cross = int(vc.get("crossing_spectra", 0))
        n_other = n - n_dom - n_cross
        return {
            "n": n,
            "n_process_independent_dominance": n_dom,
            "frac_process_independent_dominance": float(n_dom / n) if n else np.nan,
            "n_crossing_spectra": n_cross,
            "frac_crossing_spectra": float(n_cross / n) if n else np.nan,
            "n_other_or_tie": n_other,
            "raw_regime_counts": {str(k): int(v) for k, v in vc.items()},
            "all_5_concave_agree_frac": float(d["all_5_concave_agree"].mean()) if "all_5_concave_agree" in d.columns else np.nan,
        }

    boot_cf = boot_df.groupby("canonical_family_id", as_index=False).agg(
        boot_prob_any_dom=("boot_prob_any_dom", "mean"),
        boot_prob_orig_dom=("boot_prob_orig_dom", "mean"),
        simul_95_compat_any=("simul_95_compat_orig", lambda s: float(np.mean(s))),
        simul_95_strict_any=("simul_95_strict_orig", lambda s: float(np.mean(s))),
    )
    boot_cf_prim = _primary_rep_dedup(boot_df, "canonical_family_id")
    results["rank_tail_dominance"] = {
        "short_D10_legacy_streams": _dom_rates(dom_10),
        "short_D10_canonical_families_primary": _dom_rates(dom_10_cf),
        "all_horizons_legacy_evaluations": _dom_rates(dom_df),
        "all_horizons_canonical_family_evaluations": _dom_rates(dom_all_cf),
        "bootstrap_stability_legacy_165": {
            "n": int(len(boot_df)),
            "median_boot_prob_any_dom": float(boot_df["boot_prob_any_dom"].median()),
            "frac_boot_prob_ge_0p90": float((boot_df["boot_prob_any_dom"] >= 0.90).mean()),
            "frac_simul95_compat_any": float(((boot_df["simul_95_compat_orig"] > 0) | (boot_df["simul_95_compat_shuf"] > 0)).mean()),
        },
        "bootstrap_stability_canonical_families": {
            "n": int(len(boot_cf_prim)),
            "median_boot_prob_any_dom": float(boot_cf_prim["boot_prob_any_dom"].median()),
            "frac_boot_prob_ge_0p90": float((boot_cf_prim["boot_prob_any_dom"] >= 0.90).mean()),
            "frac_simul95_compat_any": float(((boot_cf_prim["simul_95_compat_orig"] > 0) | (boot_cf_prim["simul_95_compat_shuf"] > 0)).mean()),
        },
    }
    table_rows.append({
        "analysis": "Rank-tail stochastic dominance (D=10mu)",
        "metric": "Dominant share (%)",
        "legacy_unit": f"{len(dom_10)} streams",
        "legacy_value": round(100.0 * results["rank_tail_dominance"]["short_D10_legacy_streams"]["frac_process_independent_dominance"], 1),
        "canonical_unit": f"{len(dom_10_cf)} families",
        "canonical_value": round(100.0 * results["rank_tail_dominance"]["short_D10_canonical_families_primary"]["frac_process_independent_dominance"], 1),
    })

    # ------------------------------------------------------------------
    # 2. Multi-hit phase diagram & same-partner vs distinct-partner contagion
    # ------------------------------------------------------------------
    phase_df = attach(pd.read_csv(data_dir / "multiplicity_spectrum_phase_diagram.csv"))
    sv_df = attach(pd.read_csv(data_dir / "same_vs_distinct_partner_contagion.csv"))

    # Aggregate phase diagram onto (canonical_family_id, r, p)
    phase_cf = phase_df.groupby(["canonical_family_id", "r", "p"], as_index=False).agg(
        delta_eta=("delta_eta", "mean"),
        abel_pred_delta_eta=("abel_pred_delta_eta", "mean"),
        abel_err=("abel_err", "max"),
        eff_exposure_dL=("eff_exposure_dL", "mean"),
    )
    phase_r_summary = {}
    for r_val in sorted(phase_df["r"].unique()):
        sub_leg = phase_df[phase_df["r"] == r_val]
        sub_cf = phase_cf[phase_cf["r"] == r_val]
        # Theoretical curvature sign inversion at eff_exposure = r - 1 for r >= 2
        if r_val >= 2:
            sub_lo_leg = sub_leg[sub_leg["eff_exposure_dL"] < (r_val - 1)]
            sub_hi_leg = sub_leg[sub_leg["eff_exposure_dL"] > (r_val - 1)]
            sub_lo_cf = sub_cf[sub_cf["eff_exposure_dL"] < (r_val - 1)]
            sub_hi_cf = sub_cf[sub_cf["eff_exposure_dL"] > (r_val - 1)]
            phase_r_summary[f"r={int(r_val)}"] = {
                "legacy_max_abel_err": float(sub_leg["abel_err"].max()),
                "canonical_max_abel_err": float(sub_cf["abel_err"].max()),
                "legacy_frac_pos_below_thresh": float((sub_lo_leg["delta_eta"] > 0).mean()) if len(sub_lo_leg) else np.nan,
                "legacy_frac_neg_above_thresh": float((sub_hi_leg["delta_eta"] < 0).mean()) if len(sub_hi_leg) else np.nan,
                "canonical_frac_pos_below_thresh": float((sub_lo_cf["delta_eta"] > 0).mean()) if len(sub_lo_cf) else np.nan,
                "canonical_frac_neg_above_thresh": float((sub_hi_cf["delta_eta"] < 0).mean()) if len(sub_hi_cf) else np.nan,
                "canonical_n_families": int(sub_cf["canonical_family_id"].nunique()),
            }
        else:
            phase_r_summary[f"r={int(r_val)}"] = {
                "legacy_max_abel_err": float(sub_leg["abel_err"].max()),
                "canonical_max_abel_err": float(sub_cf["abel_err"].max()),
                "legacy_frac_neg": float((sub_leg["delta_eta"] < 0).mean()),
                "canonical_frac_neg": float((sub_cf["delta_eta"] < 0).mean()),
                "canonical_n_families": int(sub_cf["canonical_family_id"].nunique()),
            }

    sv_cf = sv_df.groupby("canonical_family_id", as_index=False).agg(
        log_burst_r1_p20=("log_burst_r1_p20", "mean"),
        log_burst_same_r2_p20=("log_burst_same_r2_p20", "mean"),
        log_burst_dist_r2_p20=("log_burst_dist_r2_p20", "mean"),
    )
    results["phase_diagram_and_contagion_mirror"] = {
        "n_legacy_streams": int(sv_df["dataset_id"].nunique()),
        "n_canonical_families": int(len(sv_cf)),
        "by_threshold_r": phase_r_summary,
        "mirror_inversion_p20": {
            "legacy_r1_suppressed_frac": float((sv_df["log_burst_r1_p20"] < 0).mean()),
            "canonical_r1_suppressed_frac": float((sv_cf["log_burst_r1_p20"] < 0).mean()),
            "legacy_same_r2_enhanced_frac": float((sv_df["log_burst_same_r2_p20"] > 0).mean()),
            "canonical_same_r2_enhanced_frac": float((sv_cf["log_burst_same_r2_p20"] > 0).mean()),
            "legacy_dist_r2_suppressed_frac": float((sv_df["log_burst_dist_r2_p20"] < 0).mean()),
            "canonical_dist_r2_suppressed_frac": float((sv_cf["log_burst_dist_r2_p20"] < 0).mean()),
            "legacy_r1_median": float(sv_df["log_burst_r1_p20"].median()),
            "canonical_r1_median": float(sv_cf["log_burst_r1_p20"].median()),
            "legacy_same_r2_median": float(sv_df["log_burst_same_r2_p20"].median()),
            "canonical_same_r2_median": float(sv_cf["log_burst_same_r2_p20"].median()),
            "legacy_dist_r2_median": float(sv_df["log_burst_dist_r2_p20"].median()),
            "canonical_dist_r2_median": float(sv_cf["log_burst_dist_r2_p20"].median()),
        },
    }
    table_rows.append({
        "analysis": "Convex-concave mirror (same-partner 2-hit > 0, p=0.20)",
        "metric": "Enhanced share (%)",
        "legacy_unit": f"{len(sv_df)} streams",
        "legacy_value": round(100.0 * results["phase_diagram_and_contagion_mirror"]["mirror_inversion_p20"]["legacy_same_r2_enhanced_frac"], 1),
        "canonical_unit": f"{len(sv_cf)} families",
        "canonical_value": round(100.0 * results["phase_diagram_and_contagion_mirror"]["mirror_inversion_p20"]["canonical_same_r2_enhanced_frac"], 1),
    })

    # ------------------------------------------------------------------
    # 3. Exact two-hop, DMP, master collapse & certified bounds
    # ------------------------------------------------------------------
    tw_df = attach(pd.read_csv(data_dir / "two_step_exact_dmp_collapse.csv"))
    cb_df = attach(pd.read_csv(data_dir / "certified_bounds_atlas.csv"))
    c76_raw = pd.read_csv(data_dir / "atlas_contagion_76_long.csv")

    tw_cf = tw_df.groupby(["canonical_family_id", "deadline_mult"], as_index=False).agg(
        eff_casc1=("eff_casc1", "mean"),
        pred_N2_exact=("pred_N2_exact", "mean"),
        pred_cap4_exact=("pred_cap4_exact", "mean"),
        pred_dmp=("pred_dmp", "mean"),
        burstiness=("burstiness", "mean"),
        S_cone_exact=("S_cone_exact", "mean"),
        B_tree_exact=("B_tree_exact", "mean"),
    )
    tw_cf["S_minus_B"] = tw_cf["S_cone_exact"] - tw_cf["B_tree_exact"]
    tw_df["S_minus_B"] = tw_df["S_cone_exact"] - tw_df["B_tree_exact"]

    tw_leg_all = {
        "n_evals": int(len(tw_df)),
        "exact_2hop": _corr_pair(tw_df["pred_N2_exact"].values, tw_df["eff_casc1"].values),
        "cap4_master": _corr_pair(tw_df["pred_cap4_exact"].values, tw_df["eff_casc1"].values),
        "dmp": _corr_pair(tw_df["pred_dmp"].values, tw_df["eff_casc1"].values),
        "burstiness_only": _corr_pair(tw_df["burstiness"].values, tw_df["eff_casc1"].values),
    }
    tw_cf_all = {
        "n_family_evals": int(len(tw_cf)),
        "n_unique_canonical_families": int(tw_cf["canonical_family_id"].nunique()),
        "n_short_canonical_families": int((tw_cf["deadline_mult"] == 10.0).sum()),
        "n_long_canonical_families": int((tw_cf["deadline_mult"] == 100.0).sum()),
        "exact_2hop": _corr_pair(tw_cf["pred_N2_exact"].values, tw_cf["eff_casc1"].values),
        "cap4_master": _corr_pair(tw_cf["pred_cap4_exact"].values, tw_cf["eff_casc1"].values),
        "dmp": _corr_pair(tw_cf["pred_dmp"].values, tw_cf["eff_casc1"].values),
        "burstiness_only": _corr_pair(tw_cf["burstiness"].values, tw_cf["eff_casc1"].values),
    }
    # Separate D=10mu and D=100mu
    tw_cf_10 = tw_cf[tw_cf["deadline_mult"] == 10.0]
    tw_cf_100 = tw_cf[tw_cf["deadline_mult"] == 100.0]
    cb_cf = _primary_rep_dedup(cb_df, "canonical_family_id", ["deadline_mult"])

    def _cb_stats(d: pd.DataFrame) -> dict[str, Any]:
        cert = d[d["certified_sign"].notna() & (d["certified_sign"] != 0)]
        viol_o = int((~d["sandwich_ok_orig"].astype(bool)).sum())
        viol_s = int((~d["sandwich_ok_shuf"].astype(bool)).sum())
        return {
            "n_evals": int(len(d)),
            "n_certified": int(len(cert)),
            "coverage_frac": float(len(cert) / len(d)) if len(d) else np.nan,
            "n_agree_mc": int(cert["cert_matches_mc"].astype(bool).sum()) if len(cert) else 0,
            "agreement_frac": float(cert["cert_matches_mc"].astype(bool).mean()) if len(cert) else np.nan,
            "sandwich_violations": viol_o + viol_s,
            "total_sandwich_checks": int(2 * len(d)),
        }

    results["two_hop_dmp_and_certified_bounds"] = {
        "legacy_241_evals": tw_leg_all,
        "canonical_family_evals": tw_cf_all,
        "canonical_short_D10_exact_2hop": _corr_pair(tw_cf_10["pred_N2_exact"].values, tw_cf_10["eff_casc1"].values),
        "canonical_short_D10_dmp": _corr_pair(tw_cf_10["pred_dmp"].values, tw_cf_10["eff_casc1"].values),
        "canonical_long_D100_exact_2hop": _corr_pair(tw_cf_100["pred_N2_exact"].values, tw_cf_100["eff_casc1"].values),
        "canonical_long_D100_dmp": _corr_pair(tw_cf_100["pred_dmp"].values, tw_cf_100["eff_casc1"].values),
        "certified_bounds_legacy_241": _cb_stats(cb_df),
        "certified_bounds_canonical": _cb_stats(cb_cf),
        "long_horizon_76_vs_78_audit": {
            "rows_in_atlas_contagion_76_long_csv": int(len(c76_raw)),
            "admissible_true_rows": int(c76_raw["admissible_for_analysis"].astype(bool).sum()) if "admissible_for_analysis" in c76_raw.columns else int(len(c76_raw)),
            "rows_in_two_step_D100": int((tw_df["deadline_mult"] == 100.0).sum()),
        },
    }
    table_rows.extend([
        {
            "analysis": "Exact two-hop spreading collapse (D=10mu & 100mu)",
            "metric": "Pearson r",
            "legacy_unit": f"{len(tw_df)} evals",
            "legacy_value": round(tw_leg_all["exact_2hop"]["pearson_r"], 3),
            "canonical_unit": f"{len(tw_cf)} fam-evals",
            "canonical_value": round(tw_cf_all["exact_2hop"]["pearson_r"], 3),
        },
        {
            "analysis": "Master cap-4 spreading collapse (D=10mu & 100mu)",
            "metric": "Pearson r",
            "legacy_unit": f"{len(tw_df)} evals",
            "legacy_value": round(tw_leg_all["cap4_master"]["pearson_r"], 3),
            "canonical_unit": f"{len(tw_cf)} fam-evals",
            "canonical_value": round(tw_cf_all["cap4_master"]["pearson_r"], 3),
        },
        {
            "analysis": "Dynamic message passing (DMP) collapse",
            "metric": "Pearson r",
            "legacy_unit": f"{len(tw_df)} evals",
            "legacy_value": round(tw_leg_all["dmp"]["pearson_r"], 3),
            "canonical_unit": f"{len(tw_cf)} fam-evals",
            "canonical_value": round(tw_cf_all["dmp"]["pearson_r"], 3),
        },
        {
            "analysis": "Certified sandwich direction agreement",
            "metric": "Agreement / violations",
            "legacy_unit": f"{results['two_hop_dmp_and_certified_bounds']['certified_bounds_legacy_241']['n_certified']}/{len(cb_df)}",
            "legacy_value": round(100.0 * results["two_hop_dmp_and_certified_bounds"]["certified_bounds_legacy_241"]["agreement_frac"], 1),
            "canonical_unit": f"{results['two_hop_dmp_and_certified_bounds']['certified_bounds_canonical']['n_certified']}/{len(cb_cf)}",
            "canonical_value": round(100.0 * results["two_hop_dmp_and_certified_bounds"]["certified_bounds_canonical"]["agreement_frac"], 1),
        },
    ])

    # ------------------------------------------------------------------
    # 4. Horizon-dependent reversals & D* crossover detection
    # ------------------------------------------------------------------
    hc_df = attach(pd.read_csv(data_dir / "horizon_crossover_failure_audit.csv"))
    hl_df = attach(pd.read_csv(data_dir / "horizon_ladder_curves.csv"))

    hc_cf = _primary_rep_dedup(hc_df, "canonical_family_id")
    hl_cf = hl_df.groupby(["canonical_family_id", "D_over_mu"], as_index=False).agg(
        obs_effect=("obs_effect", "mean"),
        pred_exact_2hop=("pred_exact_2hop", "mean"),
        pred_dmp=("pred_dmp", "mean"),
    )

    def _hc_stats(d: pd.DataFrame) -> dict[str, Any]:
        obs_up = d["obs_has_up"].astype(int)
        ex_up = d["ex_has_up"].astype(int)
        dmp_up = d["dmp_has_up"].astype(int)
        tp_ex = int(((obs_up == 1) & (ex_up == 1)).sum())
        fp_ex = int(((obs_up == 0) & (ex_up == 1)).sum())
        fn_ex = int(((obs_up == 1) & (ex_up == 0)).sum())
        tn_ex = int(((obs_up == 0) & (ex_up == 0)).sum())
        tp_d = int(((obs_up == 1) & (dmp_up == 1)).sum())
        fp_d = int(((obs_up == 0) & (dmp_up == 1)).sum())
        fn_d = int(((obs_up == 1) & (dmp_up == 0)).sum())
        tn_d = int(((obs_up == 0) & (dmp_up == 0)).sum())
        # D* correlation among detected crossovers
        m_ex = d["obs_Dstar"].notna() & d["ex_Dstar"].notna() & (d["obs_Dstar"] > 0) & (d["ex_Dstar"] > 0)
        m_d = d["obs_Dstar"].notna() & d["dmp_Dstar"].notna() & (d["obs_Dstar"] > 0) & (d["dmp_Dstar"] > 0)
        r_ex = float(stats.pearsonr(np.log10(d.loc[m_ex, "ex_Dstar"]), np.log10(d.loc[m_ex, "obs_Dstar"])).statistic) if m_ex.sum() >= 5 else np.nan
        r_d = float(stats.pearsonr(np.log10(d.loc[m_d, "dmp_Dstar"]), np.log10(d.loc[m_d, "obs_Dstar"])).statistic) if m_d.sum() >= 5 else np.nan
        return {
            "n": int(len(d)),
            "n_obs_accel_to_slow": int(obs_up.sum()),
            "exact2hop_acc": float((tp_ex + tn_ex) / len(d)) if len(d) else np.nan,
            "exact2hop_prec": float(tp_ex / (tp_ex + fp_ex)) if (tp_ex + fp_ex) else np.nan,
            "exact2hop_rec": float(tp_ex / (tp_ex + fn_ex)) if (tp_ex + fn_ex) else np.nan,
            "exact2hop_log10_Dstar_r": r_ex,
            "exact2hop_log10_Dstar_n": int(m_ex.sum()),
            "dmp_acc": float((tp_d + tn_d) / len(d)) if len(d) else np.nan,
            "dmp_prec": float(tp_d / (tp_d + fp_d)) if (tp_d + fp_d) else np.nan,
            "dmp_rec": float(tp_d / (tp_d + fn_d)) if (tp_d + fn_d) else np.nan,
            "dmp_log10_Dstar_r": r_d,
            "dmp_log10_Dstar_n": int(m_d.sum()),
        }

    # Balanced 8-horizon cohort suppression share across D/mu
    bal_fams = set(hl_cf.groupby("canonical_family_id")["D_over_mu"].nunique().loc[lambda s: s == 8].index)
    hl_bal = hl_cf[hl_cf["canonical_family_id"].isin(bal_fams)]
    bal_curve = {
        str(d_val): float((grp["obs_effect"] > 0).mean())
        for d_val, grp in hl_bal.groupby("D_over_mu")
    }

    results["horizon_crossovers"] = {
        "legacy_113_streams": _hc_stats(hc_df),
        "canonical_families": _hc_stats(hc_cf),
        "balanced_8horizon_canonical_n_families": int(len(bal_fams)),
        "balanced_8horizon_suppression_share_by_D": bal_curve,
        "ladder_exact2hop_r_canonical": _corr_pair(hl_cf["pred_exact_2hop"].values, hl_cf["obs_effect"].values),
        "ladder_dmp_r_canonical": _corr_pair(hl_cf["pred_dmp"].values, hl_cf["obs_effect"].values),
    }
    table_rows.append({
        "analysis": "Horizon crossover log10(D*) (DMP)",
        "metric": "Pearson r",
        "legacy_unit": f"{results['horizon_crossovers']['legacy_113_streams']['dmp_log10_Dstar_n']} streams",
        "legacy_value": round(results["horizon_crossovers"]["legacy_113_streams"]["dmp_log10_Dstar_r"], 3),
        "canonical_unit": f"{results['horizon_crossovers']['canonical_families']['dmp_log10_Dstar_n']} families",
        "canonical_value": round(results["horizon_crossovers"]["canonical_families"]["dmp_log10_Dstar_r"], 3),
    })

    # ------------------------------------------------------------------
    # 5. Experiment 1 — Alternative Reference Models (160 vs 107 vs 78 resolution!)
    # ------------------------------------------------------------------
    exp1 = attach(pd.read_csv(data_dir / "exp1_alt_reference_models.csv"))
    # Reaggregate onto BOTH canonical_family_id (78 short / 44 long) AND legacy_curated_family (107 / 55) AND legacy_analysis_family (160 / 77)
    exp1_rows = []
    for ref_m in sorted(exp1["ref_model"].unique()):
        sub_r = exp1[exp1["ref_model"] == ref_m]
        for label_unit, gcol in [
            ("legacy_streams", "dataset_id"),
            ("legacy_analysis_family", "legacy_analysis_family"),
            ("legacy_curated_family", "legacy_curated_family"),
            ("canonical_family_id", "canonical_family_id"),
        ]:
            # Primary benchmark evaluation: D/mu = 10, p = 0.20, AND pooled all (D, p)
            for slice_name, sl in [("D10_p020", sub_r[(sub_r["d_over_mu"] == 10.0) & (sub_r["p"] == 0.20)]), ("all_DxP", sub_r)]:
                agg = sl.groupby([gcol, "d_over_mu", "p"], as_index=False).agg(
                    obs_dln_r1=("obs_dln_r1", "mean"),
                    pred_dln_n2=("pred_dln_n2", "mean"),
                    pred_dln_master=("pred_dln_master", "mean"),
                    pred_dln_dmp=("pred_dln_dmp", "mean"),
                    delta_B=("delta_B", "mean"),
                    dln_M=("dln_M", "mean"),
                    obs_dln_eff_r1=("obs_dln_eff_r1", "mean"),
                    pred_dln_local_e1=("pred_dln_local_e1", "mean"),
                    dom_any=("dominance_class", lambda s: float(np.mean(s.isin(["orig_dominates_all_m", "ref_dominates_all_m"])))),
                )
                c_n2 = _corr_pair(agg["pred_dln_n2"].values, agg["obs_dln_r1"].values)
                c_ms = _corr_pair(agg["pred_dln_master"].values, agg["obs_dln_r1"].values)
                c_dmp = _corr_pair(agg["pred_dln_dmp"].values, agg["obs_dln_r1"].values)
                c_b = _corr_pair(agg["delta_B"].values, agg["obs_dln_r1"].values)
                c_vol = _corr_pair(agg["dln_M"].values, agg["obs_dln_r1"].values)
                exp1_rows.append({
                    "ref_model": ref_m,
                    "unit_definition": label_unit,
                    "slice": slice_name,
                    "n_units": int(agg[gcol].nunique()),
                    "n_evals": int(len(agg)),
                    "r_exact_2hop": c_n2["pearson_r"],
                    "r_master": c_ms["pearson_r"],
                    "r_dmp": c_dmp["pearson_r"],
                    "r_delta_B": c_b["pearson_r"],
                    "r_volume_dlnM": c_vol["pearson_r"],
                    "sign_acc_dmp": c_dmp["sign_acc"],
                    "dominance_share": float(agg["dom_any"].mean()),
                })
    exp1_summary_df = pd.DataFrame(exp1_rows)
    exp1_summary_df.to_csv(data_dir / "atlas_definitive_exp1_canonical.csv", index=False)

    e1_can_all = exp1_summary_df[(exp1_summary_df["unit_definition"] == "canonical_family_id") & (exp1_summary_df["slice"] == "all_DxP")]
    e1_leg_all = exp1_summary_df[(exp1_summary_df["unit_definition"] == "legacy_curated_family") & (exp1_summary_df["slice"] == "all_DxP")]
    results["exp1_alternative_references"] = {
        "canonical_family_all_DxP": e1_can_all.to_dict("records"),
        "legacy_curated_all_DxP": e1_leg_all.to_dict("records"),
        "canonical_family_D10_p020": exp1_summary_df[
            (exp1_summary_df["unit_definition"] == "canonical_family_id") & (exp1_summary_df["slice"] == "D10_p020")
        ].to_dict("records"),
    }
    for _, er in e1_can_all.iterrows():
        leg_match = e1_leg_all[e1_leg_all["ref_model"] == er["ref_model"]].iloc[0]
        table_rows.append({
            "analysis": f"Alt reference: {er['ref_model']} (DMP r, all DxP)",
            "metric": "Pearson r",
            "legacy_unit": f"{int(leg_match['n_units'])} cur-fams",
            "legacy_value": round(float(leg_match["r_dmp"]), 3),
            "canonical_unit": f"{int(er['n_units'])} can-fams",
            "canonical_value": round(float(er["r_dmp"]), 3),
        })

    # ------------------------------------------------------------------
    # 6. Region-specific spreading responses & strict OOS + LODO refit on definitive UMAP!
    # ------------------------------------------------------------------
    umap_def = pd.read_csv(data_dir / "atlas_definitive_umap_consensus.csv")
    char_def = pd.read_csv(data_dir / "atlas_definitive_structural_descriptors.csv")
    # Merge canonical spreading target eff_casc1 at D=10mu onto definitive UMAP families
    sp10 = tw_cf[tw_cf["deadline_mult"] == 10.0][
        ["canonical_family_id", "eff_casc1", "pred_N2_exact", "S_minus_B", "burstiness"]
    ].copy()
    dom10_m = dom_10.groupby("canonical_family_id", as_index=False).agg(dL_m1=("dL_m1", "mean"))
    dyn_df = umap_def.merge(sp10, on="canonical_family_id", how="inner")
    dyn_df = dyn_df.merge(dom10_m, on="canonical_family_id", how="left")
    dyn_df = dyn_df.merge(
        char_def[["canonical_family_id", "F1_simultaneity", "F2_iet_burstiness", "F4_iet_cv", "F3_weibull_kappa"]],
        on="canonical_family_id",
        how="left",
    )
    dyn_df["nodes"] = dyn_df["primary_nodes_full"].astype(float)
    dyn_df = dyn_df.dropna(subset=["eff_casc1"]).reset_index(drop=True)

    # Region-level spreading profile on the definitive UMAP regions
    reg_spread = []
    for rid, grp in dyn_df.groupby("definitive_region_id", sort=True):
        reg_spread.append({
            "definitive_region_id": int(rid),
            "n_spreading_families": int(len(grp)),
            "median_delta_sp": float(grp["eff_casc1"].median()),
            "iqr_delta_sp": [float(grp["eff_casc1"].quantile(0.25)), float(grp["eff_casc1"].quantile(0.75))],
            "frac_suppressed": float((grp["eff_casc1"] > 0).mean()),
            "median_S_minus_B": float(grp["S_minus_B"].median()),
        })

    # Kruskal-Wallis test across definitive regions
    kw_groups = [g["eff_casc1"].values for _, g in dyn_df.groupby("definitive_region_id") if len(g) >= 2]
    kw_stat, kw_p = stats.kruskal(*kw_groups) if len(kw_groups) >= 2 else (np.nan, np.nan)

    # Strict 10x repeated 5-fold OOS CV + Strict Leave-One-Domain-Out (LODO) with FULL refit!
    K_def = int(umap_def["definitive_region_id"].nunique())
    y_all = dyn_df["eff_casc1"].values.astype(float)
    TIMING_DEF = ["F1_simultaneity", "F2_iet_burstiness", "F4_iet_cv", "F3_weibull_kappa"]
    MECH_DEF = ["S_minus_B", "pred_N2_exact", "dL_m1"]

    def _design(mid: str, d_tr: pd.DataFrame, d_te: pd.DataFrame, Xs_tr: np.ndarray, Xs_te: np.ndarray, r_tr: np.ndarray, r_te: np.ndarray):
        lN_tr = np.log10(np.maximum(d_tr["nodes"].values, 2.0)).reshape(-1, 1)
        lN_te = np.log10(np.maximum(d_te["nodes"].values, 2.0)).reshape(-1, 1)
        if mid == "M1_network_size":
            sc = StandardScaler().fit(lN_tr)
            return sc.transform(lN_tr), sc.transform(lN_te)
        if mid == "M2_conventional_timing":
            Xt_tr = d_tr[TIMING_DEF].astype(float).copy()
            Xt_te = d_te[TIMING_DEF].astype(float).copy()
            for c in TIMING_DEF:
                med = float(Xt_tr[c].median()) if np.isfinite(Xt_tr[c].median()) else 0.0
                Xt_tr[c] = Xt_tr[c].fillna(med)
                Xt_te[c] = Xt_te[c].fillna(med)
            sc = StandardScaler().fit(Xt_tr.values)
            return sc.transform(Xt_tr.values), sc.transform(Xt_te.values)
        if mid == "M3_nine_structural":
            return Xs_tr, Xs_te
        ohe = OneHotEncoder(sparse_output=False, handle_unknown="ignore")
        R_tr = ohe.fit_transform(r_tr.reshape(-1, 1))
        R_te = ohe.transform(r_te.reshape(-1, 1))
        if mid == "M4_definitive_regions":
            return R_tr, R_te
        if mid == "M5_size_plus_regions":
            sc = StandardScaler().fit(lN_tr)
            return np.hstack([sc.transform(lN_tr), R_tr]), np.hstack([sc.transform(lN_te), R_te])
        if mid == "M6_structural_plus_regions":
            return np.hstack([Xs_tr, R_tr]), np.hstack([Xs_te, R_te])
        if mid == "M7_mechanistic_curvature":
            Xm_tr = d_tr[MECH_DEF].astype(float).copy()
            Xm_te = d_te[MECH_DEF].astype(float).copy()
            for c in MECH_DEF:
                med = float(Xm_tr[c].median()) if np.isfinite(Xm_tr[c].median()) else 0.0
                Xm_tr[c] = Xm_tr[c].fillna(med)
                Xm_te[c] = Xm_te[c].fillna(med)
            sc = StandardScaler().fit(Xm_tr.values)
            return sc.transform(Xm_tr.values), sc.transform(Xm_te.values)
        raise ValueError(mid)

    model_ids = [
        "M1_network_size",
        "M2_conventional_timing",
        "M3_nine_structural",
        "M4_definitive_regions",
        "M5_size_plus_regions",
        "M6_structural_plus_regions",
        "M7_mechanistic_curvature",
    ]
    reg_dyn_rows = []

    # 1) Strict 10x 5-fold CV (full preprocessing + graph Leiden consensus + kNN region voting inside each fold!)
    preds_5f: dict[str, list[np.ndarray]] = {m: [] for m in model_ids}
    for rep in range(10):
        kf = KFold(n_splits=5, shuffle=True, random_state=SEED + rep * 37)
        rep_preds = {m: np.full(len(dyn_df), np.nan) for m in model_ids}
        for tr_i, te_i in kf.split(dyn_df):
            d_tr, d_te = dyn_df.iloc[tr_i], dyn_df.iloc[te_i]
            Xs_tr, _ = build_representation(d_tr, "A_original")
            Xs_te, _ = build_representation(d_te, "A_original", fit_frame=d_tr)
            k_f = [min(10, len(d_tr) - 2), min(15, len(d_tr) - 2)]
            _, Z_tr, _, _ = run_consensus_clustering(Xs_tr, k_f, [0.8, 1.0, 1.2], 5, base_seed=SEED + rep)
            r_tr = fcluster(Z_tr, t=min(K_def, len(d_tr) - 2), criterion="maxclust")
            r_te = assign_oos_regions_weighted_knn(Xs_tr, r_tr, Xs_te, k=min(10, len(d_tr) - 1))
            for mid in model_ids:
                Xtr, Xte = _design(mid, d_tr, d_te, Xs_tr, Xs_te, r_tr, r_te)
                rep_preds[mid][te_i] = Ridge(alpha=5.0).fit(Xtr, y_all[tr_i]).predict(Xte)
        for mid in model_ids:
            preds_5f[mid].append(rep_preds[mid])

    for mid in model_ids:
        ms = [eval_metrics(y_all, p) for p in preds_5f[mid]]
        reg_dyn_rows.append({
            "protocol": "strict_oos_5fold_x10",
            "model": mid,
            "n_canonical_families": int(len(dyn_df)),
            "pearson_r": float(np.mean([m["pearson_r"] for m in ms])),
            "spearman_rho": float(np.mean([m["spearman_rho"] for m in ms])),
            "mae": float(np.mean([m["mae"] for m in ms])),
            "rmse": float(np.mean([m["rmse"] for m in ms])),
            "r2": float(np.mean([m["r2"] for m in ms])),
            "sign_accuracy": float(np.mean([m["sign_accuracy"] for m in ms])),
        })

    # 2) Strict Leave-One-Domain-Out (LODO) full refit
    lodo_preds = {m: np.full(len(dyn_df), np.nan) for m in model_ids}
    doms = dyn_df["canonical_domain"].values
    for dom in sorted(np.unique(doms)):
        te_i = np.where(doms == dom)[0]
        tr_i = np.where(doms != dom)[0]
        if len(tr_i) < 15 or len(te_i) == 0:
            continue
        d_tr, d_te = dyn_df.iloc[tr_i], dyn_df.iloc[te_i]
        Xs_tr, _ = build_representation(d_tr, "A_original")
        Xs_te, _ = build_representation(d_te, "A_original", fit_frame=d_tr)
        k_f = [min(10, len(d_tr) - 2), min(15, len(d_tr) - 2)]
        _, Z_tr, _, _ = run_consensus_clustering(Xs_tr, k_f, [0.8, 1.0, 1.2], 5, base_seed=SEED + 999)
        r_tr = fcluster(Z_tr, t=min(K_def, len(d_tr) - 2), criterion="maxclust")
        r_te = assign_oos_regions_weighted_knn(Xs_tr, r_tr, Xs_te, k=min(10, len(d_tr) - 1))
        for mid in model_ids:
            Xtr, Xte = _design(mid, d_tr, d_te, Xs_tr, Xs_te, r_tr, r_te)
            lodo_preds[mid][te_i] = Ridge(alpha=5.0).fit(Xtr, y_all[tr_i]).predict(Xte)

    for mid in model_ids:
        m = eval_metrics(y_all, lodo_preds[mid])
        reg_dyn_rows.append({
            "protocol": "strict_lodo_full_refit",
            "model": mid,
            "n_canonical_families": int(m["n"]),
            "pearson_r": m["pearson_r"],
            "spearman_rho": m["spearman_rho"],
            "mae": m["mae"],
            "rmse": m["rmse"],
            "r2": m["r2"],
            "sign_accuracy": m["sign_accuracy"],
        })

    reg_dyn_df = pd.DataFrame(reg_dyn_rows)
    reg_dyn_df.to_csv(data_dir / "atlas_definitive_region_dynamics.csv", index=False)

    results["definitive_region_dynamics"] = {
        "n_canonical_families_with_spreading_and_umap": int(len(dyn_df)),
        "n_domains_in_lodo": int(dyn_df["canonical_domain"].nunique()),
        "kruskal_wallis_stat": float(kw_stat),
        "kruskal_wallis_p": float(kw_p),
        "region_profiles": reg_spread,
        "prediction_benchmarks": reg_dyn_rows,
    }

    pd.DataFrame(table_rows).to_csv(data_dir / "atlas_definitive_stage3_table.csv", index=False)
    with open(data_dir / "atlas_definitive_stage3_dynamics_summary.json", "w") as f:
        json.dump(results, f, indent=2)

    print(f"[Stage 3] ALL DONE in {time.time()-t0:.1f}s!", flush=True)
    print(pd.DataFrame(table_rows).to_string(index=False))
    print("\n=== Definitive Region Dynamics (Strict OOS 5-fold & LODO) ===")
    print(reg_dyn_df.to_string(index=False))
    return results


if __name__ == "__main__":
    run_stage3()
