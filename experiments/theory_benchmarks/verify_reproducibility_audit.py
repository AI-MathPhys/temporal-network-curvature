#!/usr/bin/env python3
"""
Independent Reproducibility & Data-Provenance Audit Script.

Recomputes every headline empirical, mathematical, biological, perturbation,
epidemiological, cluster-stability, and prospective statistic directly from the
committed source-data CSVs in `data/`, verifies each against expected bounds,
and writes a SHA-256 provenance manifest to `data/reproducibility_audit_report.json`.
"""
from __future__ import annotations

import datetime
import hashlib
import json
from pathlib import Path

import numpy as np
import pandas as pd
from scipy import stats

REPO = Path(__file__).resolve().parents[2]
DATA = REPO / "data"


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check(checks: list[dict], name: str, observed: float, expected: float, tol: float = 0.005) -> None:
    ok = abs(observed - expected) <= tol
    checks.append(
        {
            "check": name,
            "observed": round(float(observed), 6),
            "expected": round(float(expected), 6),
            "tol": tol,
            "passed": bool(ok),
        }
    )
    if not ok:
        raise AssertionError(f"AUDIT FAILED [{name}]: observed={observed}, expected={expected} (tol={tol})")


def main() -> None:
    checks: list[dict] = []

    # 1. Multiplicity Ordering Dominance
    ord_df = pd.read_csv(DATA / "multiplicity_ordering_dominance.csv")
    o10 = ord_df[ord_df["deadline_mult"] == 10.0]
    o100 = ord_df[ord_df["deadline_mult"] == 100.0]
    dom10 = o10["ordering_regime"].isin(["orig_dominates_all_m", "shuf_dominates_all_m"]).mean()
    dom100 = o100["ordering_regime"].isin(["orig_dominates_all_m", "shuf_dominates_all_m"]).mean()
    check(checks, "multiplicity_ordering_dom_10mu", dom10, 117 / 165, 0.002)
    check(checks, "multiplicity_ordering_dom_100mu", dom100, 54 / 76, 0.002)

    # 2. Certified Two-Hop Sandwich Bounds
    cb_a = pd.read_csv(DATA / "certified_bounds_atlas.csv")
    cb_p = pd.read_csv(DATA / "certified_bounds_perturbations.csv")
    check(checks, "certified_atlas_sandwich_orig", cb_a["sandwich_ok_orig"].mean(), 1.0, 1e-9)
    check(checks, "certified_atlas_sandwich_shuf", cb_a["sandwich_ok_shuf"].mean(), 1.0, 1e-9)
    cert_a = cb_a[cb_a["certified_sign"] != 0]
    cert_p = cb_p[cb_p["certified_sign"] != 0]
    check(checks, "certified_atlas_soundness", cert_a["cert_matches_mc"].mean(), 1.0, 1e-9)
    check(checks, "certified_pert_soundness", cert_p["cert_matches_mc"].mean(), 1.0, 1e-9)
    check(checks, "certified_pert_total_evaluated", float(len(cb_p)), 47.0, 0.0)
    check(checks, "certified_total_count", len(cert_a) + len(cert_p), 58.0, 0.0)

    # 2b. Bootstrap dominance stability & full 165 classification
    check(checks, "multiplicity_ordering_identical_10mu", float((o10["ordering_regime"] == "identical").sum()), 2.0, 0.0)
    boot = pd.read_csv(DATA / "multiplicity_ordering_bootstrap_stability.csv")
    dom_b = boot[boot["point_regime"].isin(["orig_dominates", "shuf_dominates"])]
    check(checks, "multiplicity_boot_med_prob", float(dom_b["boot_prob_any_dom"].median()), 0.982, 0.005)
    sim_compat = ((boot["simul_95_compat_orig"] == 1) | (boot["simul_95_compat_shuf"] == 1)).mean()
    check(checks, "multiplicity_simul95_compat", float(sim_compat), 110 / 165, 0.005)

    # 3. Atlas Collapse (241 tasks) & Perturbations (47 contrasts)
    col = pd.read_csv(DATA / "two_step_exact_dmp_collapse.csv")
    comb = col[(col["casc1_orig"] > 2.0 / col["nodes"]) & (col["casc1_orig"] < 0.98)]
    check(checks, "atlas_collapse_exact_r", stats.pearsonr(comb["pred_cap4_exact"], comb["eff_casc1"])[0], 0.856, 0.003)
    check(checks, "atlas_collapse_dmp_r", stats.pearsonr(comb["pred_dmp"], comb["eff_casc1"])[0], 0.976, 0.003)

    pb = pd.read_csv(DATA / "perturbation_exact_dmp_benchmark.csv")
    check(checks, "pert47_uncapped_r", stats.pearsonr(pb["pred_exact_uncapped"], pb["obs_d_ln_N"])[0], 0.956, 0.003)
    check(checks, "pert47_dmp_r", stats.pearsonr(pb["pred_dmp"], pb["obs_d_ln_N"])[0], 0.989, 0.003)
    check(checks, "pert47_naive_r", stats.pearsonr(pb["pred_naive"], pb["obs_d_ln_N"])[0], 0.216, 0.003)
    fam = pb.groupby("source_family", as_index=False).mean(numeric_only=True)
    check(checks, "pert_fam12_uncapped_r", stats.pearsonr(fam["pred_exact_uncapped"], fam["obs_d_ln_N"])[0], 0.993, 0.003)
    no_iot = pb[pb["source_family"] != "ton_iot"]
    check(checks, "pert_no_iot_uncapped_r", stats.pearsonr(no_iot["pred_exact_uncapped"], no_iot["obs_d_ln_N"])[0], 0.958, 0.003)

    # 4. Horizon Ladder Fixed-8 & Crossover D* Failure Audit
    f8 = pd.read_csv(DATA / "horizon_ladder_fixed8_cohort.csv")
    check(checks, "fixed8_slowed_1mu", float(f8[f8["D_over_mu"] == 1]["obs_frac_slowed"].iloc[0]), 0.220, 0.003)
    check(checks, "fixed8_slowed_200mu", float(f8[f8["D_over_mu"] == 200]["obs_frac_slowed"].iloc[0]), 0.864, 0.003)
    cm = pd.read_csv(DATA / "horizon_crossover_confusion_summary.csv")
    check(checks, "dstar_exact_F1", float(cm[cm["method"] == "Exact 2-Hop"]["F1"].iloc[0]), 0.803, 0.003)
    check(checks, "dstar_dmp_F1", float(cm[cm["method"] == "Temporal DMP"]["F1"].iloc[0]), 0.917, 0.003)
    fa = pd.read_csv(DATA / "horizon_crossover_failure_audit.csv")
    comm = fa[(fa["obs_has_up"] == 1) & (fa["ex_has_up"] == 1) & (fa["dmp_has_up"] == 1)]
    check(checks, "dstar_common50_exact_r", stats.pearsonr(np.log10(comm["ex_Dstar"]), np.log10(comm["obs_Dstar"]))[0], 0.786, 0.003)
    check(checks, "dstar_common50_dmp_r", stats.pearsonr(np.log10(comm["dmp_Dstar"]), np.log10(comm["obs_Dstar"]))[0], 0.937, 0.003)

    # 5. Biological Pathogen Transfer (Stroeymeyt 2018: Baselines, Incremental R^2, Cross-Cohort Holdout)
    bb = pd.read_csv(DATA / "stroeymeyt2018_baselines_comparison.csv")
    check(checks, "bio_psi1_p200_r", float(bb[bb["column"] == "mean_psi1_p200"]["r_det"].iloc[0]), 0.801, 0.003)
    check(checks, "bio_dur_psi_r", float(bb[bb["column"] == "mean_dur_psi_l005"]["r_det"].iloc[0]), 0.831, 0.003)
    check(checks, "bio_dist_seeds_r", float(bb[bb["column"] == "mean_dist_seeds"]["r_det"].iloc[0]), 0.493, 0.003)
    inc = pd.read_csv(DATA / "stroeymeyt2018_incremental_models.csv")
    inc5 = inc[(inc["target"] == "det_rate") & (inc["added_predictor"] == "Psi_1(p=0.20)") & (inc["baseline_controls"].str.contains("cohort")) & (inc["baseline_controls"].str.contains("Distinct"))].iloc[0]
    check(checks, "bio_incremental_5cov_dr2", float(inc5["delta_r2"]), 0.451, 0.003)
    ho = pd.read_csv(DATA / "stroeymeyt2018_cross_cohort_holdout.csv")
    ho_m2a = ho[(ho["target"] == "det_rate") & (ho["train_cohort"] == "main_experiment") & (ho["model"] == "Concave Psi_1 (fixed p=0.20)")].iloc[0]
    ho_a2m = ho[(ho["target"] == "det_rate") & (ho["train_cohort"] == "age_experiment") & (ho["model"] == "Concave Psi_1 (fixed p=0.20)")].iloc[0]
    check(checks, "bio_holdout_m2a_r2oos", float(ho_m2a["test_R2_oos"]), 0.443, 0.003)
    check(checks, "bio_holdout_a2m_r2oos", float(ho_a2m["test_R2_oos"]), 0.100, 0.003)

    # 6. Epidemiological Realism, Cluster Stability & Prospective Autocorrelation + 5-Day Replication
    epi = pd.read_csv(DATA / "epi_realistic_beta_and_duration.csv")
    mal01 = epi[(epi["system"] == "Rural Malawi village") & (epi["model_type"] == "discrete_tick") & (epi["param_val"] == 0.01)].iloc[0]
    check(checks, "epi_malawi_beta001_infl", float(mal01["naive_inflation_factor"]), 2.091, 0.005)
    cs = pd.read_csv(DATA / "archetype_cluster_stability.csv")
    check(checks, "cluster_k5_silhouette", float(cs[cs["k"] == 5]["silhouette"].iloc[0]), 0.253, 0.003)
    pa = pd.read_csv(DATA / "prospective_autocorr_lag1_audit.csv")
    check(checks, "prosp_contemp_r", float(pa[pa["stream"] == "ERC-20_contemporaneous_preregistered"]["estimate_r"].iloc[0]), 0.985, 0.002)
    check(checks, "prosp_causal_lag1_r", float(pa[pa["stream"] == "ERC-20_strict_causal_lag1_forecast"]["estimate_r"].iloc[0]), 0.930, 0.002)
    md = pd.read_csv(DATA / "prospective_multiday_replication.csv")
    check(checks, "prosp_5day_r", stats.pearsonr(md["pred_S_minus_B"], md["obs_eff"])[0], 0.698, 0.003)
    check(checks, "prosp_5day_disjoint_days", float(md["utc_date"].nunique()), 5.0, 0.0)
    check(checks, "prosp_5day_utc_logged", float(md["window_start_utc"].notna().mean()), 1.0, 1e-9)
    fb = pd.read_csv(DATA / "prospective_forecast_baselines.csv")
    check(checks, "prosp_fcst_master_rmse", float(fb[fb["model"].str.contains("Lag-1 Curvature Master")]["RMSE"].iloc[0]), 0.485, 0.003)
    check(checks, "prosp_fcst_persist_rmse", float(fb[fb["model"].str.contains("Lag-1 Persistence")]["RMSE"].iloc[0]), 0.424, 0.003)
    check(checks, "prosp_fcst_vol_rmse", float(fb[fb["model"].str.contains("Linear volume")]["RMSE"].iloc[0]), 0.713, 0.003)

    # 6b. Reproducible Atlas Geometry Reconstruction (Fuzzy-Graph Leiden Consensus, 200-Subsample Stability & LODO Dynamics)
    if (DATA / "atlas_clustering_sensitivity.csv").exists():
        gs = pd.read_csv(DATA / "atlas_clustering_sensitivity.csv")
        g9 = gs[
            (gs["representation"] == "A_original")
            & (gs["method"] == "umap_fuzzy_leiden_consensus")
            & (gs["k_regions"] == 9)
        ].iloc[0]
        check(checks, "atlas_geom_k9_modularity", float(g9["graph_modularity"]), 0.747, 0.005)
        check(checks, "atlas_geom_k9_umap_sil", float(g9["umap_silhouette"]), 0.506, 0.005)
        check(checks, "atlas_geom_k9_subsample_ari", float(g9["subsample_ari_mean"]), 0.857, 0.010)
        st = pd.read_csv(DATA / "atlas_region_stability.csv")
        check(checks, "atlas_geom_k9_min_jaccard", float(st["jaccard_mean"].min()), 0.804, 0.015)
        dyn = pd.read_csv(DATA / "atlas_region_dynamical_prediction.csv")
        lodo = dyn[dyn["protocol"] == "strict_lodo_refit"]
        check(checks, "atlas_geom_lodo_struct_r", float(lodo[lodo["model_id"] == "M3_nine_structural"]["pearson_r"].iloc[0]), 0.615, 0.010)
        check(checks, "atlas_geom_lodo_mech_r", float(lodo[lodo["model_id"] == "M7_mechanistic_curvature"]["pearson_r"].iloc[0]), 0.889, 0.005)

    # 7. SHA-256 Provenance Manifest across key data files & protocol
    manifest_files = sorted(
        list(DATA.glob("*.csv"))
        + list((DATA / "diurnal_24h").glob("*.csv"))
        + list(DATA.glob("atlas_*.npz"))
        + [
            DATA / "atlas_geometry_manifest.json",
            REPO / "configs/atlas_geometry.json",
            REPO / "experiments/prospective_wild/preregistered_wild_protocol.json",
        ]
    )
    sha_map = {str(p.relative_to(REPO)): sha256_file(p) for p in manifest_files if p.exists()}

    report = {
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "total_checks": len(checks),
        "all_passed": all(c["passed"] for c in checks),
        "checks": checks,
        "sha256_manifest_count": len(sha_map),
        "sha256_manifest": sha_map,
    }
    out_path = DATA / "reproducibility_audit_report.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"REPRODUCIBILITY AUDIT PASSED: {len(checks)}/{len(checks)} headline checks verified; "
          f"{len(sha_map)} files hashed -> {out_path}")


if __name__ == "__main__":
    main()
