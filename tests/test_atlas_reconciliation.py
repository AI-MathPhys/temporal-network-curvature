"""Verification tests for the Definitive Atlas Reconciliation Programme (Stages 1-3)."""
from __future__ import annotations

import json
from pathlib import Path

import pandas as pd

REPO_ROOT = Path(__file__).resolve().parents[1]
DATA = REPO_ROOT / "data"


def test_stage1_catalogue_and_exact_crosswalk() -> None:
    cat = pd.read_csv(DATA / "atlas_definitive_catalogue.csv")
    fams = pd.read_csv(DATA / "atlas_definitive_families.csv")
    with open(DATA / "atlas_reconciliation_crosswalk.json") as f:
        cw = json.load(f)

    assert len(cat) == 1541
    assert len(fams) == 289
    assert fams["canonical_family_id"].is_unique
    assert not fams["canonical_family_id"].str.startswith("composite:").any()
    # Every canonical family has exactly one canonical_domain
    dom_per_fam = cat.groupby("canonical_family_id")["canonical_domain"].nunique()
    assert int(dom_per_fam.max()) == 1
    # Exact additive equality across all 10 domains & mutually exclusive strata
    bd = cw["definitive_family_breakdown"]
    assert bd["arithmetic_checks_passed"] is True
    assert sum(bd["all_canonical_families_by_domain"].values()) == 289
    assert sum(bd["all_canonical_families_by_stratum"].values()) == 289
    assert sum(bd["eligible_local_event_families_by_domain"].values()) == 176
    assert sum(bd["eligible_local_event_families_by_stratum"].values()) == 176
    # Crosswalk reconciles legacy 160 vs 107 -> 78 canonical
    s165 = cw["family_counts_by_definition"]["short_horizon_165_streams"]
    assert s165["legacy_analysis_family_count"] == 160
    assert s165["legacy_curated_family_count"] == 107
    assert s165["canonical_family_count"] == 78


def test_stage2a_characterization_umap_and_size_adjusted_stability() -> None:
    with open(DATA / "atlas_definitive_iet_summary.json") as f:
        iet = json.load(f)
    with open(DATA / "atlas_definitive_umap_summary.json") as f:
        umap_s = json.load(f)
    with open(DATA / "atlas_definitive_descriptor_stability_sensitivity.json") as f:
        stab = json.load(f)

    assert iet["n_characterized_ok"] == 172
    assert iet["n_missing_I1_I9"] == 0
    assert iet["higher_order_I6_I7_reconciliation"]["spearman_I6_comembership_vs_native_dyads"] > 0.90

    assert umap_s["n_canonical_umap_families"] == 169
    assert umap_s["missing_values_I1_I9"] == 0
    assert umap_s["selected_K_star"] == 8
    assert umap_s["selected_K_star_subsample_stability"]["subsample_ari_mean"] > 0.85

    assert stab["n_canonical_families"] == 157
    assert stab["domain_sum_verified"] == 157
    # Stability advantage survives excluding I8/I9 AND nonlinear spline log10(N) size adjustment
    spl_t = stab["size_adjusted_spline_logN"]["timing_F1_F8"]["bin_2mu"]["median_rho"]
    spl_s = stab["size_adjusted_spline_logN"]["structural_excl_marks_I1_I7"]["bin_2mu"]["median_rho"]
    assert spl_s > 0.90
    assert spl_s - spl_t > 0.40


def test_stage2b_degk_group_propensity_rg_and_neuropixels() -> None:
    with open(DATA / "atlas_definitive_group_propensity_summary.json") as f:
        gp = json.load(f)
    with open(DATA / "atlas_definitive_rg_collapse_summary.json") as f:
        rg = json.load(f)
    with open(DATA / "atlas_definitive_neuropixels_degk_summary.json") as f:
        npix = json.load(f)

    assert gp["exact_arithmetic_checks_passed"] is True
    ov = gp["overall_degree_k_homogeneous"]
    assert ov["evaluated"] == 176
    assert ov["qualified"] == 84
    assert ov["multiplicative"] + ov["additive"] + ov["inconclusive"] == 84
    assert sum(v["evaluated"] for v in gp["by_mutually_exclusive_stratum_degree_k"].values()) == 176
    assert sum(v["qualified"] for v in gp["by_mutually_exclusive_stratum_degree_k"].values()) == 84
    assert sum(v["evaluated"] for v in gp["by_canonical_domain_degree_k"].values()) == 176
    assert sum(v["qualified"] for v in gp["by_canonical_domain_degree_k"].values()) == 84

    assert rg["degree_k_exact"]["wilcoxon_p"] < 0.01
    assert rg["degree_k_exact"]["bursty_gt_poisson_mannwhitney_p"] < 0.02

    assert npix["n_sessions_recomputed_ok"] == 20
    assert npix["degk"]["real_gt_surB_2ms_count"] == 19
    assert npix["degk"]["real_minus_surB_2ms_wilcoxon_p"] < 1e-4
    assert npix["degk"]["drop_500_minus_2ms_real_wilcoxon_p"] < 0.005
    assert npix["degk"]["drop_500_minus_2ms_surA_wilcoxon_p"] < 0.005


def test_stage3_canonical_dynamics_and_lodo() -> None:
    with open(DATA / "atlas_definitive_stage3_dynamics_summary.json") as f:
        s3 = json.load(f)

    tw = s3["two_hop_dmp_and_certified_bounds"]
    assert tw["canonical_family_evals"]["dmp"]["pearson_r"] > 0.97
    assert tw["canonical_family_evals"]["exact_2hop"]["pearson_r"] > 0.82
    assert tw["certified_bounds_canonical"]["n_certified"] == 30
    assert tw["certified_bounds_canonical"]["agreement_frac"] == 1.0
    assert tw["certified_bounds_canonical"]["sandwich_violations"] == 0

    hc = s3["horizon_crossovers"]
    assert hc["canonical_families"]["dmp_acc"] > 0.94
    assert hc["balanced_8horizon_suppression_share_by_D"]["200.0"] > 0.80

    # LODO prediction hierarchy on definitive 8-region UMAP
    lodo = {
        r["model"]: r
        for r in s3["definitive_region_dynamics"]["prediction_benchmarks"]
        if r["protocol"] == "strict_lodo_full_refit"
    }
    assert lodo["M7_mechanistic_curvature"]["pearson_r"] > 0.80
    assert lodo["M4_definitive_regions"]["pearson_r"] > lodo["M2_conventional_timing"]["pearson_r"]
