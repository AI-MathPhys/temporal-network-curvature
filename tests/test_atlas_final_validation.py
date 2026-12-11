"""Unit & integrity tests for the Final Atlas Validation & Consolidation Programme (Tasks 1-9)."""
from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import pandas as pd

REPO_ROOT = Path(__file__).resolve().parents[1]
DATA = REPO_ROOT / "data"


def test_task1_hierarchical_dedup_sensitivity():
    p = DATA / "val1_hierarchical_dedup_sensitivity.json"
    assert p.exists()
    obj = json.loads(p.read_text())
    rows = obj["rows"]
    assert len(rows) >= 25
    by_key = {(r["outcome"], r["metric"]): r for r in rows}
    # Qualitative stability across Mirror, Strict Canonical & Hierarchical
    for key in [
        ("4_rank_tail_dominance", "share_process_independent_D10"),
        ("6_spreading_prediction", "pearson_r_dmp"),
        ("7_certified_bounds", "agreement_among_certified"),
    ]:
        r = by_key[key]
        assert np.isfinite(r["mirror_est"]) and np.isfinite(r["canonical_est"]) and np.isfinite(r["hier_est"])
    assert by_key[("7_certified_bounds", "agreement_among_certified")]["canonical_est"] == 1.0
    assert by_key[("6_spreading_prediction", "pearson_r_dmp")]["hier_est"] > 0.95


def test_task2_eligibility_matrix_and_event_accounting():
    mat = pd.read_csv(DATA / "val2_canonical_eligibility_matrix.csv")
    audit = json.loads((DATA / "val2_event_accounting_audit.json").read_text())
    assert len(mat) == 289
    assert mat["canonical_family_id"].is_unique
    cv = audit["counts_verification"]
    assert cv["master_catalogue_records"] == 1541
    assert cv["strict_canonical_families"] == 289
    assert cv["locally_available_event_families"] == 176
    assert cv["without_local_event_arrays"] == 113
    assert cv["locally_available_event_families"] + cv["without_local_event_arrays"] == 289
    assert sum(audit["non_local_113_breakdown"].values()) == 113
    assert audit["non_local_113_breakdown"]["restricted_access_credentialed_dua"] == 3
    assert cv["propensity_qualified_families"] == 84
    assert cv["short_horizon_spreading_families"] == 77
    assert cv["long_horizon_spreading_families"] == 43


def test_task3_representative_block_sensitivity():
    obj = json.loads((DATA / "val3_representative_block_sensitivity.json").read_text())
    assert obj["n_multi_shard_canonical_families"] == 58
    assert obj["n_long_canonical_streams_tested"] >= 90
    assert obj["representative_sensitivity_vs_primary"]["longest"]["structural_I1_I9_median_rho"] > 0.95
    assert obj["block_and_budget_vs_first_80k"]["pos_densest"]["structural_I1_I9_median_rho"] > 0.90


def test_task4_individual_clocks_and_kappa_estimands():
    df = pd.read_csv(DATA / "val4_individual_clocks_fig1b.csv")
    obj = json.loads((DATA / "val4_clocks_and_kappa_estimands.json").read_text())
    assert len(df) == 176
    cg = obj["clock_groups"]
    assert 0.45 < cg["Animals"]["equal_family_weighted_median_of_medians"]["median"] < 0.70
    assert 0.55 < cg["Humans"]["equal_family_weighted_median_of_medians"]["median"] < 0.80
    assert cg["Automated_cyber_IoT_robotic"]["equal_family_weighted_median_of_medians"]["median"] < 0.80
    kr = obj["kappa_0p379_vs_0p884_reconciliation"]
    # Pooled raw MLE < median within-node MLE < within-node log-SD estimator
    all_c = kr["all_canonical_families_with_clocks"]
    assert all_c["E1b_pooled_raw_IET_weibull_mle_median"] < all_c["E2_median_within_node_weibull_mle_median"] < all_c["E3_median_within_node_logstd_median"]


def test_task5_propensity_sensitivity_and_flips():
    grid = pd.read_csv(DATA / "val5_propensity_sensitivity_grid.csv")
    sel = json.loads((DATA / "val5_propensity_selection_audit.json").read_text())
    assert len(grid) >= 90
    assert sel["n_evaluated"] == 176
    assert sel["n_qualified"] == 84
    assert sel["n_excluded"] == 92
    assert sum(sel["exclusion_breakdown_92"].values()) == 92
    # Exact 3x3 transition matrix reconciling 11->5 additive and 7 total flips
    tm = sel["higher_order_deg1_to_degk_transition_matrix"]
    assert sum(tm["additive"].values()) == 11
    assert tm["additive"]["additive"] == 5
    flips = (
        tm["additive"]["inconclusive"]
        + tm["additive"]["multiplicative"]
        + tm["inconclusive"]["additive"]
        + tm["inconclusive"]["multiplicative"]
        + tm["multiplicative"]["additive"]
        + tm["multiplicative"]["inconclusive"]
    )
    assert flips == 7
    cap5k = [c for c in sel["cap_sensitivity"] if c["max_candidates"] == 5000][0]
    assert cap5k["class_agreement_vs_cap2000"] == 1.0


def test_task6_structural_controls_and_three_operators():
    obj = json.loads((DATA / "val6_structural_controls_full.json").read_text())
    # Verify algebraic identity: dropping I8 (<med) and I9 (>med) preserves exact middle order statistic I3 = 0.9680
    s_all = obj["individual_median_verification"]["bin_2mu_raw_struct_all_sorted"]
    s_7 = obj["individual_median_verification"]["bin_2mu_raw_struct_excl_I8I9_sorted"]
    assert s_all[4][0] == "I3_active_core_ratio"
    assert s_7[3][0] == "I3_active_core_ratio"
    assert abs(s_all[4][1] - s_7[3][1]) < 1e-12
    # Verify Op1 exact invariance for I2..I9 vs empirical Op2 vs Op3
    ops = obj["three_observation_operators_summary"]
    assert ops["op1_round_nomerge_2mu"]["struct_excl_I8I9_med_rho"] == 1.0
    assert ops["op2_round_clip_2mu"]["struct_excl_I8I9_med_rho"] > 0.95
    assert ops["op3_bin_union_2mu"]["struct_excl_I8I9_med_rho"] < 0.80
    # Verify equal-domain-weighted gap CI excludes zero at bin_2mu
    ed = obj["paired_bootstrap_controls"]["bin_2mu"]["equal_domain_weighted_n_ge_5"]
    assert ed["mean_domain_gap_ci95"][0] > 0.15


def test_task7_matched_umap_comparison():
    df = pd.read_csv(DATA / "val7_matched_umap_comparison.csv")
    obj = json.loads((DATA / "val7_matched_umap_comparison.json").read_text())
    assert set(df["population"].unique()) == {
        "A_legacy481_original",
        "B_legacy481_harmonized",
        "C_mirror_dedup_harmonized",
        "D_canonical_harmonized",
        "E_canonical_size_adjusted",
    }
    assert obj["populations_summary"]["D_canonical_harmonized"]["n_systems"] == 169
    assert obj["populations_summary"]["E_canonical_size_adjusted"]["n_systems"] == 169


def test_task8_twelve_models_exact_agg_and_mcmc():
    b12 = pd.read_csv(DATA / "val8_12model_dynamical_benchmark.csv")
    lodo = b12[b12["protocol"] == "strict_lodo_all_domains"].set_index("model_id")
    assert len(lodo) == 12
    assert (lodo["n"] == 77).all()
    assert lodo.loc["M12_unfitted_dmp", "pearson_r"] > 0.95
    assert lodo.loc["M10_unfitted_cap4_continuation", "pearson_r"] > 0.85
    assert lodo.loc["M9_unfitted_exact_2hop", "pearson_r"] > 0.80
    assert lodo.loc["M2_conventional_timing", "pearson_r"] < 0.15

    v8 = json.loads((DATA / "val8_exact_aggregation_and_mcmc_audit.json").read_text())
    assert v8["exact_volume_weighted_rank_spectrum"]["exact_vol_weighted_abel_median_abs_err"] < 1e-14
    assert v8["exact_aggregated_reach_sandwich"]["sandwich_violations_exact_family_mean_within_3se_mc"] == 0
    assert v8["exact_aggregated_reach_sandwich"]["exact_family_mean_agreement_frac"] == 1.0
    assert v8["exp1_mcmc_chain_length_mixing_audit"]["node_lifetime"]["median_abs_diff_L1_1x_vs_20x"] < 0.01


def test_task9_coarsening_and_neuropixels():
    v9a = json.loads((DATA / "val9_coarsening_confirmatory.json").read_text())
    v9b = json.loads((DATA / "val9_neuropixels_confirmatory.json").read_text())
    assert v9a["contraction_tests"]["all_multiscale_families"]["wilcoxon_p_two_sided"] < 0.01
    assert v9a["heldout_5fold_cv_curves"]["raw_scale_all_81_families"]["paired_family_mse_tests"]["rational_vs_exponential"]["wilcoxon_p_two_sided"] < 0.01
    assert v9b["n_sessions_valid"] == 20
    assert v9b["n_unique_animals"] == 19
    rb = v9b["contrasts_animal_clustered"]["real_minus_surrogate_B_rate"]
    assert rb["n_bins_holm_wilcoxon_lt_0p05"] >= 4
    assert rb["n_bins_simul_band_excludes_zero"] >= 4
    assert rb["omnibus_rademacher_max_t_p"] < 0.01
    for ph in v9b["bin_origin_phase_sensitivity"].values():
        assert ph["n_bins_holm_lt_0p05"] >= 4


def test_no_personal_paths_in_val_outputs():
    import re
    pat = re.compile(r"/usr/local/google/home/|/google/src/|/Users/|C:\\\\Users\\\\")
    for p in sorted(DATA.glob("val*.*")):
        txt = p.read_text(errors="ignore")
        assert not pat.search(txt), f"Local path leak in {p.name}"
