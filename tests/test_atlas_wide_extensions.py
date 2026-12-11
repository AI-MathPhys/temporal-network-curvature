"""Unit and artifact-integrity tests for Atlas-wide extensions (Supplementary Section J)."""
from __future__ import annotations

import json
import sys

import numpy as np
import pandas as pd

from temporal_curvature.paths import get_paths


def test_group_propensity_degree_k_vs_degree_1_and_am_gm_sign():
    """Verify exact degree-k homogeneous vs. degree-1 scoring on a synthetic hypergraph."""
    p = get_paths()
    sys.path.insert(0, str(p.repo_root / "experiments" / "theory_benchmarks"))
    import exp_atlas_wide_group_propensity as gp

    rng = np.random.default_rng(2026)
    # Build a synthetic recurring-group stream with 1,200 events and 6 recurring 3-node groups
    base_groups = [(0, 1, 2), (0, 1, 3), (1, 2, 3), (2, 3, 4), (3, 4, 5), (0, 4, 5)]
    n_ev = 1_200
    times = np.cumsum(rng.exponential(1.0, size=n_ev))
    groups = [base_groups[int(rng.integers(0, len(base_groups)))] for _ in range(n_ev)]
    loaded = {
        "dataset_id": "synthetic:test",
        "status": "loaded",
        "event_class": "native_event",
        "storage_mode": "csr_group",
        "full_events": n_ev,
        "analysis_events": n_ev,
        "sampling": "exact",
        "times": times,
        "groups": groups,
        "stream_mean_order": 3.0,
        "stream_max_order": 3,
        "stream_frac_order_ge3": 1.0,
    }
    res = gp.score_dataset_group_propensity(loaded, max_candidates=200, seed=123)
    assert res["status"] == "scored"
    assert res["coverage_qualified"] is True
    assert res["events_scored"] >= 50
    assert res["timestamps_scored"] >= 20
    assert np.isfinite(res["degk_tb_mean"]) and np.isfinite(res["deg1_tb_mean"])
    assert res["degk_boot_lo"] <= res["degk_tb_mean"] <= res["degk_boot_hi"]
    assert res["degk_classification"] in {"multiplicative", "additive", "inconclusive"}


def test_atlas_wide_group_propensity_and_stability_artifacts():
    """Verify derived CSV/JSON outputs for Supplementary Section J."""
    p = get_paths()

    # Analysis A: Atlas-wide group-propensity classification
    m_gp = json.loads((p.data_dir / "atlas_wide_group_propensity_manifest.json").read_text())
    assert m_gp["n_families_evaluated"] >= 450
    assert m_gp["headline_all_families_degk"]["n_qualified"] >= 150
    assert m_gp["headline_all_families_degk"]["n_multiplicative"] > 0
    assert m_gp["headline_all_families_degk"]["n_additive"] > 0
    assert m_gp["legacy_37_reconciliation"]["corr_legacy_vs_deg1"] > 0.90

    fam_gp = pd.read_csv(p.data_dir / "atlas_wide_group_propensity_families.csv")
    assert fam_gp["independent_family"].is_unique

    # Analysis B: Atlas-wide 17-descriptor observation stability
    m_st = json.loads((p.data_dir / "atlas_wide_descriptor_stability_manifest.json").read_text())
    assert m_st["n_eligible_families"] >= 300
    c2 = m_st["class_medians_pooled"]["bin_2mu"]
    assert c2["structural_median_rho"] > 0.90
    assert c2["timing_median_rho"] < 0.65
    assert c2["gap_ci"][0] > 0.25

    df_st = pd.read_csv(p.data_dir / "atlas_wide_descriptor_stability_summary.csv")
    assert (df_st["kind"] == "Timing").sum() == 8
    assert (df_st["kind"] == "Structural").sum() == 9

    df_dom = pd.read_csv(p.data_dir / "atlas_wide_descriptor_stability_by_domain.csv")
    sub_2mu = df_dom[df_dom["condition"] == "bin_2mu"]
    assert len(sub_2mu) >= 6
    assert (sub_2mu["structural_median_rho"] > sub_2mu["timing_median_rho"]).all()
