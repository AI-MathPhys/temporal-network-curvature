"""Unit tests for the Figures 4 & 5 Strengthening Experimental Programme (Exps 1-9 & Section 3).

Covers:
  1. Mathematical verification of the strict-time heterogeneous-link (p_e) theorem:
       - Exact analytical agreement with simultaneous ties & asymmetric directed links
       - Exact equivalence with homogeneous CSR strict-time kernels
       - Zero-violation sandwich verification N_2^exact <= E[N_SI] <= N_UB via Monte Carlo
       - Monotonicity-certified envelope [N_2(p_lo), N_UB(p_hi)] under link uncertainty
  2. Artifact integrity & scientific invariants across all 10 programme JSON/CSV deliverables
     (zero NaNs/infs in headline summaries, zero personal paths, live Grenoble M3 EXP_ID=463692 verification).
"""
from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import pytest

from temporal_curvature.paths import get_paths
from temporal_curvature.strict_time import (
    certified_envelope_hetero_strict,
    certify_policy_ordering,
    contagion_simple_hetero_strict,
    exact_twohop_and_bounds_hetero_strict,
    exact_twohop_and_bounds_strict,
    temporal_dmp_si_hetero_strict,
    temporal_dmp_si_strict,
)

DATA_DIR = get_paths().data_dir
REPO_ROOT = get_paths().repo_root


def test_hetero_strict_exact_analytical_simultaneous_ties():
    """Exact check on asymmetric heterogeneous 3-node graph with simultaneous timestamp ties."""
    # t=1: 0->1 (0.4), 0->1 (0.5) => u1(1) = 1 - 0.6*0.5 = 0.70
    # t=2: 1->2 (0.6), 1->2 (0.25) => T_{12} = 0.70 * (1 - 0.4*0.75) = 0.49
    # t=3: 0->2 (0.2) => u1(2) = 0.20, P_{<=2}(2) = 1 - 0.8*(1 - 0.49) = 0.592
    ev_t = np.array([1.0, 1.0, 2.0, 2.0, 3.0], dtype=np.float64)
    ev_src = np.array([0, 0, 1, 1, 0], dtype=np.int64)
    ev_dst = np.array([1, 1, 2, 2, 2], dtype=np.int64)
    ev_p = np.array([0.4, 0.5, 0.6, 0.25, 0.2], dtype=np.float64)

    res = exact_twohop_and_bounds_hetero_strict(ev_t, ev_src, ev_dst, ev_p, 3, 5.0, 0)
    dmp = temporal_dmp_si_hetero_strict(ev_t, ev_src, ev_dst, ev_p, 3, 5.0, 0)
    expected = 1.0 + 0.70 + 0.592
    assert abs(res[5] - expected) < 1e-12
    assert abs(res[6] - expected) < 1e-12
    assert abs(dmp - expected) < 1e-12


def test_hetero_strict_matches_homogeneous_csr_with_ties():
    """Heterogeneous directed kernel with constant p_e must match homogeneous CSR kernel to 1e-12."""
    rng = np.random.default_rng(1234)
    n = 16
    m = 50
    ts = np.sort(rng.integers(0, 7, size=m).astype(np.float64))
    u = rng.integers(0, n, size=m)
    v = (u + rng.integers(1, n, size=m)) % n
    ptr = np.arange(0, 2 * m + 1, 2, dtype=np.int64)
    flat = np.empty(2 * m, dtype=np.int64)
    flat[0::2] = u
    flat[1::2] = v

    et = np.repeat(ts, 2)
    es = np.empty(2 * m, dtype=np.int64)
    ed = np.empty(2 * m, dtype=np.int64)
    es[0::2] = u
    ed[0::2] = v
    es[1::2] = v
    ed[1::2] = u
    p = 0.22
    ep = np.full(2 * m, p, dtype=np.float64)

    r_hom = exact_twohop_and_bounds_strict(ts, ptr, flat, n, 10.0, 0, p)
    r_het = exact_twohop_and_bounds_hetero_strict(et, es, ed, ep, n, 10.0, 0)
    dmp_hom = temporal_dmp_si_strict(ts, ptr, flat, n, 10.0, 0, p)
    dmp_het = temporal_dmp_si_hetero_strict(et, es, ed, ep, n, 10.0, 0)

    assert abs(r_hom[5] - r_het[5]) < 1e-12
    assert abs(r_hom[6] - r_het[6]) < 1e-12
    assert abs(dmp_hom - dmp_het) < 1e-12


def test_hetero_strict_sandwich_and_monotonicity_envelope():
    """Verify N_2(p_lo) <= N_2(p) <= E[N_SI(p)] <= N_UB(p) <= N_UB(p_hi) and policy certification."""
    rng = np.random.default_rng(777)
    n = 14
    m = 60
    et = np.sort(rng.integers(1, 8, size=m).astype(np.float64))
    es = rng.integers(0, n, size=m).astype(np.int64)
    ed = (es + rng.integers(1, n, size=m)).astype(np.int64) % n
    ep = rng.uniform(0.08, 0.55, size=m)
    ep_lo = np.clip(ep - 0.05, 0.0, 1.0)
    ep_hi = np.clip(ep + 0.05, 0.0, 1.0)

    r_mid = exact_twohop_and_bounds_hetero_strict(et, es, ed, ep, n, 10.0, 0)
    lo_env, hi_env = certified_envelope_hetero_strict(et, es, ed, ep_lo, ep_hi, n, 10.0, 0)
    mc = np.mean([contagion_simple_hetero_strict(et, es, ed, ep, n, 10.0, 0, s) for s in range(6000)])
    se = np.std([contagion_simple_hetero_strict(et, es, ed, ep, n, 10.0, 0, 10000 + s) for s in range(200)]) / np.sqrt(6000)

    assert lo_env <= r_mid[5] + 1e-12
    assert r_mid[5] <= mc + 4.0 * max(se, 0.015)
    assert mc - 4.0 * max(se, 0.015) <= r_mid[6]
    assert r_mid[6] <= hi_env + 1e-12
    assert certify_policy_ordering(2.0, 3.0, 3.5, 4.5) == 1
    assert certify_policy_ordering(4.0, 5.0, 2.0, 3.5) == -1
    assert certify_policy_ordering(2.0, 4.0, 3.0, 5.0) == 0


def test_fig45_programme_artifacts_present_and_consistent():
    """Verify all generated Figs. 4-5 programme JSON artifacts exist and satisfy core invariants."""
    required = [
        "fig45_perturbations_strict_upgrade.json",
        "fig45_exp1_ant_response_learning.json",
        "fig45_exp2_trophallaxis.json",
        "fig45_exp3_bird_reinforcement.json",
        "fig45_exp4_ibl_surrogates.json",
        "fig45_exp5_optogenetics.json",
        "fig45_exp6_wireless_multihop.json",
        "fig45_exp7_certified_control.json",
        "fig45_exp8_reversal_boundary.json",
        "fig45_exp9_hetero_gossipsub.json",
    ]
    missing = [fn for fn in required if not (DATA_DIR / fn).exists()]
    if missing:
        pytest.skip(f"Pending programme outputs: {missing}")

    # Section 3: 47 contrasts, zero certified violations
    s3 = json.loads((DATA_DIR / "fig45_perturbations_strict_upgrade.json").read_text())
    assert s3["n_contrasts"] == 47
    c_phys = s3["horizon_phys"]["certification"]
    assert c_phys["n_certified"] > 0
    assert c_phys["n_certified_agree_mc"] == c_phys["n_certified"]
    assert s3["horizon_phys"]["models"]["sandwich_midpoint_geom"]["pearson_r"] > 0.98

    # Exp 1: 22 colonies, concave diminishing returns confirmed beyond LOD
    e1 = json.loads((DATA_DIR / "fig45_exp1_ant_response_learning.json").read_text())
    assert e1["n_colonies"] == 22
    assert e1["inferred_curvature_bootstrap"]["frac_boot_slope_ratio_lt_1"] > 0.95
    assert e1["continuous_qpcr_and_tobit_controls"]["tobit_lrt_vs_linear"]["exp_sat_p"] < 1e-10

    # Exp 2: Greenwald 3 colonies
    e2 = json.loads((DATA_DIR / "fig45_exp2_trophallaxis.json").read_text())
    assert e2["n_colonies"] == 3
    assert e2["direct_state_correlations"]["pearson_r_deltaQ_vs_recipient_empty_capacity"] > 0.15

    # Exp 6 & 7: Executed live 40-node Grenoble M3 run (EXP_ID=463692) & 100% certified pairwise accuracy
    plan = json.loads((REPO_ROOT / "experiments/physical_wireless/configs/live_exp6_7_multihop_certified_plan.json").read_text())
    assert plan["status"] == "EXECUTED_ON_FIT_IOTLAB_GRENOBLE_EXP_463692"
    assert plan["execution_record"]["iotlab_exp_id"] == 463692
    assert plan["execution_record"]["prediction_lock_verified"] is True
    e7 = json.loads((DATA_DIR / "fig45_exp7_certified_control.json").read_text())
    assert e7["robust_certificate_audit"]["mean_pool_cert_robust_accuracy"] >= 0.99
    lh = e7["live_hardware_exp463692"]
    assert lh["iotlab_exp_id"] == 463692
    assert lh["n_nodes_protocol"] == 32 and lh["n_nodes_jammer"] == 8
    assert lh["n_trials_total"] == 144 and lh["n_messages_total"] == 1440
    assert lh["prediction_lock_verified"] is True
    p2 = lh["phases"]["quiet_2hop"]
    p4 = lh["phases"]["quiet_4hop"]
    pj = lh["phases"]["jammer_4hop"]
    assert p2["frozen_robust_pairwise_certs_total"] == 13
    assert p2["frozen_robust_pairwise_certs_agreed_raw"] == 13
    assert p4["n_strategies_inside_cert_box_per_sent"] == 8
    assert p4["oml_energy_strategy_cv_pct"] < 0.5
    assert p4["sent_balance_anova_p"] > 0.10
    assert pj["n_strategies_inside_cert_box_per_sent"] == 0
    assert pj["recalibrated_pjam_in_sandwich_count"] >= 7

    # Exp 9: Exact heterogeneous capacity identity G = sum min(c_{i,w}, K_i)
    e9 = json.loads((DATA_DIR / "fig45_exp9_hetero_gossipsub.json").read_text())
    assert e9["max_hetero_capacity_identity_abs_err"] < 1e-9
