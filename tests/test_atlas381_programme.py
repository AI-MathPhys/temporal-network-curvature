"""Verification tests for the Atlas-381 Full-Cohort Dynamical Experimental Programme."""
from __future__ import annotations

import json
import re
from pathlib import Path

import numpy as np
import pandas as pd
import pytest

from temporal_curvature.strict_time import (
    contagion_group_unit_strict,
    contagion_simple_strict,
    exact_twohop_and_bounds_strict,
    temporal_dmp_si_strict,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
DATA_DIR = REPO_ROOT / "data"

DELIVERABLES = [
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
]


def test_strict_time_kernels_no_tie_chaining_and_exactness():
    """Verify strict-time kernels block instantaneous tie chaining and match analytical values."""
    # Simultaneous tie at t=1.0: 0->1 and 1->2 MUST produce zero 2-hop reach
    t_tie = np.array([1.0, 1.0], dtype=np.float64)
    p_tie = np.array([0, 2, 4], dtype=np.int64)
    f_tie = np.array([0, 1, 1, 2], dtype=np.int64)
    _, g1, _, g2, _, n2, nub, _, _ = exact_twohop_and_bounds_strict(t_tie, p_tie, f_tie, 3, 10.0, 0, 0.5)
    dmp = temporal_dmp_si_strict(t_tie, p_tie, f_tie, 3, 10.0, 0, 0.5)
    mc = np.mean([contagion_simple_strict(t_tie, p_tie, f_tie, 3, 0.5, 10.0, 0, s) for s in range(2000)])
    assert abs(g1 - 0.5) < 1e-12
    assert abs(g2) < 1e-12
    assert abs(n2 - 1.5) < 1e-12
    assert abs(nub - 1.5) < 1e-12
    assert abs(dmp - 1.5) < 1e-12
    assert abs(mc - 1.5) < 0.05

    # Parallel contacts at t=2.0 after 0->1 at t=1.0 -> exact 37.50%
    t_par = np.array([1.0, 2.0, 2.0], dtype=np.float64)
    p_par = np.array([0, 2, 4, 6], dtype=np.int64)
    f_par = np.array([0, 1, 1, 2, 1, 2], dtype=np.int64)
    _, _, _, g2p, _, n2p, nubp, _, _ = exact_twohop_and_bounds_strict(t_par, p_par, f_par, 3, 10.0, 0, 0.5)
    dmpp = temporal_dmp_si_strict(t_par, p_par, f_par, 3, 10.0, 0, 0.5)
    assert abs(g2p - 0.375) < 1e-12
    assert abs(n2p - 1.875) < 1e-12
    assert abs(nubp - 1.875) < 1e-12
    assert abs(dmpp - 1.875) < 1e-12

    # Non-pairwise higher-order quorum on single hyperedge requires >= 2 active -> stays 1
    t_he = np.array([1.0], dtype=np.float64)
    p_he = np.array([0, 5], dtype=np.int64)
    f_he = np.array([0, 1, 2, 3, 4], dtype=np.int64)
    q_cnt = contagion_group_unit_strict(t_he, p_he, f_he, 5, 0.99, 10.0, 0, 42, 1)
    assert q_cnt == 1


def test_all_12_atlas381_deliverables_exist():
    for fname in DELIVERABLES:
        p = DATA_DIR / fname
        assert p.exists() and p.stat().st_size > 100, f"Missing or empty deliverable: {fname}"


def test_stage1_eligibility_frozen_381_cohort():
    df = pd.read_csv(DATA_DIR / "atlas381_eligibility.csv")
    assert len(df) == 381
    assert df["canonical_family_id"].nunique() == 169
    assert df["dataset_id"].nunique() == 381
    for col in ("umap_x", "umap_y", "region_k9", "region_k8", "elig_spreading_d10", "native_representation"):
        assert col in df.columns
        assert df[col].notna().all()


def test_stage2_spreading_consistency_and_bounds():
    sp = pd.read_csv(DATA_DIR / "atlas381_spreading.csv")
    prim = sp[(sp["is_primary"] == True) & (sp["status"] == "evaluated")]
    assert len(prim) >= 330
    assert prim["canonical_family_id"].nunique() >= 140
    # Strict node-count and theoretical ordering invariants
    assert (prim["N1_exact_orig"] >= 1.0 - 1e-12).all()
    assert (prim["N2_exact_orig"] <= prim["N_ub_tight_orig"] + 1e-12).all()
    assert (prim["N2_exact_shuf"] <= prim["N_ub_tight_shuf"] + 1e-12).all()
    assert (prim["check_same_windows"].astype(bool)).all()
    assert (prim["check_bs_identity"].astype(bool)).all()
    # Zero primary certified violations
    assert int((prim["cert_outcome"] == "apparent_violation").sum()) == 0


def test_stage3_multiplicity_abel_and_converse():
    mdf = pd.read_csv(DATA_DIR / "atlas381_multiplicity.csv")
    ev = mdf[mdf["status"] == "evaluated"]
    assert len(ev) >= 1800
    assert float(ev["abel_max_abs_err"].max()) < 1e-7
    assert float(ev["d_eta_linear_ctrl"].abs().max()) < 1e-12
    dom = ev[ev["ordering_regime"].isin(["orig_dominates_all_m", "shuf_dominates_all_m"])]
    assert float(dom["all_15_concave_agree"].mean()) == 1.0
    crs = ev[ev["ordering_regime"] == "crossing_spectra"]
    assert int(crs["crossing_cap_reversal_verified"].sum()) == len(crs)


def test_stage4_5_6_7_master_summary_integrity():
    with open(DATA_DIR / "atlas381_summary.json") as f:
        s = json.load(f)
    for k in (
        "stage1_eligibility",
        "stage2_spreading_and_bounds",
        "stage3_multiplicity_and_ordering",
        "stage4_group_propensity",
        "stage5_crossovers",
        "stage6_residuals_and_regime",
        "stage7_observation_robustness",
        "stage8_independence_and_generalization",
    ):
        assert k in s and isinstance(s[k], dict) and len(s[k]) > 0

    # Check Stage 5 balanced-8h crossover asymmetry
    flips = s["stage5_crossovers"]["balanced_8h_endpoint_reversals_1mu_to_200mu"]
    assert flips["accel_to_supp"] > flips["supp_to_accel"]
    assert flips["exact_binomial_p"] < 1e-5

    # Check Stage 6 OOS benchmark & Regime I accuracy
    bench = pd.read_csv(DATA_DIR / "atlas381_residual_cv_benchmark.csv")
    cv = bench[bench["eval_scheme"] == "family_grouped_10x5_cv"].set_index("model")
    assert float(cv.loc["M5_exact_2hop_paramfree", "famw_r"]) > 0.75
    assert float(cv.loc["M5c_sandwich_midpoint_paramfree", "famw_r"]) > 0.95
    assert float(cv.loc["M6_2hop_plus_mech_resid", "famw_r"]) > 0.95
    assert float(cv.loc["M7_dmp_paramfree", "famw_r"]) > 0.95

    # Check Stage 7 Op1 exact mathematical invariants
    ds = pd.read_csv(DATA_DIR / "atlas381_observation_robustness_descriptors.csv")
    inv_rows = ds[ds["is_exact_math_invariant_by_construction"] == True]
    assert len(inv_rows) >= 20
    assert float(inv_rows["max_abs_diff"].max()) < 1e-9

    # Check Section 8 3-scheme family summary
    fs = pd.read_csv(DATA_DIR / "atlas381_family_summary.csv")
    assert len(fs) >= 10
    assert fs["scheme3_equal_weight_per_family"].notna().all()


def test_no_personal_paths_in_atlas381_files():
    pat = re.compile(r"/(?:Users|home)/[^/\s]+/(?:temporal-network|tn-atlas|ai-mathphys)")
    files = list((REPO_ROOT / "experiments" / "theory_benchmarks").glob("exp_atlas381_*.py"))
    files.append(REPO_ROOT / "src" / "temporal_curvature" / "strict_time.py")
    files.append(REPO_ROOT / "scripts" / "generate_supp_atlas381_figures.py")
    for p in files:
        txt = p.read_text(encoding="utf-8", errors="ignore")
        assert not pat.search(txt), f"Personal path leak detected in {p}"
