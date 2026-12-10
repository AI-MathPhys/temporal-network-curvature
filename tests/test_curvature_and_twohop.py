"""Mathematical unit tests for the curvature principle, two-hop reachability, and coarsening."""
from __future__ import annotations

import numpy as np
import pytest

from temporal_curvature.coarsening import log_hazard_gap
from temporal_curvature.multiplicity import (
    abel_efficiency_difference,
    classify_dominance,
    discrete_second_difference,
    local_efficiency_per_contact,
    rank_tail_spectrum,
    threshold_curvature,
    threshold_response,
)
from temporal_curvature.twohop import (
    causal_two_step_sweep_legacy,
    contagion_simple,
    exact_twohop_operator,
    exact_twohop_with_certified_ub,
    finite_n_closure,
    temporal_dmp_si,
)


def test_six_contact_schematic_and_abel_identity():
    c_disp = np.ones(6, dtype=np.int64)
    c_conc = np.array([3, 3], dtype=np.int64)

    for r, expected_disp, expected_conc in [(1, 3.0, 1.75), (2, 0.0, 1.0)]:
        psi = threshold_response(r, 0.5, 10)
        e_disp = local_efficiency_per_contact(c_disp, psi)
        e_conc = local_efficiency_per_contact(c_conc, psi)
        assert np.isclose(e_disp * 6.0, expected_disp, atol=1e-12)
        assert np.isclose(e_conc * 6.0, expected_conc, atol=1e-12)
        abel_diff = abel_efficiency_difference(c_conc, c_disp, psi)
        assert np.isclose(e_conc - e_disp, abel_diff, atol=1e-14)


def test_first_order_stochastic_dominance_and_crossing_flip():
    # X = [4, 2, 2], Y = [2, 2, 2, 2] -> X strictly dominates Y at m=1,2,3
    cx = np.array([4, 2, 2], dtype=np.int64)
    cy = np.array([2, 2, 2, 2], dtype=np.int64)
    lx = rank_tail_spectrum(cx, m_max=4)
    ly = rank_tail_spectrum(cy, m_max=4)
    # Verify L(m) = P(R > m) directly from explicit pooled ranks
    ranks_x = np.concatenate([np.arange(1, c + 1) for c in cx])
    for m in range(1, 5):
        assert np.isclose(lx[m - 1], np.mean(ranks_x > m), atol=1e-15)
    assert classify_dominance(lx, ly) == "orig_dominates_all_m"

    # Crossing pair: A = [2, 2, 2, 2] vs B = [4, 1, 1, 1, 1]
    # L_A(1)=0.5 > L_B(1)=0.375, while L_A(3)=0.0 < L_B(3)=0.125
    ca = np.array([2, 2, 2, 2], dtype=np.int64)
    cb = np.array([4, 1, 1, 1, 1], dtype=np.int64)
    la = rank_tail_spectrum(ca, m_max=4)
    lb = rank_tail_spectrum(cb, m_max=4)
    assert classify_dominance(la, lb) == "crossing_spectra"

    # Capacity-clipping Psi_K(c) = min(c, K) satisfies e_K = 1 - L(K) and flips sign
    c_grid = np.arange(0, 8, dtype=np.float64)
    psi_k1 = np.minimum(c_grid, 1.0)
    psi_k3 = np.minimum(c_grid, 3.0)
    assert np.isclose(local_efficiency_per_contact(ca, psi_k1), 1.0 - la[0], atol=1e-14)
    assert np.isclose(local_efficiency_per_contact(cb, psi_k3), 1.0 - lb[2], atol=1e-14)
    assert abel_efficiency_difference(ca, cb, psi_k1) < 0.0
    assert abel_efficiency_difference(ca, cb, psi_k3) > 0.0


def test_threshold_curvature_sign_change():
    # For r=2, Delta^2 Psi_2(c; p) = p^2 [P(B_c=0) - P(B_c=1)] changes sign at p*(c+1) = 1
    p = 0.2
    curv = threshold_curvature(r=2, p=p, c_max=15)  # index m-1 corresponds to c = m-1
    # c=0..3: p*(c+1) < 1 -> positive curvature; c=4: p*5=1 -> 0; c>=5: negative curvature
    assert np.all(curv[:4] > 0)
    assert np.isclose(curv[4], 0.0, atol=1e-14)
    assert np.all(curv[5:] < 0)


def test_exact_twohop_counterexample_and_certified_sandwich():
    # Minimal 3-node counterexample (p=0.5): 0-1 at t=1, 1-2 at t=2, 1-2 at t=3
    # Exact P(2 reached) = p * (1 - (1-p)^2) = 0.375; flawed sweep gives 1 - (1-p^2)^2 = 0.4375
    seg_t = np.array([1.0, 2.0, 3.0], dtype=np.float64)
    seg_ptr = np.array([0, 2, 4, 6], dtype=np.int64)
    seg_flat = np.array([0, 1, 1, 2, 1, 2], dtype=np.int64)

    _, g1, _, g2_exact, _ = exact_twohop_operator(seg_t, seg_ptr, seg_flat, 3, 10.0, 0, 0.5)
    _, _, _, g2_sweep = causal_two_step_sweep_legacy(seg_t, seg_ptr, seg_flat, 3, 10.0, 0, 0.5)
    assert np.isclose(g1, 0.5, atol=1e-14)
    assert np.isclose(g2_exact, 0.375, atol=1e-14)
    assert np.isclose(g2_sweep, 0.4375, atol=1e-14)

    # DMP must also be exact on this tree
    dmp = temporal_dmp_si(seg_t, seg_ptr, seg_flat, 3, 10.0, 0, 0.5)
    assert np.isclose(dmp, 1.0 + 0.5 + 0.375, atol=1e-12)

    # Certified sandwich on a cyclic 6-node temporal graph against 20,000 Monte Carlo paths
    edges = [
        (1.0, 0, 1), (1.5, 0, 2), (2.0, 1, 2), (2.5, 1, 3), (3.0, 2, 3),
        (3.5, 1, 3), (4.0, 3, 4), (4.5, 4, 5), (5.0, 2, 5), (5.5, 0, 3),
    ]
    ct = np.array([e[0] for e in edges], dtype=np.float64)
    cptr = np.arange(0, 2 * len(edges) + 1, 2, dtype=np.int64)
    cflat = np.array([x for e in edges for x in (e[1], e[2])], dtype=np.int64)
    n2, n_ub, _, _ = exact_twohop_with_certified_ub(ct, cptr, cflat, 6, 10.0, 0, 0.3)
    mc = float(np.mean([contagion_simple(ct, cptr, cflat, 6, 0.3, 10.0, 0, s) for s in range(20_000)]))
    assert n2 <= mc + 0.02
    assert mc <= n_ub + 0.02
    assert finite_n_closure(g1, g2_exact, 3, r2_cap=0.0) == pytest.approx(1.0 + g1 + g2_exact)


def test_log_hazard_gap_shift_invariance_and_contraction():
    z = np.array([np.log(1.0), np.log(4.0)], dtype=np.float64)
    j0 = log_hazard_gap(z)
    assert np.isclose(j0, np.log(1.25), atol=1e-14)
    # Shift invariance
    assert np.isclose(log_hazard_gap(z + 3.7), j0, atol=1e-14)
    # Conditional Jensen contraction under averaging two states
    rng = np.random.default_rng(7)
    z_fine = rng.normal(size=(500, 2, 4))
    z_coarse = z_fine.mean(axis=1)
    assert np.mean(log_hazard_gap(z_coarse, axis=-1)) <= np.mean(log_hazard_gap(z_fine, axis=-1)) + 1e-12
