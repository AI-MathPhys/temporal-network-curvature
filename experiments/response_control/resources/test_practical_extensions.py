"""Verification tests for the operational decision, drift, contact-tracing, and idle-rerun extensions."""

from __future__ import annotations

import json
import numpy as np
import pandas as pd
from settings import DATA


def test_cost_phase_linear_vertex_corollary():
    ph = pd.read_csv(DATA / "cost_phase_diagram.csv")
    # Whenever ceiling == 0 (linear response admissible) and cost > 0.005, act_fixed must be 0
    high_cost = ph[(ph.ceiling == 0) & (ph.cost > 0.005 + 1e-9)]
    assert (high_cost.act_fixed == 0).all()
    # At budget 0.20, cost >= 0.20 forces 100% keep_native
    c20 = ph[(ph.budget == 0.20) & (ph.cost >= 0.20 - 1e-9)]
    assert (c20.keep_native == c20.n).all()


def test_cost_heterogeneity_monotone_expansion():
    het = pd.read_csv(DATA / "cost_heterogeneity_curves.csv")
    for menu in ["binned", "strict", "open"]:
        sub = het[het.menu == menu].pivot(index="cost", columns="scope", values="measure")
        assert (sub["source"] >= sub["shared"]).all()


def test_drift_decomposition_exact_identity():
    df = pd.read_csv(DATA / "drift_decomposition.csv")
    assert np.allclose(df.resp_regret + df.drift_mean, df.total_mean, atol=1e-10)
    assert (df.resp_regret >= -1e-12).all()
    assert (df.drift_mean >= -1e-12).all()
    cures = pd.read_csv(DATA / "drift_cures_summary.csv")
    op5 = cures.query("menu=='open' and cohort=='fixed_6win' and n==5").iloc[0]
    assert op5.rob_fr_pct < op5.naive_fr_pct


def test_contact_tracing_minimax_dominates_worst_regret():
    hum = pd.read_csv(DATA / "contact_tracing_human.csv")
    piv = hum.query("budget_frac == 0.10").groupby(["site", "method"])["worst_regret_pct"].mean().unstack()
    assert (piv["minimax_milp"] <= piv["linear"] + 1e-9).all()
    assert (piv["minimax_milp"] <= piv["degree"] + 1e-9).all()
    assert (piv["minimax_milp"] <= piv["minimax_k"] + 1e-9).all()


def test_idle_workstation_replication_clean_qc():
    ov = pd.read_csv(DATA / "live_idle_overview.csv").set_index("stage")
    idle = ov.loc["idle"]
    assert int(idle.trials_passed_qc) == 480
    assert int(idle.whole_blocks_passed_qc) == 24
    assert float(idle.rate_guided) == 155.0
    assert float(idle.rate_feedback) == 155.0
    assert float(idle.rate_delay) == 180.0
    assert float(idle.gf_ci_lo_pp) > 0.0
