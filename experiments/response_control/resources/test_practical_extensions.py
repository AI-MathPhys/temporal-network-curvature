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


def test_operational_contact_tracing_extensions():
    react = pd.read_csv(DATA / "reactive_tracing.csv")
    r20 = react.query("m_cases == 10 and budget_frac == 0.20").groupby("method")["worst_regret_pct"].mean()
    assert r20["minimax_milp"] < r20["linear"] < r20["degree"]

    roll = pd.read_csv(DATA / "multiday_rolling.csv")
    mal7 = roll.query("site == 'Malawi village' and n_hist == 7 and budget_frac == 0.10 and beta == 0.10").groupby("method")["reduction_pct"].mean()
    assert mal7["minimax_milp"] > mal7["linear"] + 10.0

    bsav = pd.read_csv(DATA / "budget_savings.csv")
    ms = bsav.query("site == 'Malawi village' and method == 'minimax_milp' and linear_budget_pct == 20.0 and metric == 'sir_red_10_pct'").iloc[0]
    assert ms["budget_saved_pct"] > 50.0

    audit = pd.read_csv(DATA / "facility_audit.csv")
    site_m = audit.groupby("site")[["rank_div", "linear_regret10_pct"]].mean()
    assert audit["rank_div"].corr(audit["linear_regret10_pct"]) > 0.75
    assert site_m["rank_div"].corr(site_m["linear_regret10_pct"]) > 0.90


def test_duolingo_and_star_digital_empirical_curvature():
    dc = pd.read_csv(DATA / "duolingo_dose_curves.csv")
    # Strict concavity at c=3 in both strata and steeper error gain
    ok3 = dc.query("stratum == 'all_correct' and c == 3").iloc[0]
    er3 = dc.query("stratum == 'had_error' and c == 3").iloc[0]
    assert ok3["d2_pp"] < 0 and er3["d2_pp"] < ok3["d2_pp"]
    da = pd.read_csv(DATA / "duolingo_t8_allocation.csv").set_index("contrast")
    assert da.loc["T8_selected_vs_reverse_within_user_day_lag_FE", "ci_lo_pp"] > 1.0
    assert da.loc["T8_selected_vs_equal_2plus2_pooled", "ci_lo_pp"] > 0.5

    js = json.loads((DATA / "star_digital_summary.json").read_text())
    assert js["jump_gt5_vs_le5"]["diff_pp"] > 5.0
    assert js["jump_gt5_vs_le5"]["ci_lo_pp"] > 1.0
    assert js["cap_K10"]["L_K_tail_imp_pct"] > 50.0
