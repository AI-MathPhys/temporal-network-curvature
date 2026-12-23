"""Reconcile Figure 6 and S20–S21 with their public inputs."""
from pathlib import Path
import json

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data/response_control/resources"
WAN = ROOT / "experiments/distributed_gossipsub/wan_2026/resource_sub/results_1284"


def test_cost_and_transfer():
    costs = pd.read_csv(DATA / "cost_phase_diagram.csv").query(
        "menu == 'open' and budget == 0.20"
    )
    assert (costs.n == 349).all()
    assert (costs.keep_native + costs.act_fixed + costs.measure == costs.n).all()
    counts = costs.query("cost == 0.02").set_index("ceiling").measure
    assert counts.to_dict() == {0: 285, 4: 71, 2: 18}
    table = pd.read_csv(DATA / "drift_cures_summary.csv").query("cohort == 'fixed_6win'")
    assert (table.networks == 93).all()
    full = table.query("menu == 'open'").sort_values("n")
    np.testing.assert_allclose(full.total_mean_pp, [1.99, 1.05, .54, .49, .51], atol=.005)
    for menu, counts in [("open", (25, 90, 3, 40)), ("binned", (8, 91, 3, 69))]:
        row = table.loc[(table.menu == menu) & (table.n == 5)].squeeze()
        assert (row.naive_fail, row.naive_cert, row.rob_fail, row.rob_cert) == counts


def test_singapore_transfer():
    trials = pd.read_csv(WAN / "trials.csv")
    assert len(trials) == 1284 and (trials.campaign == "B").sum() == 696
    estimates = pd.read_csv(WAN / "contrasts.csv").query(
        "campaign == 'B' and resource == 'average' and comparator == 'transfer'"
    ).set_index("deployment")
    # Split deployments stay descriptive.
    intact = estimates.loc[["F1", "F3"]]
    assert (intact.blocks == 8).all()
    np.testing.assert_allclose(intact.mean_pp, [5.36, 5.68], atol=.005)


def test_equal_site_weight_and_colony_validation():
    human = pd.read_csv(DATA / "contact_tracing_human.csv").query("budget_frac == 0.10")
    groups = human.groupby(["site", "method"]).worst_regret_pct.mean()
    assert groups.index.get_level_values("site").nunique() == 6
    means = groups.groupby("method").mean()
    np.testing.assert_allclose(means.loc[["linear", "degree", "minimax_k", "minimax_milp"]],
                               [22.75, 32.10, 12.24, 8.85], atol=.005)
    days = pd.read_csv(DATA / "facility_audit.csv")
    assert len(days) == 38 and not days.duplicated(["site", "day"]).any()
    ants = pd.read_csv(DATA / "contact_tracing_ants.csv").query(
        "budget_colonies == 5 and method == 'bounded_minimax_K20'"
    ).squeeze()
    np.testing.assert_allclose([ants.bot_qPCR_prev_pct, ants.top_qPCR_prev_pct],
                               [53.2, 88.1], atol=.05)


def test_observed_practice_and_impression_contrasts():
    matches = pd.read_csv(DATA / "duolingo_within_user_fe.csv").query(
        "matching == 'within_user_day_lag'"
    ).set_index("stratum")
    diff = matches.fe_3v1_pp["had_error"] - matches.fe_3v1_pp["all_correct"]
    assert round(diff, 2) == 1.36
    ads = pd.read_csv(DATA / "star_digital_regimes.csv").set_index("regime")
    high, low = ads.loc["above_5"], ads.loc["low_1_to_5"]
    assert high.n_treat + low.n_treat + high.n_ctrl + low.n_ctrl == 25303
    raw = high.lift_pp - low.lift_pp
    summary = json.loads((DATA / "star_digital_summary.json").read_text())
    np.testing.assert_allclose(raw, summary["jump_gt5_vs_le5"]["diff_pp"])
    assert round(raw, 2) == 5.55
    assert round(round(high.lift_pp, 2) - round(low.lift_pp, 2), 2) == 5.56
