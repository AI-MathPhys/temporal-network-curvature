"""Unit and artifact-integrity tests for Experiments 1, 2, and 3 (Supplementary Section H)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
import pandas as pd

from temporal_curvature.paths import get_paths


def test_exp1_reference_model_constraints_exact():
    """Verify exact constraint preservation for all 4 alternative reference generators."""
    p = get_paths()
    sys.path.insert(0, str(p.repo_root / "experiments" / "theory_benchmarks"))
    import exp_alt_reference_models as e1

    rng = np.random.default_rng(2026)
    n = 12
    # Construct a synthetic dyadic temporal graph with repeated ties and simultaneous events
    times = np.sort(np.repeat(np.arange(1, 31, dtype=np.float64), 4))  # 120 events, 4 per timestamp
    u = rng.integers(0, n, size=len(times))
    v = (u + rng.integers(1, n, size=len(times))) % n
    uu = np.minimum(u, v).astype(np.int64)
    vv = np.maximum(u, v).astype(np.int64)
    ptr = np.arange(0, 2 * len(times) + 1, 2, dtype=np.int64)
    flat = np.empty(2 * len(times), dtype=np.int64)
    flat[0::2] = uu
    flat[1::2] = vv

    # 1. Global shuffle
    t_g, p_g, f_g, frac_g = e1.make_global_shuffle(times, ptr, flat, seed=1)
    aud_g = e1.verify_reference_constraints(times, ptr, flat, t_g, p_g, f_g, n, "dyadic")
    assert aud_g["preserves_global_timestamps"]
    assert aud_g["preserves_node_activity_counts"]
    assert aud_g["preserves_edge_multiset"]
    assert frac_g > 0.5

    # 2. Node-lifetime permutation
    t_n, p_n, f_n, frac_n = e1.make_node_lifetime_shuffle(times, ptr, flat, n, seed=2)
    aud_n = e1.verify_reference_constraints(times, ptr, flat, t_n, p_n, f_n, n, "dyadic")
    assert aud_n["preserves_global_timestamps"]
    assert aud_n["preserves_node_activity_counts"]
    assert aud_n["preserves_edge_multiset"]
    assert aud_n["node_lifetime_rel_err"] == 0.0
    assert frac_n > 0.2

    # 3. Edge-lifetime permutation
    gids = e1._compute_group_ids(ptr, flat, n, "dyadic")
    t_e, p_e, f_e, _, _ = e1.make_edge_lifetime_shuffle(times, ptr, flat, gids, int(gids.max()) + 1, seed=3)
    aud_e = e1.verify_reference_constraints(times, ptr, flat, t_e, p_e, f_e, n, "dyadic")
    assert aud_e["preserves_global_timestamps"]
    assert aud_e["preserves_node_activity_counts"]
    assert aud_e["preserves_edge_multiset"]
    assert aud_e["node_lifetime_rel_err"] == 0.0
    assert aud_e["edge_lifetime_rel_err"] == 0.0

    # 4. Activity-preserving partner redistribution (exact simultaneous bins delta=0)
    bmult, bstarts, bends, _ = e1.select_redistribution_bins(times, mu=1.0, bin_ladder=[0.0, 0.1], min_swappable_frac=0.25)
    assert bmult == 0.0
    t_a, p_a, f_a, frac_a = e1.make_activity_redistribution(
        times, ptr, flat, "dyadic", False, None, None, False, np.zeros(n, dtype=np.int8), bstarts, bends, seed=4
    )
    aud_a = e1.verify_reference_constraints(times, ptr, flat, t_a, p_a, f_a, n, "dyadic")
    assert aud_a["preserves_global_timestamps"]
    assert aud_a["preserves_node_activity_counts"]
    assert aud_a["node_lifetime_rel_err"] == 0.0
    assert frac_a > 0.3


def test_three_validation_programmes_artifacts_integrity():
    """Verify frozen protocol, derived CSV/JSON outputs, and Supplementary Figs. S12-S14."""
    p = get_paths()
    assert (p.repo_root / "configs" / "exp_three_programmes_protocol.json").exists()

    # Experiment 1
    m1 = json.loads((p.data_dir / "exp1_alt_reference_manifest.json").read_text())
    assert m1["n_streams_evaluated"] == 165
    assert m1["n_families_evaluated"] == 107
    assert m1["max_abel_identity_err"] < 1e-12
    assert m1["max_cor2_bound_ratio"] <= 1.0 + 1e-12
    assert m1["constraint_audit"]["node_lifetime"]["max_node_lifetime_rel_err"] == 0.0
    assert m1["constraint_audit"]["edge_lifetime"]["max_edge_lifetime_rel_err"] == 0.0

    # Experiment 2
    df2 = pd.read_csv(p.data_dir / "exp2_songbird_nbda_summary.csv")
    sub2 = df2[(df2["exposure_regime"] == "pretrial_14d") & (df2["cov_mode"] == "none") & (df2["split"] == "LOTO_all5")].set_index("model")
    assert sub2.loc["sri_tie_concave", "oada_ll"] > sub2.loc["linear_nbda_sri", "oada_ll"]
    assert sub2.loc["tie_level_saturation", "oada_ll"] > sub2.loc["linear_exposure", "oada_ll"]

    # Experiment 3
    m3 = json.loads((p.data_dir / "exp3_gossipsub_manifest.json").read_text())
    assert m3["total_runs"] >= 400
    assert m3["stage_a_max_abs_err"] < 1e-9
    assert m3["sync_vs_staggered_pub_cv"]["synchronized_mean_cv"] < 1e-9
    assert m3["sync_vs_staggered_pub_cv"]["staggered_mean_cv"] < 1e-9

    for fig_name in (
        "figS12_alt_reference_models.pdf",
        "figS13_songbird_information_diffusion.pdf",
        "figS14_gossipsub_capacity_scaling.pdf",
    ):
        fp = p.figures_dir / fig_name
        assert fp.exists() and fp.stat().st_size > 10_000, f"Missing/empty figure {fp}"
