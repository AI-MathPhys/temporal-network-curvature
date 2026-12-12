#!/usr/bin/env python3
"""Unified experiment runner for 'A curvature principle governs spreading in temporal networks'.

Usage examples:
    python -m experiments.run_suite --list
    python -m experiments.run_suite --group verify       # <5 s, no external downloads
    python -m experiments.run_suite --group geometry     # reproducible 481-system Atlas geometry, stability & dynamics
    python -m experiments.run_suite --group theory       # requires Temporal Network Atlas shards
    python -m experiments.run_suite --group biology      # Stroeymeyt 2018 + SocioPatterns epidemiology
    python -m experiments.run_suite --group live         # 64-node local UDP + 32-host go-libp2p GossipSub
    python -m experiments.run_suite --group figures      # regenerate vector figures -> output/figures/
    python -m experiments.run_suite --script theory_benchmarks/reproduce_core_from_raw.py
"""
from __future__ import annotations

import argparse
import os
import subprocess
import sys
import time
from pathlib import Path

from temporal_curvature.paths import get_paths

GROUPS: dict[str, list[tuple[str, str]]] = {
    "verify": [
        ("theory_benchmarks/reproduce_core_from_raw.py", "Independent raw-to-result reproduction of 3 core findings"),
        ("theory_benchmarks/verify_reproducibility_audit.py", "46-check headline audit (incl. Atlas geometry) + SHA-256 manifest"),
    ],
    "geometry": [
        ("theory_benchmarks/exp_atlas_geometry.py", "Descriptor audit, fuzzy-graph Leiden consensus (A/B/C), UMAP sweep & diagnostic figure"),
        ("theory_benchmarks/exp_atlas_geometry_stability.py", "200-subsample full-refit ARI & per-region Jaccard stability audit"),
        ("theory_benchmarks/exp_atlas_region_dynamics.py", "7-model strict out-of-sample CV & leave-one-domain-out Delta_sp benchmark"),
        ("theory_benchmarks/exp_atlas_wide_group_propensity.py", "Atlas-wide within-order group-propensity classification (additive vs. multiplicative)"),
        ("theory_benchmarks/exp_atlas_wide_descriptor_stability.py", "Atlas-wide 17-descriptor coarsening, thinning & truncation stability benchmark"),
    ],
    "atlas_wide": [
        ("theory_benchmarks/exp_atlas_wide_group_propensity.py", "Atlas-wide within-order group-propensity classification (501 families)"),
        ("theory_benchmarks/exp_atlas_wide_descriptor_stability.py", "Atlas-wide 17-descriptor coarsening, thinning & truncation stability"),
    ],
    "reconcile": [
        ("theory_benchmarks/exp_atlas_reconcile_stage1_catalogue.py", "Stage 1: Provenance-audited master catalogue (1,541 records -> 289 canonical families)"),
        ("theory_benchmarks/exp_atlas_reconcile_stage2a_characterization.py", "Stage 2A: Recomputed IET/clocks, zero-NaN UMAP/Leiden refit & size-adjusted stability"),
        ("theory_benchmarks/exp_atlas_reconcile_stage2b_propensity_rg_neural.py", "Stage 2B: Exact degree-k harmonization of group propensity, RG collapse & 20 Neuropixels sessions"),
        ("theory_benchmarks/exp_atlas_reconcile_stage3_dynamics.py", "Stage 3: Canonical-family reconciliation of all dynamical, Exp 1 & LODO benchmarks"),
    ],
    "final_validation": [
        ("theory_benchmarks/exp_val1_2_hierarchical_and_catalogue.py", "Tasks 1-2: Hierarchical dedup sensitivity (9 outcomes) & 289-family eligibility/event audit"),
        ("theory_benchmarks/exp_val3_4_blocks_and_clocks.py", "Tasks 3-4: Representative/block/budget sensitivity & entity-level Weibull clocks (Fig 1b)"),
        ("theory_benchmarks/exp_val5_6_propensity_and_stability.py", "Tasks 5-6: Group-propensity qualification/cap/selection audit & 3-operator structural controls"),
        ("theory_benchmarks/exp_val7_8_umap_and_dynamics.py", "Tasks 7-8: Matched-grid UMAP (A-E), 12-model LODO benchmark, exact aggregation & MCMC mixing"),
        ("theory_benchmarks/exp_val9_coarsening_and_neuropixels.py", "Task 9: Degree-k Atlas coarsening CV & animal-clustered Neuropixels max-t / phase / cap audits"),
        ("../scripts/generate_supp_consolidation_figures.py", "Generate Supplementary Figs. S17-S18 (Final Atlas consolidation)"),
    ],
    "atlas381": [
        ("theory_benchmarks/exp_atlas381_stage1_eligibility.py", "Stage 1: Freeze 381-network UMAP cohort (169 families) & full raw-shard eligibility audit"),
        ("theory_benchmarks/exp_atlas381_stage2_spreading.py", "Stage 2: Full-cohort strict-time spreading (8 methods), certified bounds & scaling/convergence"),
        ("theory_benchmarks/exp_atlas381_stage3_multiplicity.py", "Stage 3: 8-horizon multiplicity spectra, joint bootstrap dominance & 42-kernel curvature"),
        ("theory_benchmarks/exp_atlas381_stage4_propensity.py", "Stage 4: Expanded Atlas-wide degree-k group propensity (40k..1M budgets, block & cap sweeps)"),
        ("theory_benchmarks/exp_atlas381_stage5_crossovers.py", "Stage 5: Full 8-horizon spreading ladder, 6-regime crossover classification & D* prediction"),
        ("theory_benchmarks/exp_atlas381_stage6_residuals.py", "Stage 6: Mechanistic residual analysis, leakage-free CV/LODO (M1-M7) & validity regime"),
        ("theory_benchmarks/exp_atlas381_stage7_robustness_and_summary.py", "Stage 7: 5-family observation robustness (descriptors+dynamics), Sec 8 audit & master JSON"),
        ("../scripts/generate_supp_atlas381_figures.py", "Generate Supplementary Figs. S19-S20 (Atlas-381 full-cohort dynamical programme)"),
    ],
    "fig45_programme": [
        ("theory_benchmarks/exp_fig45_sec3_perturbations_upgrade.py", "Section 3: Strict-time upgrade of 47 retrospective perturbations (12 source groups)"),
        ("theory_benchmarks/exp_fig45_exp1_ant_curvature_learning.py", "Exp 1: Independently learned biological response curvature & Tobit LOD controls (Stroeymeyt 2018)"),
        ("theory_benchmarks/exp_fig45_exp2_ant_trophallaxis.py", "Exp 2: Continuous state-dependent food transfer in ant colonies (Greenwald 2018)"),
        ("theory_benchmarks/exp_fig45_exp3_bird_reinforcement.py", "Exp 3: Wild great-tit cultural reinforcement & conformity curvature (Wild & Aplin 2025)"),
        ("theory_benchmarks/exp_fig45_exp4_ibl_surrogates_af.py", "Exp 4: 6-tier IBL Brain-Wide Map neural surrogate hierarchy (A-F) across 60 mice & 12 labs"),
        ("theory_benchmarks/exp_fig45_exp5_optogenetics.py", "Exp 5: Exploratory holographic optogenetic perturbation curvature (Bounds & Adesnik 2025)"),
        ("physical_wireless/exp_fig45_exp6_7_multihop_certified.py", "Exps 6-7: Heterogeneous-p_e multi-hop bounds, certified control & live IoT-LAB plan"),
        ("theory_benchmarks/exp_fig45_exp8_reversal_boundary.py", "Exp 8: Continuous intervention-reversal boundary on live 64-node UDP & Robotarium"),
        ("prospective_wild/exp_fig45_exp9_hetero_gossipsub.py", "Exp 9: Heterogeneous receiver capacities K_i & adaptive control on go-libp2p GossipSub v1.1"),
        ("../scripts/generate_supp_fig45_programme_figures.py", "Generate Supplementary Figs. S21-S23 (Figures 4-5 strengthening programme)"),
    ],
    "theory": [
        ("theory_benchmarks/exp_multiplicity_spectrum_and_phase.py", "Rank-tail spectrum & r=1..4 phase diagram (n=165/138)"),
        ("theory_benchmarks/exp_exact_twohop_and_dmp.py", "Graph-exact two-hop, finite-N closure & Temporal DMP (n=241)"),
        ("theory_benchmarks/exp_ordering_certified_and_crossovers.py", "Multiplicity ordering, certified SI bounds & crossovers"),
        ("theory_benchmarks/exp_horizon_ladder_dstar.py", "8-point horizon ladder & crossover D* prediction (n=113/59)"),
        ("theory_benchmarks/exp_rg_exponent_derivation.py", "Microscopic Weibull log-hazard coarsening scaling"),
        ("theory_benchmarks/exp_final_precision_audits.py", "Bootstrap dominance bands, causal forecast baselines & 47/47 bounds"),
        ("theory_benchmarks/exp_alt_reference_models.py", "Exp 1: Five reference models & activity-preserving redistribution (n=165)"),
    ],
    "biology": [
        ("theory_benchmarks/exp_stroeymeyt_bio_pathogen.py", "Stroeymeyt 2018 ant qPCR pathogen transfer (22 colonies, 2,061 workers)"),
        ("theory_benchmarks/exp_stroeymeyt_baselines_holdout.py", "Strong biological baselines & bidirectional cohort holdouts"),
        ("theory_benchmarks/exp_epi_cluster_prospective_audit.py", "Epidemiological realistic beta/duration sweep & cluster stability"),
        ("theory_benchmarks/exp_songbird_information_diffusion.py", "Exp 2: Wild songbird information diffusion (Firth et al. 2016, LOTO-5)"),
    ],
    "live": [
        ("live_testnet/run_and_analyze_live_testnet.py", "64-process local UDP loopback 5x5 grid & steering arms (Go + Python)"),
        ("prospective_wild/pillar3_libp2p_sweep.py", "32-host unmodified go-libp2p GossipSub v1.1 rate-locked sweep (Go + Python)"),
        ("prospective_wild/exp_gossipsub_capacity_sweep.py", "Exp 3: Distributed GossipSub v1.1 capacity sweep, phase control & tc netem"),
    ],
    "validation": [
        ("theory_benchmarks/exp_alt_reference_models.py", "Exp 1: Alternative reference models & controlled partner redistribution"),
        ("theory_benchmarks/exp_songbird_information_diffusion.py", "Exp 2: Wild songbird information diffusion (Firth et al. 2016)"),
        ("prospective_wild/exp_gossipsub_capacity_sweep.py", "Exp 3: Distributed GossipSub v1.1 capacity sweep & tc netem"),
        ("../scripts/generate_supp_three_programmes_figures.py", "Generate Supplementary Figs. S12-S14 for the three validation programmes"),
    ],
    "wild": [
        ("prospective_wild/lock_preregistration.py", "Cryptographic protocol anchor check (Git + chain headers)"),
        ("prospective_wild/pillar1_mainnet_capture_and_analyze.py", "Public Ethereum/Polygon/Base ERC-20 & mempool live capture"),
        ("prospective_wild/pillar2_wild_streams_capture_and_analyze.py", "Public RIPE RIS BGP, Bluesky Jetstream & Wikimedia SSE capture"),
    ],
    "figures": [
        ("../scripts/generate_supp_v2_figures.py", "Regenerate redesigned Nature & SI composite vector figures -> output/figures/"),
        ("../scripts/generate_supp_legacy_figures.py", "Regenerate supplementary atlas, live UDP & prospective wild figures -> output/figures/"),
        ("../scripts/generate_supp_three_programmes_figures.py", "Regenerate Supplementary Figs. S12-S14 (three validation programmes) -> output/figures/"),
        ("../scripts/generate_supp_consolidation_figures.py", "Regenerate Supplementary Figs. S17-S18 (Final Atlas consolidation) -> figures/"),
        ("../scripts/generate_supp_atlas381_figures.py", "Regenerate Supplementary Figs. S19-S20 (Atlas-381 full-cohort programme) -> figures/"),
        ("../scripts/generate_supp_fig45_programme_figures.py", "Regenerate Supplementary Figs. S21-S23 (Figures 4-5 strengthening programme) -> figures/"),
    ],
}


def run_script(script_rel: str, extra_args: list[str] | None = None) -> None:
    paths = get_paths()
    exp_root = paths.repo_root / "experiments"
    target = (exp_root / script_rel).resolve()
    if not target.exists():
        raise FileNotFoundError(f"Script not found: {target}")
    env = os.environ.copy()
    src_dir = str(paths.repo_root / "src")
    env["PYTHONPATH"] = src_dir + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    cmd = [sys.executable, str(target)] + (extra_args or [])
    print(f"\n>>> Running {target.relative_to(paths.repo_root)}", flush=True)
    t0 = time.time()
    subprocess.run(cmd, cwd=str(paths.repo_root), env=env, check=True)
    print(f"<<< Finished {target.name} in {time.time() - t0:.1f}s", flush=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Temporal Network Curvature experiment runner")
    parser.add_argument("--list", action="store_true", help="List all experiment groups and scripts")
    parser.add_argument(
        "--group",
        choices=list(GROUPS.keys()) + ["reproduce"],
        help="Run a named group ('reproduce' is an alias for 'verify')",
    )
    parser.add_argument("--script", type=str, help="Run a single script relative to experiments/")
    parser.add_argument("--extra", nargs=argparse.REMAINDER, help="Optional extra flags passed to the script")
    args = parser.parse_args(argv)

    if args.list or (not args.group and not args.script):
        print("Available experiment groups:")
        for grp, items in GROUPS.items():
            print(f"\n  [{grp}]")
            for rel, desc in items:
                print(f"    - {rel:58s} : {desc}")
        return 0

    if args.script:
        run_script(args.script, args.extra)
        return 0

    grp = "verify" if args.group == "reproduce" else args.group
    for rel, _ in GROUPS[grp]:
        run_script(rel, args.extra)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
