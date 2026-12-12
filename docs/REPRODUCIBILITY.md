# Reproducibility Guide &amp; Artifact-to-Paper Map

This document maps every main claim, theorem, publication figure (**5 main + 14 supplementary vector PDFs**), supplementary table, live experiment, and Lean 4 module in *"A curvature principle governs spreading in temporal networks"* to its executable script under `experiments/` and its versioned source data under `data/`.

---

## 1. Fast Verification Without External Downloads (`<10 s`)

```bash
# 1. Core library analytical self-check (6-contact schematic, Abel identity, 0.375 two-hop counterexample)
tnc-info --check

# 2. Independent raw-to-result reproduction of the 3 central findings + 46-check SHA-256 audit
python -m experiments.run_suite --group verify

# 3. Complete automated pytest suite
pytest -q
```

`experiments/theory_benchmarks/reproduce_core_from_raw.py` independently recomputes from primitive inputs (without reading summary tables):
1. The 6-contact single-hit (`3.00 → 1.75`) vs. two-hit (`0.00 → 1.00`) reversal, rank-tail identity $L_X(m) = \mathbb{P}(R_X > m)$ to `< 1e-15`, and capacity-clipping $\Psi_K$ sign flip on crossing spectra.
2. The exact two-hop 3-node counterexample ($T_{12} = 0.375$ vs. flawed marginal sweep $0.4375$) and the Boole-monotone certified sandwich $N_2 \le \mathbb{E}[N_{\mathrm{SI}}] \le N_{\mathrm{UB}}$ against `50,000` Monte Carlo paths on a cyclic 6-node temporal graph.
3. The Stroeymeyt *et al.* (2018) biological pathogen-transfer correlations (`r = 0.801` vs. distinct seeds `0.493` vs. linear `0.267`) and bidirectional cohort holdouts (`main → age`: `r = 0.918, R²_OOS = +0.443`; `age → main`: `r = 0.782, R²_OOS = +0.100`) directly from `data/stroeymeyt2018_ant_level_qpcr.csv` (`2,061` untreated workers across `22` colonies).

---

## 2. Main &amp; Supplementary Figures (`figures/`)

| Manuscript Figure | File (`figures/...`) | Source Data (`data/...`) | Generating / Benchmark Scripts |
| :--- | :--- | :--- | :--- |
| **Fig. 1** (Atlas diversity &amp; organization) | `fig1_temporal_atlas.pdf` | `universality_iet_fits.csv`, `node_level_tests.json`, `node_clock_subsample.csv`, `feature_invariance_benchmark.csv`, `group_product_additive_classified.csv`, `atlas_embedding_consensus.csv` | `exp_atlas_geometry.py`, `experiments/theory_benchmarks/exp_epi_cluster_prospective_audit.py` |
| **Fig. 2** (Curvature principle &amp; ordering) | `fig2_curvature_principle.pdf` | `multiplicity_ordering_dominance.csv`, `multiplicity_ordering_bootstrap_stability.csv`, `same_vs_distinct_partner_contagion.csv`, `multiplicity_spectrum_phase_diagram.csv` | `exp_multiplicity_spectrum_and_phase.py`, `exp_ordering_certified_and_crossovers.py`, `exp_final_precision_audits.py` |
| **Fig. 3** (Branching–saturation &amp; crossovers) | `fig3_spreading_crossovers.pdf` | `two_step_exact_dmp_collapse.csv`, `certified_bounds_atlas.csv`, `horizon_ladder_fixed8_cohort.csv`, `horizon_ladder_curves.csv`, `horizon_crossover_failure_audit.csv` | `exp_exact_twohop_and_dmp.py`, `exp_ordering_certified_and_crossovers.py`, `exp_horizon_ladder_dstar.py` |
| **Fig. 4** (Biological transfer &amp; observation) | `fig4_biology_observation.pdf` | `stroeymeyt2018_baselines_comparison.csv`, `stroeymeyt2018_cross_cohort_holdout.csv`, `contact_matrix_ground_truth.csv`, `epi_realistic_beta_and_duration.csv`, `neural_coarsening_curves.csv`, `neural_shift_sessions.csv` | `exp_stroeymeyt_bio_pathogen.py`, `exp_stroeymeyt_baselines_holdout.py`, `exp_epi_cluster_prospective_audit.py` |
| **Fig. 5** (Prediction &amp; live control) | `fig5_prediction_control.pdf` | `diurnal_24h/diurnal_hourly_tokens.csv`, `prospective_multiday_replication.csv`, `prospective_forecast_baselines.csv`, `live_testnet_grid_summary.csv`, `live_testnet_perturbation_summary.csv`, `live_testnet_runs.csv`, `wild_libp2p_gossipsub_runs.csv` | `experiments/live_testnet/run_and_analyze_live_testnet.py`, `experiments/prospective_wild/pillar{1,2,3}_*.py`, `exp_final_precision_audits.py` |
| **SI Fig. S1** (Descriptor robustness) | `figS1_descriptor_robustness.pdf` | `feature_invariance_benchmark.csv`, `atlas_invariance_116_extended.csv`, `group_product_additive_classified.csv`, `node_clock_subsample.csv` | `exp_atlas_geometry.py`, `scripts/generate_supp_legacy_figures.py` |
| **SI Fig. S2** (481-system structural geometry) | `figB2_atlas_structural_geometry.pdf` | `atlas_embedding_consensus.csv`, `atlas_region_summary.csv`, `atlas_region_domain_composition.csv` | `exp_atlas_geometry.py`, `exp_atlas_geometry_stability.py` |
| **SI Fig. S3** (Atlas timing &amp; dynamics) | `figB3_atlas_timing_and_dynamics.pdf` | `atlas_embedding_consensus.csv`, `atlas_region_dynamical_prediction.csv`, `universality_iet_fits.csv` | `exp_atlas_geometry.py`, `exp_atlas_region_dynamics.py` |
| **Geometry Diagnostics** (8-panel Atlas audit) | `atlas_geometry_diagnostics.pdf` | `atlas_embedding_consensus.csv`, `atlas_region_summary.csv`, `atlas_consensus_matrix.npz`, `atlas_clustering_sensitivity.csv` | `experiments/theory_benchmarks/exp_atlas_geometry.py` |
| **SI Fig. S4** (Response curvature &amp; phase diagram) | `figS4_response_curvature.pdf` | `multiplicity_spectrum_phase_diagram.csv`, `same_vs_distinct_partner_contagion.csv`, `multiplicity_ordering_dominance.csv` | `exp_multiplicity_spectrum_and_phase.py`, `scripts/generate_supp_v2_figures.py` |
| **SI Fig. S5** (Spreading robustness &amp; $D^*$) | `figS5_spreading_robustness.pdf` | `two_step_exact_dmp_collapse.csv`, `atlas_domain_holdout_benchmark.csv`, `horizon_ladder_curves.csv`, `horizon_dstar_predictions.csv` | `exp_exact_twohop_and_dmp.py`, `exp_horizon_ladder_dstar.py` |
| **SI Fig. S6** (Biological validation) | `figS6_biological_validation.pdf` | `stroeymeyt2018_colony_pathogen_validation.csv`, `stroeymeyt2018_baselines_comparison.csv`, `stroeymeyt2018_cross_cohort_holdout.csv` | `exp_stroeymeyt_bio_pathogen.py`, `exp_stroeymeyt_baselines_holdout.py` |
| **SI Fig. S7** (Retrospective perturbations) | `figS7_retrospective_perturbations.pdf` | `perturbation_exact_dmp_benchmark.csv`, `certified_bounds_perturbations.csv` | `exp_exact_twohop_and_dmp.py`, `exp_ordering_certified_and_crossovers.py` |
| **SI Fig. S8** (Live communication testbeds) | `figS8_live_communication.pdf` | `live_testnet_grid_summary.csv`, `live_testnet_perturbation_summary.csv`, `live_testnet_runs.csv`, `wild_libp2p_gossipsub_summary.csv` | `experiments/live_testnet/run_and_analyze_live_testnet.py` |
| **SI Fig. S9** (Prospective validation) | `figS9_prospective_validation.pdf` | `wild_mainnet_token_shifts.csv`, `wild_bluesky_burst_strata.csv`, `wild_eth_mempool_blocks.csv`, `prospective_multiday_replication.csv` | `experiments/prospective_wild/pillar{1,2,3}_*.py` |
| **SI Fig. S10** (Observation &amp; neural null) | `figS10_observation_effects.pdf` | `contact_matrix_ground_truth.csv`, `epi_realistic_beta_and_duration.csv`, `rg_microscopic_weibull_theory.csv`, `neural_coarsening_curves.csv` | `exp_rg_exponent_derivation.py`, `exp_epi_cluster_prospective_audit.py` |
| **SI Fig. S11** (Domain extensions &amp; compression) | `figS11_domain_extensions.pdf` | `defi_wave_theory_curve.csv`, `decision_hardware_curves.csv`, `blinded_recovery.csv` | `scripts/generate_supp_v2_figures.py` |
| **SI Fig. S12** (Alternative reference models &amp; partner redistribution) | `figS12_alt_reference_models.pdf` | `exp1_alt_reference_models.csv`, `exp1_alt_reference_benchmarks.csv`, `exp1_alt_reference_dominance.csv`, `exp1_alt_reference_manifest.json` | `exp_alt_reference_models.py`, `scripts/generate_supp_three_programmes_figures.py` |
| **SI Fig. S13** (Wild songbird information diffusion) | `figS13_songbird_information_diffusion.pdf` | `exp2_songbird_nbda_summary.csv`, `exp2_songbird_nbda_patches.csv`, `exp2_songbird_nbda_paired_tests.csv`, `exp2_songbird_manifest.json` | `exp_songbird_information_diffusion.py`, `scripts/generate_supp_three_programmes_figures.py` |
| **SI Fig. S14** (Capacity-limited GossipSub v1.1 &amp; `tc netem`) | `figS14_gossipsub_capacity_scaling.pdf` | `exp3_gossipsub_capacity_runs.csv`, `exp3_gossipsub_capacity_summary.csv`, `exp3_gossipsub_stage_b_benchmarks.csv`, `exp3_gossipsub_manifest.json` | `exp_gossipsub_capacity_sweep.py`, `scripts/generate_supp_three_programmes_figures.py` |
| **SI Fig. S17** (Final Atlas consolidation controls: 3 operators, propensity, matched UMAP A–E &amp; 12-model LODO) | `figS17_atlas_consolidation_controls.pdf` | `val5_propensity_sensitivity_grid.csv`, `val6_structural_controls_full.json`, `val7_matched_umap_comparison.csv`, `val8_12model_dynamical_benchmark.csv` | `exp_val5_6_*.py`, `exp_val7_8_*.py`, `scripts/generate_supp_consolidation_figures.py` |
| **SI Fig. S18** (Reconciled individual clocks, degree-$k$ coarsening CV &amp; animal-clustered Neuropixels max-$t$ bands) | `figS18_corrected_clocks_coarsening_neuropixels.pdf` | `val4_clocks_and_kappa_estimands.json`, `val9_coarsening_confirmatory.json`, `val9_neuropixels_confirmatory.json` | `exp_val3_4_*.py`, `exp_val9_*.py`, `scripts/generate_supp_consolidation_figures.py` |
| **SI Fig. S19** (Full 381-network Atlas dynamical expansion: strict-time spreading, certified bounds, universal ordering &amp; balanced 8-horizon crossovers) | `figS19_atlas381_spreading_crossovers.pdf` | `atlas381_eligibility.csv`, `atlas381_spreading.csv`, `atlas381_certified_bounds.csv`, `atlas381_multiplicity.csv`, `atlas381_ordering_bootstrap.csv`, `atlas381_crossovers.csv`, `atlas381_summary.json` | `exp_atlas381_stage{1,2,3,5}_*.py`, `scripts/generate_supp_atlas381_figures.py` |
| **SI Fig. S20** (Mechanistic residual analysis, learned structural regime of validity, freeze-and-test generalization &amp; 5-family observation robustness) | `figS20_atlas381_residuals_regime_robustness.pdf` | `atlas381_residual_mechanisms.csv`, `atlas381_residual_cv_benchmark.csv`, `atlas381_observation_robustness.csv`, `atlas381_family_summary.csv`, `atlas381_runtime_convergence.csv`, `atlas381_summary.json` | `exp_atlas381_stage{4,6,7}_*.py`, `scripts/generate_supp_atlas381_figures.py` |

---

## 3. Experiment Scripts → Source Data Mapping

| Group | Executable Script | Primary Outputs (`data/...`) | Data Prerequisites |
| :--- | :--- | :--- | :--- |
| `verify` | `experiments/theory_benchmarks/reproduce_core_from_raw.py` | stdout pass report | None (uses bundled `data/stroeymeyt2018_ant_level_qpcr.csv`) |
| `verify` | `experiments/theory_benchmarks/verify_reproducibility_audit.py` | `reproducibility_audit_report.json` | None (checks 46 headline invariants &amp; SHA-256 manifest) |
| `geometry` | `experiments/theory_benchmarks/exp_atlas_geometry.py` | `atlas_structural_descriptors.csv`, `atlas_descriptor_audit.csv`, `atlas_embedding_consensus.csv`, `atlas_region_summary.csv`, `atlas_clustering_sensitivity.csv`, `atlas_embedding_sensitivity.csv`, `atlas_region_domain_composition.csv`, `atlas_neighborhood_graph.npz`, `atlas_consensus_matrix.npz`, `atlas_geometry_manifest.json`, `figures/atlas_geometry_diagnostics.pdf` | None (uses `data/fundamental_invariant_umap_481.csv` + `configs/atlas_geometry.json`; optional 116 shards for extended invariance audit) |
| `geometry` | `experiments/theory_benchmarks/exp_atlas_geometry_stability.py` | `atlas_region_stability.csv`, updates `atlas_clustering_sensitivity.csv`, `atlas_region_summary.csv`, `atlas_geometry_manifest.json` | None (200 full-refit 80% subsamples) |
| `geometry` | `experiments/theory_benchmarks/exp_atlas_region_dynamics.py` | `atlas_region_dynamical_prediction.csv`, updates `atlas_geometry_manifest.json` | None (strict 10×5-fold OOS &amp; LODO full-refit evaluation of `spread_eff_10mu`) |
| `atlas_wide` | `experiments/theory_benchmarks/exp_atlas_wide_group_propensity.py` | `atlas_wide_group_propensity_records.csv`, `atlas_wide_group_propensity_families.csv`, `atlas_wide_group_propensity_summary.csv`, `atlas_wide_group_propensity_manifest.json` | Atlas shards (`$TNC_ATLAS_DIR`; 618 records / 501 families; exact degree-$k$ &amp; degree-1) |
| `atlas_wide` | `experiments/theory_benchmarks/exp_atlas_wide_descriptor_stability.py` | `atlas_wide_descriptor_stability_raw.csv`, `atlas_wide_descriptor_stability_summary.csv`, `atlas_wide_descriptor_stability_by_domain.csv`, `atlas_wide_descriptor_stability_manifest.json` | Atlas shards (`$TNC_ATLAS_DIR`; 411 eligible families across 8 transforms &amp; all domains) |
| `reconcile` | `experiments/theory_benchmarks/exp_atlas_reconcile_stage1_catalogue.py` | `atlas_definitive_catalogue.csv`, `atlas_definitive_families.csv`, `atlas_reconciliation_crosswalk.json` | Atlas shards (`$TNC_ATLAS_DIR`; single canonical master catalogue: 1,541 records, 289 canonical families, 176 local event families) |
| `reconcile` | `experiments/theory_benchmarks/exp_atlas_reconcile_stage2a_characterization.py` | `atlas_definitive_structural_descriptors.csv`, `atlas_definitive_iet_summary.json`, `atlas_definitive_umap_consensus.csv`, `atlas_definitive_umap_summary.json`, `atlas_definitive_descriptor_stability_*.{csv,json}` | Atlas shards (`$TNC_ATLAS_DIR`; 172 characterized, 169 zero-NaN UMAP, 157 stability incl. $I_8/I_9$-excluded &amp; size-adjusted controls) |
| `reconcile` | `experiments/theory_benchmarks/exp_atlas_reconcile_stage2b_propensity_rg_neural.py` | `atlas_definitive_group_propensity_*.{csv,json}`, `atlas_definitive_rg_collapse_*.{csv,json}`, `atlas_definitive_neuropixels_degk_*.{csv,json}` | Atlas shards + 21 public IBL Brainwide Map Neuropixels sessions (exact degree-$k$ vs. legacy degree-1 harmonization) |
| `reconcile` | `experiments/theory_benchmarks/exp_atlas_reconcile_stage3_dynamics.py` | `atlas_definitive_stage3_dynamics_summary.json`, `atlas_definitive_stage3_table.csv`, `atlas_definitive_region_dynamics.csv`, `atlas_definitive_exp1_canonical.csv` | Stage 1 &amp; 2A outputs + derived dynamical benchmark CSVs (canonical-family reaggregation &amp; LODO refit) |
| `final_validation` | `experiments/theory_benchmarks/exp_val1_2_hierarchical_and_catalogue.py` | `val1_hierarchical_dedup_sensitivity.{csv,json}`, `val1_mirror_dedup_characterization.csv`, `val2_canonical_eligibility_matrix.csv`, `val2_event_accounting_audit.json` | Atlas shards (Tasks 1–2: Mirror vs. Strict Canonical vs. Hierarchical dedup sensitivity across 9 outcomes; 289-family eligibility matrix &amp; event audit) |
| `final_validation` | `experiments/theory_benchmarks/exp_val3_4_blocks_and_clocks.py` | `val3_representative_block_sensitivity.{csv,json}`, `val4_individual_clocks_fig1b.csv`, `val4_clocks_and_kappa_estimands.json` | Atlas shards + IBL Neuropixels (Tasks 3–4: representative/block/budget sensitivity; recomputed Fig. 1b entity Weibull MLE clocks &amp; $\kappa$ estimand reconciliation) |
| `final_validation` | `experiments/theory_benchmarks/exp_val5_6_propensity_and_stability.py` | `val5_propensity_sensitivity_grid.csv`, `val5_propensity_selection_audit.json`, `val6_leave_one_out.csv`, `val6_three_operators_17descriptors.csv`, `val6_structural_controls_full.json` | Atlas shards (Tasks 5–6: propensity qualification/cap/selection audit &amp; 3-operator structural stability controls with paired/equal-domain CIs) |
| `final_validation` | `experiments/theory_benchmarks/exp_val7_8_umap_and_dynamics.py` | `val7_matched_umap_comparison.{csv,json}`, `val8_12model_dynamical_benchmark.csv`, `val8_exact_aggregation_and_mcmc_audit.json` | Atlas shards (Tasks 7–8: matched-grid UMAP A–E, complete 12-model LODO benchmark, exact volume-weighted rank aggregation &amp; MCMC mixing audit) |
| `final_validation` | `experiments/theory_benchmarks/exp_val9_coarsening_and_neuropixels.py` | `val9_coarsening_confirmatory.json`, `val9_neuropixels_confirmatory_curves.csv`, `val9_neuropixels_confirmatory.json`, `ibl_neuropixels_session_metadata.csv` | IBL Neuropixels + Stage 2B coarsening CSV (Task 9: degree-$k$ coarsening OLS/CV &amp; 19-animal Neuropixels Surr C1/C2, simultaneous max-$t$ bands, phase &amp; candidate checks) |
| `atlas381` | `experiments/theory_benchmarks/exp_atlas381_stage{1..7}_*.py` | `atlas381_eligibility.csv`, `atlas381_multiplicity.csv`, `atlas381_ordering_bootstrap.csv`, `atlas381_spreading.csv`, `atlas381_certified_bounds.csv`, `atlas381_crossovers.csv`, `atlas381_group_propensity.csv`, `atlas381_residual_mechanisms.csv`, `atlas381_observation_robustness.csv`, `atlas381_family_summary.csv`, `atlas381_runtime_convergence.csv`, `atlas381_summary.json` | Atlas shards (`$TNC_ATLAS_DIR`; full 381-network / 169-family strict-time spreading, certified bounds, 8-horizon ordering &amp; crossovers, 1M group propensity, residual mechanisms, learned validity regime, 5-family observation robustness &amp; freeze-and-test generalization) |
| `theory` | `experiments/theory_benchmarks/exp_multiplicity_spectrum_and_phase.py` | `multiplicity_spectrum_phase_diagram.csv`, `same_vs_distinct_partner_contagion.csv` | Atlas shards (`$TNC_ATLAS_DIR`) |
| `theory` | `experiments/theory_benchmarks/exp_exact_twohop_and_dmp.py` | `two_step_exact_dmp_collapse.csv`, `perturbation_exact_dmp_benchmark.csv`, `atlas_domain_holdout_benchmark.csv` | Atlas shards (`$TNC_ATLAS_DIR`) |
| `theory` | `experiments/theory_benchmarks/exp_ordering_certified_and_crossovers.py` | `multiplicity_ordering_dominance.csv`, `certified_bounds_atlas.csv`, `certified_bounds_perturbations.csv`, `horizon_crossover_failure_audit.csv` | Atlas shards (`$TNC_ATLAS_DIR`) |
| `theory` | `experiments/theory_benchmarks/exp_horizon_ladder_dstar.py` | `horizon_ladder_curves.csv`, `horizon_dstar_predictions.csv`, `horizon_ladder_fixed8_cohort.csv` | Atlas shards (`$TNC_ATLAS_DIR`) |
| `theory` | `experiments/theory_benchmarks/exp_rg_exponent_derivation.py` | `rg_microscopic_weibull_theory.csv`, `rg_microscopic_weibull_curves.csv` | None (synthetic Weibull simulation + `data/rg_*.csv`) |
| `theory` | `experiments/theory_benchmarks/exp_final_precision_audits.py` | `multiplicity_ordering_bootstrap_stability.csv`, `prospective_forecast_baselines.csv`, `certified_bounds_perturbations.csv` | Atlas shards + `data/diurnal_24h/` |
| `biology` | `experiments/theory_benchmarks/exp_stroeymeyt_bio_pathogen.py` | `stroeymeyt2018_colony_pathogen_validation.csv`, `stroeymeyt2018_ant_level_qpcr.csv` | Stroeymeyt Zenodo `1480665` (`$TNC_STROEYMEYT_DIR`) |
| `biology` | `experiments/theory_benchmarks/exp_stroeymeyt_baselines_holdout.py` | `stroeymeyt2018_baselines_comparison.csv`, `stroeymeyt2018_cross_cohort_holdout.csv` | `data/stroeymeyt2018_ant_level_qpcr.csv` (+ optional raw tracking) |
| `biology` | `experiments/theory_benchmarks/exp_epi_cluster_prospective_audit.py` | `epi_realistic_beta_and_duration.csv`, `archetype_cluster_stability.csv`, `prospective_autocorr_lag1_audit.csv`, `prospective_multiday_replication.csv` | SocioPatterns shards (`atlas_v1_shards_cc_by_nc_sa_3_noncommercial.zip`) + `data/` |
| `live` | `experiments/live_testnet/run_and_analyze_live_testnet.py` | `live_testnet_runs.csv`, `live_testnet_grid_summary.csv`, `live_testnet_perturbation_summary.csv` | Go 1.22+ (local loopback `127.0.0.1`) |
| `live` | `experiments/prospective_wild/pillar3_libp2p_sweep.py` | `wild_libp2p_gossipsub_runs.csv`, `wild_libp2p_gossipsub_summary.csv` | Go 1.22+ (`go-libp2p v0.41.1`, local TCP/Noise) |
| `validation` | `experiments/theory_benchmarks/exp_alt_reference_models.py` | `exp1_alt_reference_models.csv`, `exp1_alt_reference_benchmarks.csv`, `exp1_alt_reference_dominance.csv`, `exp1_alt_reference_manifest.json` | Atlas shards (`$TNC_ATLAS_DIR`) + `configs/exp_three_programmes_protocol.json` |
| `validation` | `experiments/theory_benchmarks/exp_songbird_information_diffusion.py` | `exp2_songbird_nbda_summary.csv`, `exp2_songbird_nbda_patches.csv`, `exp2_songbird_nbda_paired_tests.csv`, `exp2_songbird_manifest.json` | Firth *et al.* (2016) CC0 archive (`doi:10.5061/dryad.6h4t2` / Zenodo mirror `10.5281/zenodo.5018602`) |
| `validation` | `experiments/prospective_wild/exp_gossipsub_capacity_sweep.py` | `exp3_gossipsub_capacity_runs.csv`, `exp3_gossipsub_capacity_summary.csv`, `exp3_gossipsub_stage_b_benchmarks.csv`, `exp3_gossipsub_manifest.json` | Go 1.22+ (`go-libp2p v0.41.1`) + Linux `unshare -rn` / `tc netem` |
| `wild` | `experiments/prospective_wild/pillar1_mainnet_capture_and_analyze.py` &amp; `pillar2_*.py` &amp; `run_24h_diurnal_daemon.py` | `wild_*.csv`, `diurnal_24h/*.csv` | Public HTTPS/WSS RPCs (Ethereum/Polygon/Base, RIPE RIS, Bluesky, Wikimedia) |

---

## 4. Lean 4 / Mathlib Formalization ([`lean/README.md`](lean/README.md))

Self-contained library pinned to `leanprover/lean4:v4.30.0` and Mathlib `v4.30.0` (`12` library `.lean` files + `Audit/CurvatureAxiomAudit.lean`, `4,455` lines, `212` declarations, `0 sorry`, `0 custom axioms`):

- **Reusable foundations (`lean/Curvature/MathlibExt/`, `4` files, `1,015` lines):** `DiscreteCalculus`, `BinomialPMF`, `ProductBernoulli`, `LogSumExp`.
- **Paper theorem modules (`lean/Curvature/`, `7` files, `3,399` lines):** Proves **all 10 formal manuscript statements** end-to-end on raw models plus **all 4 Supplementary Part G analytical derivations** (`52/52` audited theorems verified strictly on `[propext, Classical.choice, Quot.sound]`). See [`lean/README.md`](lean/README.md).

To verify locally (requires `elan`):

```bash
cd lean
lake exe cache get
lake build --wfail
lake env lean Audit/CurvatureAxiomAudit.lean
python3 scripts/check_lean_placeholders.py
```
