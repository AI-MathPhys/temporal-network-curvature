# Reproducing the paper

[Paper and supplement](../manuscript/) · [All 24 figures](../figures/) · [Supplementary Data 1](../supplementary_data_1/) · [Source terms](atlas_v1.1/DATA_LICENSES.md)

## 1. Check the published data

Run from the repository root. The following checks use the included summaries and workbook. They do not require provider credentials, hardware reservations or cloud resources.

~~~bash
python -m pip install pandas numpy scipy pyarrow scikit-learn
cd supplementary_data_1
python validate.py
cd ..
python experiments/atlas_coverage/validate_public.py
~~~

The first check compares the workbook to the CSV tables and checks cohort weights and links. The second verifies the recovery against the historic inputs and checks the consolidated trajectories, regime frequencies, crossing matches and figure counts.

## 2. Find and reproduce a result

| Evidence | Files and instructions |
| --- | --- |
| Figures 1–5 and S1–S19 | [Printed figure numbers, PDF pages, graphics and evidence](../figures/) |
| Census and observation units | [Workbook guide](../supplementary_data_1/) and [analysis populations](../supplementary_data_1/analysis_coverage.csv) |
| Corrected inputs and new sources | [Correction log](atlas_v1.1/CORRECTIONS.md), [source reconstruction](atlas_v1.1/DATA_ACCESS_AND_RECONSTRUCTION.md) and [expansion protocol](../experiments/atlas_expansion/) |
| Selection and common-sample analysis | [Coverage audit](../data/atlas_coverage/), [source tables](../data/atlas_coverage/matched_results.csv) and [rebuild instructions](../experiments/atlas_coverage/) |
| Geometry, spreading and prediction | [Consolidated tables](../data/atlas_consolidated/) and [plot inputs](../data/atlas_consolidated/figure_inputs/) |
| From 331 to 354 trajectories | [23 resumed calculations](../data/atlas_coverage/horizon_recovery.csv) and [all 184 settings](../data/atlas_coverage/attempts.csv) |
| Encounter reconstruction | [Source registry and analysis](../experiments/trajectory_robustness/) |
| Robot, wireless and communication experiments | [Per-platform records](field-experiments.md) and [wide-area studies](../experiments/distributed_gossipsub/wan_2026/) |

### Rebuild the summary tables

Use fresh output directories. The public tables retain the original benchmark inputs and apply the corrected, expanded and recovered measurements separately.

~~~bash
python experiments/atlas_expansion/paper_tables.py data build/consolidated
python experiments/atlas_coverage/summarize.py data/atlas_coverage build/coverage
~~~

The first command rebuilds the consolidated estimates. The second reconstructs the 19 population and propensity tables from published scores, folds and source summaries. To produce the original scores and new horizon measurements from arrays, follow the [separate source-data workflow](../experiments/atlas_coverage/). Each provider's access conditions apply.

### Earlier experiments

The simulation runners below also support earlier analyses. In particular, the original geometry runs and the `atlas381` group use historical populations. For comparison with the paper, use the consolidated estimates above. Historical filenames and the [previous mapping](https://github.com/AI-MathPhys/temporal-network-curvature/blob/2775880310405ba99c44514e339600a005185120/docs/REPRODUCIBILITY.md) remain available.

## 3. Historical experiments and source files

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
| `fig45_programme` | `experiments/theory_benchmarks/exp_fig45_sec3_perturbations_upgrade.py` | `fig45_perturbations_strict_upgrade.{csv,json}` | Atlas / perturbation event streams (`$TNC_ATLAS_DIR`, `$TNC_HAZARD_DIR`; 47 retrospective contrasts, 12 source groups, strict-time bounds + DMP + 3 reference models) |
| `fig45_programme` | `experiments/theory_benchmarks/exp_fig45_exp1_ant_curvature_learning.py` | `fig45_exp1_ant_response_learning.{csv,json}` | Bundled `data/stroeymeyt2018_ant_level_qpcr.csv` (+ optional `$TNC_STROEYMEYT_DIR` raw colony contact logs for duration/tie features; 11 models, unconstrained I-spline, Tobit LOD &amp; above-LOD controls) |
| `fig45_programme` | `experiments/theory_benchmarks/exp_fig45_exp2_ant_trophallaxis.py` | `fig45_exp2_trophallaxis.{csv,json}` | Greenwald *et al.* (*eLife* 2018) source data (`$TNC_GREENWALD_DIR`; 3 colonies, 1,125 finite interactions, early→late satiation transfer &amp; 3-colony LOCO) |
| `fig45_programme` | `experiments/theory_benchmarks/exp_fig45_exp3_bird_reinforcement.py` | `fig45_exp3_bird_reinforcement.{csv,json}` | Wild, Alarcón-Nieto &amp; Aplin (*PLOS Biology* 2025, Zenodo `16930533`, `$TNC_TITS_DIR`; 618k RFID events, 280 birds, same vs.\ distinct demonstrators &amp; conformity audit) |
| `fig45_programme` | `experiments/theory_benchmarks/exp_fig45_exp4_ibl_surrogates_af.py` | `fig45_exp4_ibl_surrogates.{csv,json}` | IBL Brain-Wide Map public ONE/S3 archive (`$TNC_IBL_BWM_DIR`; 61 sessions, 60 unique mice, 12 labs, Tiers A–F + simultaneous max-$t$ bands) |
| `fig45_programme` | `experiments/theory_benchmarks/exp_fig45_exp5_optogenetics.py` | `fig45_exp5_optogenetics.{csv,json}` | Bounds &amp; Adesnik (*Nat.\ Neurosci.* 2025, Zenodo `15132759`, `$TNC_OPTO_DIR`; 41 sessions, 10 mice, 1,650 zero-visual holographic trials, pure `h5py` reader) |
| `fig45_programme` | `experiments/physical_wireless/exp_fig45_exp6_7_multihop_certified.py` &amp; `run_live_iotlab_exp6_7.py` | `fig45_exp6_wireless_multihop.{csv,json}`, `fig45_exp7_certified_control.{csv,json}`, `fig45_exp6_7_live_iotlab_463692.csv`, `experiments/physical_wireless/results_hardware/exp6_7_463692/` | Bundled FIT IoT-LAB Grenoble M3 traces (`330` prior + `144` live 40-node multi-hop `EXP_ID=463692` runs with OML energy &amp; SHA-256 lock) + heterogeneous-$p_e$ strict-time kernels |
| `fig45_programme` | `experiments/theory_benchmarks/exp_fig45_exp8_reversal_boundary.py` | `fig45_exp8_reversal_boundary.{csv,json}`, `fig45_exp8_robotarium_boundary.csv` | Go 1.22+ (live 64-node UDP4 sockets) + `rps.robotarium` full-physics CVXOPT simulator (threshold-free SNR calibration) |
| `fig45_programme` | `experiments/prospective_wild/exp_fig45_exp9_hetero_gossipsub.py` | `fig45_exp9_hetero_gossipsub.{csv,json}` | Go 1.22+ (`experiments/prospective_wild/libp2p_gossipsub/cmd/hetero_adaptive_bench`) + Linux `unshare -rn` / `tc netem` |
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

## 4. Formal verification

The [Lean project](../lean/) supplies the mechanized core results and the audit. The Supplementary Information specifies their scope. The response-equivalence and sharp-sensitivity corollary in A4 and the midpoint, residual and heterogeneous-link corollaries in C5 are proved directly in the paper.

To verify locally (requires `elan`):

```bash
cd lean
lake exe cache get
lake build --wfail
lake env lean Audit/CurvatureAxiomAudit.lean
python3 scripts/check_lean_placeholders.py
```
