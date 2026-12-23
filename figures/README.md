# Figures and source data

[Submission PDF](../manuscript/Temporal_Network_Curvature_manuscript.pdf) · [LaTeX figures](../manuscript/figures.tex) · [Labels, pages and checksums](manifest.csv) · [Reproduction guide](../docs/REPRODUCIBILITY.md)

Select a figure number to open its vector PDF. Page numbers refer to the 116-page manuscript, including Supplementary Information A–H.

Each filename and LaTeX label share the printed figure number and a short title. For example, Figure S5 uses `figS5_reference_models.pdf` and `fig:S5_reference_models`.

## Main figures

| Figure | PDF page | Caption | Evidence |
| --- | ---: | --- | --- |
| [1](fig1_temporal_atlas.pdf) | 3 | Diversity and emergent organization across the Temporal Network Atlas | [Atlas observations](../data/atlas_consolidated/figure_inputs/network_panels.csv) |
| [2](fig2_curvature_principle.pdf) | 5 | A universal curvature principle determines when local responses agree and when they diverge | [Ordering and response](../data/atlas_consolidated/) |
| [3](fig3_spreading_crossovers.pdf) | 7 | Branching and saturation along causal pathways determine the consequences of temporal organization for spreading | [Predictions and horizons](../data/atlas_consolidated/figure_inputs/) |
| [4](fig4_biology_observation.pdf) | 9 | Biological responses to repeated encounters and the temporal organization of neuronal activity | [Biological measurements](../data/fig45_exp1_ant_response_learning.csv) |
| [5](fig5_prediction_control.pdf) | 12 | Changing the response reverses which allocation performs best | [Prediction and control](../docs/field-experiments.md) |
| [6](fig6_operational_applications.pdf) | 15 | Choosing interventions with incomplete information about responses and future contacts | [Interventions and measurements](../data/response_control/) |

## Supplementary figures

| Figure | PDF page | Caption | Evidence |
| --- | ---: | --- | --- |
| [S1](figS1_descriptor_robustness.pdf) | 40 | Temporal descriptors and robustness | [Stability](../data/atlas_consolidated/adjusted_stability.csv) |
| [S2](figS2_structural_map.pdf) | 43 | Structural organization across 387 observations | [Display coordinates](../data/atlas_consolidated/figure_inputs/fixed_reference/display_coordinates.csv) · [Structural descriptors](../data/atlas_consolidated/figure_inputs/network_panels.csv) |
| [S3](figS3_timing_dynamics.pdf) | 44 | Timing and response on the structural map | [Display coordinates](../data/atlas_consolidated/figure_inputs/fixed_reference/display_coordinates.csv) · [Network overlays](../data/atlas_consolidated/figure_inputs/network_panels.csv) |
| [S4](figS4_response_curvature.pdf) | 47 | Ordering and response across horizons and probabilities | [Ordering and response](../data/atlas_consolidated/ordering.csv) |
| [S5](figS5_reference_models.pdf) | 49 | Reference-dependent interaction concentration and spreading | [Reference models](../data/exp1_alt_reference_benchmarks.csv) |
| [S6](figS6_spreading_robustness.pdf) | 60 | Predictive accuracy and crossover heterogeneity | [Crossovers](../data/atlas_consolidated/crossing_detection.csv) |
| [S7](figS7_retrospective_perturbations.pdf) | 63 | Predicting spreading responses across biological and technological perturbations | [Perturbations](../data/fig45_perturbations_strict_upgrade.csv) |
| [S8](figS8_prospective_validation.pdf) | 65 | Conditional reach prediction and limits of forecasting on newly acquired public interaction streams | [Public streams](../experiments/prospective_wild/) |
| [S9](figS9_biological_validation.pdf) | 69 | Robustness and cross-cohort generalization of nonlinear pathogen-transfer models | [Colony holdouts](../data/stroeymeyt2018_cross_cohort_holdout.csv) |
| [S10](figS10_songbird_diffusion.pdf) | 73 | Trial-blocked biological validation on wild-songbird food-patch discoveries | [Discovery trials](../data/exp2_songbird_nbda_summary.csv) |
| [S11](figS11_observation_effects.pdf) | 78 | Temporal observation reshapes apparent organization and the inferred dynamical response | [Observation operators](../data/atlas_consolidated/matched_operators.csv) |
| [S12](figS12_encounter_definitions.pdf) | 83 | Response-relevant information under alternative encounter definitions | [Encounters](../experiments/trajectory_robustness/) |
| [S13](figS13_live_communication.pdf) | 89 | Experimental prediction and control of collective responses in live communication networks | [Local communication](../experiments/live_testnet/) |
| [S14](figS14_robotarium.pdf) | 92 | From repeated information exposure to physical collective behaviour | [Robotarium](../experiments/physical_robotarium/physical_runs/) |
| [S15](figS15_wireless_allocation.pdf) | 95 | Physical radio propagation at matched offered budgets and measured energy | [Radio hardware](../experiments/physical_wireless/results_hardware/) |
| [S16](figS16_certified_wireless.pdf) | 97 | Certified model-based control and its limits on physical radio hardware | [Radio controls](../experiments/physical_wireless/) |
| [S17](figS17_capacity_prediction.pdf) | 100 | Capacity-limited communication and predictive transfer on a single physical host | [Capacity experiments](../data/exp3_gossipsub_capacity_summary.csv) |
| [S18](figS18_wan_transfer.pdf) | 104 | Wide-area transfer of capacity-aware publisher phases | [Wide-area tests](../experiments/distributed_gossipsub/wan_2026/) |
| [S19](figS19_capacity_crossover.pdf) | 107 | Prospective reversal between two concave capacity responses | [Crossover confirmation](../experiments/distributed_gossipsub/wan_2026/capacity48/confirmation/) |
| [S20](figS20_singapore_recalibration.pdf) | 111 | Local recalibration on Singapore routes at fixed receiver allocations | [1,284 trials and analysis](../experiments/distributed_gossipsub/wan_2026/resource_sub/results_1284/) |
| [S21](figS21_intervention_robustness.pdf) | 114 | Response uncertainty, transfer and the coverage of intervention decisions | [Decision analysis](../data/response_control/) |

## Reading the panels

- For Figure 1, use the [clock intervals](../data/atlas_consolidated/clock_groups.csv), [marginal fits](../data/atlas_consolidated/figure_inputs/fit_counts.csv), [primary and sensitivity analyses](../supplementary_data_1/propensity_results.csv) and [size-adjusted stability](../data/atlas_consolidated/figure_inputs/stability.csv). Panel c uses the primary family-weighted classification and the rounding plus clipping condition at twice the mean positive node gap.
- For Figures 3 and S6, the [horizon counts](../data/atlas_consolidated/figure_inputs/ladder.csv) distinguish a fixed panel of 73 from the observations available at each horizon. The [regime table](../data/atlas_consolidated/trajectory_regimes.csv) gives the transition counts for both panels. Use the rows marked **updated**. The forward-detection comparison includes multiple crossings.
