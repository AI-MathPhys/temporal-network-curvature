# Figures in the paper

The revised [Figure 1](fig1_temporal_atlas.pdf), [S2](figB2_atlas_structural_geometry.pdf) and [S3](figB3_atlas_timing_and_dynamics.pdf) use the [fixed-reference map](../data/atlas_consolidated/figure_inputs/fixed_reference/). The 24 PDFs below match the illustrations embedded in the v1.3.1 manuscript. Use the [corrected tables](../docs/atlas_v1.3/) for current estimates.

[Paper and Supplementary Information](../manuscript/Temporal_Network_Curvature_manuscript.pdf) · [Figure manifest](manifest.csv) · [Reproduction guide](../docs/REPRODUCIBILITY.md)

Select a figure number for the original vector PDF. The page numbers refer to the 106-page manuscript. The last column gives a starting point for the evidence behind each figure. Use the printed numbers below when citing the paper. Some file names retain earlier numbering.

## Main figures

| Figure | Page | Topic | Related analysis |
| --- | ---: | --- | --- |
| [1](fig1_temporal_atlas.pdf) | 3 | Diversity and emergent organization across the Temporal Network Atlas | [Atlas observations](../data/atlas_consolidated/figure_inputs/network_panels.csv) |
| [2](fig2_curvature_principle.pdf) | 5 | A universal curvature principle determines when local responses agree and when they diverge | [Ordering and response](../data/atlas_consolidated/) |
| [3](fig3_spreading_crossovers.pdf) | 7 | Causal interaction geometry predicts collective spreading and quantifies its limits | [Predictions and horizons](../data/atlas_consolidated/figure_inputs/) |
| [4](fig4_biology_observation.pdf) | 9 | Repeated encounters and the timing of collective activity in living systems | [Biological measurements](../data/fig45_exp1_ant_response_learning.csv) |
| [5](fig5_prediction_control.pdf) | 12 | Response-dependent reversals and predictive control of collective behaviour | [Prediction and control](../docs/field-experiments.md) |

## Supplementary figures

| Figure | Page | Topic | Related analysis |
| --- | ---: | --- | --- |
| [S1](figS1_descriptor_robustness.pdf) | 36 | Temporal descriptors and robustness | [Stability](../data/atlas_consolidated/adjusted_stability.csv) |
| [S2](figB2_atlas_structural_geometry.pdf) | 39 | Structural organization across 387 observations | [Display coordinates](../data/atlas_consolidated/figure_inputs/fixed_reference/display_coordinates.csv) · [Structural descriptors](../data/atlas_consolidated/figure_inputs/network_panels.csv) |
| [S3](figB3_atlas_timing_and_dynamics.pdf) | 40 | Timing and response on the structural map | [Display coordinates](../data/atlas_consolidated/figure_inputs/fixed_reference/display_coordinates.csv) · [Network overlays](../data/atlas_consolidated/figure_inputs/network_panels.csv) |
| [S4](figS4_response_curvature.pdf) | 43 | Ordering and response across horizons and probabilities | [Ordering and response](../data/atlas_consolidated/ordering.csv) |
| [S5](figS12_alt_reference_models.pdf) | 45 | Reference-dependent interaction concentration and spreading | [Reference models](../data/exp1_alt_reference_benchmarks.csv) |
| [S6](figS5_spreading_robustness.pdf) | 56 | Predictive accuracy and crossover heterogeneity | [Crossovers](../data/atlas_consolidated/crossing_detection.csv) |
| [S7](figS7_retrospective_perturbations.pdf) | 59 | Predicting spreading responses across biological and technological perturbations | [Perturbations](../data/fig45_perturbations_strict_upgrade.csv) |
| [S8](figS9_prospective_validation.pdf) | 61 | Conditional reach prediction and limits of forecasting on newly acquired public interaction streams | [Public streams](../experiments/prospective_wild/) |
| [S9](figS6_biological_validation.pdf) | 65 | Robustness and cross-cohort generalization of nonlinear pathogen-transfer models | [Colony holdouts](../data/stroeymeyt2018_cross_cohort_holdout.csv) |
| [S10](figS13_songbird_information_diffusion.pdf) | 69 | Trial-blocked biological validation on wild-songbird food-patch discoveries | [Discovery trials](../data/exp2_songbird_nbda_summary.csv) |
| [S11](figS10_observation_effects.pdf) | 74 | Temporal observation reshapes apparent organization and the inferred dynamical response | [Observation operators](../data/atlas_consolidated/matched_operators.csv) |
| [S12](encounters.pdf) | 79 | Response-relevant information under alternative encounter definitions | [Encounters](../experiments/trajectory_robustness/) |
| [S13](figS8_live_communication.pdf) | 85 | Experimental prediction and control of collective responses in live communication networks | [Local communication](../experiments/live_testnet/) |
| [S14](figE_robotarium.pdf) | 89 | From repeated information exposure to physical collective behaviour | [Robotarium](../experiments/physical_robotarium/physical_runs/) |
| [S15](figE_wireless_allocation.pdf) | 91 | Physical radio propagation at matched offered budgets and measured energy | [Radio hardware](../experiments/physical_wireless/results_hardware/) |
| [S16](figE_certified_wireless.pdf) | 94 | Certified model-based control and its limits on physical radio hardware | [Radio controls](../experiments/physical_wireless/) |
| [S17](figE_capacity_prediction.pdf) | 97 | Capacity-limited communication and predictive transfer on a single physical host | [Capacity experiments](../data/exp3_gossipsub_capacity_summary.csv) |
| [S18](figE_wan_transfer.pdf) | 101 | Wide-area transfer of capacity-aware publisher phases | [Wide-area tests](../experiments/distributed_gossipsub/wan_2026/) |
| [S19](figE_capacity_crossover.pdf) | 105 | Prospective reversal between two concave capacity responses | [Crossover confirmation](../experiments/distributed_gossipsub/wan_2026/capacity48/confirmation/) |

## Reading the source tables

- For Figure 1, use the [clock intervals](../data/atlas_consolidated/clock_groups.csv), [marginal fits](../data/atlas_consolidated/figure_inputs/fit_counts.csv), [primary and sensitivity analyses](../supplementary_data_1/propensity_results.csv) and [size-adjusted stability](../data/atlas_consolidated/figure_inputs/stability.csv). Panel c uses the original, family-weighted classification and the rounding plus clipping condition at twice the mean positive node gap.
- For Figures 3 and S6, the [horizon counts](../data/atlas_consolidated/figure_inputs/ladder.csv) distinguish a fixed panel of 73 from the observations available at each horizon. The [regime table](../data/atlas_consolidated/trajectory_regimes.csv) gives the transition counts for both panels. Use the rows marked **updated**. The forward-detection comparison includes multiple crossings.
- For the historical figure list and its experimental sources, see the [earlier reproducibility guide](https://github.com/AI-MathPhys/temporal-network-curvature/blob/2775880310405ba99c44514e339600a005185120/docs/REPRODUCIBILITY.md). Additional diagnostic PDFs outside this index are retained for earlier analyses.
