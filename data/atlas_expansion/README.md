# Atlas source processing and prediction

[Source register](sources.csv) · [Validation](VALIDATION.md) · [Analysis protocol](../../experiments/atlas_expansion/) · [Consolidated estimates](../atlas_consolidated/)

## Sample and observation units

The [inventory](inventory.csv) gives the paper total in the `elapsed_time_additions` row. Across 370 contributing records in 181 families there are **5,818,356,287 nonredundant elapsed-time events**. This count includes 147,018 observations of the Dryad robot swarm and 131,843 dated Mangal interactions. Slot-indexed transfers, alternate flow representations and detector hits are separate.

The [structural panel](../atlas_consolidated/figure_inputs/network_panels.csv) contains 387 networks in 174 families. The primary spreading comparison uses 354 networks in 154 families. See [eligibility](../../supplementary_data_1/analysis_eligibility.csv) for individual decisions and [horizon coverage](../atlas_coverage/) for repeated measurements.

## Predictive evaluation

The [transfer test](accuracy.csv) scores five held-out families. The [refit](refit_residual_cv_benchmark.csv) evaluates family-grouped splits and held-out domains. A positive spreading shift means that shuffling timestamps increases reach. Compare estimates only within a common evaluation design.

## Reading the files

- [Eligibility and descriptors](new_eligibility.csv), [clocks](clocks.csv), [baseline propensity](new_group_propensity.csv), [priority-selected propensity](propensity_selected.csv) and [sensitivity](new_group_propensity_sensitivity.csv) give observation-level inputs.
- [Full spectra](rank_spectra.csv), [kernel results](new_multiplicity.csv), [simultaneous support](new_ordering_bootstrap.csv), [response grid](phase_grid.csv), [reinforcement](reinforcement.csv) and [alternative references](alternative_references.csv) describe the analysis conditions.
- [Simulation settings](new_spreading.csv), [ladder curves](new_horizon_ladder_curves.csv), [crossovers](new_crossovers.csv), [observation operators](new_observation_robustness.csv), [expanded primary table](expanded_primary.csv) and [residual mechanisms](refit_residual_mechanisms.csv) contain the figure inputs. See the [paper figures](../../figures/) for the plotted comparisons.
- Columns named stream identify private reconstructions. Dataset IDs connect to the source catalogue. School IDs append a year to the original ID. The flow ID appends a flow suffix. Blank values indicate unsupported or unevaluated quantities. Reuse requires source-specific attribution. No event-level expansion payload is distributed here.
