# Temporal Network Atlas | Completion and expansion

This directory records the expansion before [horizon recovery](../atlas_coverage/). Use the [consolidated trajectory tables](../atlas_consolidated/) for the updated horizon and crossing estimates. The primary spreading measurements here are unchanged.

**Research candidate, 19 December 2026.** The historical 381-network inputs and all previously computed results remain in their original files. Recovery fills computational gaps in a separate table. The expansion also corrects two historical records, so a difference between the completed and expanded panels can reflect both new systems and corrected inputs.

[Methods and rerun instructions](../../experiments/atlas_expansion/README.md) · [Source and rights review](sources.csv) · [Inventory](inventory.csv) · [Data checks](VALIDATION.md)

## Which findings survive?

Temporal dynamic message passing (DMP) remains a close predictor of the shift in simulated SI reach across panels. The direction is positive when the shuffled network reaches more nodes. Errors below are mean absolute errors in natural-log units, giving each canonical family equal total weight. The midpoint is the centre of the deterministic interval on that scale.

| Primary panel | Observations | Families | Two-hop | Midpoint | DMP | Certified signs |
|---|---:|---:|---:|---:|---:|---:|
| Frozen | 341 | 142 | .329 | .132 | .130 | 65 |
| Recovered only | 7 | 7 | .097 | .054 | .017 | 3 |
| Completed historical | 348 | 149 | .318 | .128 | .125 | 68 |
| New elapsed-time sources | 5 | 5 | .124 | .144 | .060 | 2 |
| Corrected and expanded | 354 | 154 | .315 | .130 | .122 | 70 |

See [accuracy](accuracy.csv), [external predictions](external_predictions.csv) and [family-grouped and domain-held-out refits](refit_residual_cv_benchmark.csv). The expanded family-weighted DMP correlation is .979. The refitted mechanistic residual model has cross-validated error .124, close to .122 for DMP. With only five independent new families, differences between predictors on that panel remain uncertain. For example, the family bootstrap interval for DMP error spans approximately .005–.133. The small reduction in global error does not demonstrate an improvement in the method.

![Simulated reach and competing predictions](figures/reach.png)

### What recovery changes

All 41 previously unresolved settings now have evaluated results. Seven are primary and 34 are secondary. The completed series covers all 40 eligible higher-order observations. See [the recovery rows](recovered.csv), [complete historical grid](completed_spreading.csv), [native higher-order comparisons](native_order.csv) and [computational profiles](runtime.csv).

The two-hop estimate gives the wrong point direction on Enron and SAP SALT. DMP comes closer on these observations. On SOMAR, the primary pairwise shift is +.102 (simulation SE .057). The unit and quorum simulations give +.070 and −.404. These use different transmission rules and smaller auxiliary simulation budgets. A point sign change alone is insufficient evidence for an empirical response reversal.

### What expansion changes

The corrected structural panel has 387 observations in 174 families. Replace MOOC, split the original school record into two separate clocks within its existing family, and add five observations from new families. The corresponding primary comparison has 354 observations in 154 families. The flow view shares MAWI provenance with packets and enters a separate sensitivity panel. No new independent observation was found in a previously represented family beyond the corrections and alternate view.

[Repeated grouping](frequencies.csv) retains a similar split under the original budget priority rule. The expanded multiplicative share is 66.3% across 103 qualifying families. The expanded analysis has 177 qualifying observations. In a separate [one-million-event sensitivity](large_stream_blocks.csv), Alibaba changes from inconclusive to multiplicative and RIPE from inconclusive to additive. Google and Nasdaq still lack adequate support. Timing and repeated-partner evidence depend on the observation window.

The crossing-spectrum share at ten mean gaps is 41.6% in the historical panel and 42.2% in the expansion after weighting by family. Of the 68 expanded observations with all eight horizons, 36 exhibit a single change from acceleration to suppression and one exhibits the opposite change. Eight have multiple changes. Both school years belong to the same family. None of the five new archives spans the full ladder in its fixed block, so they cannot independently validate the eight-horizon asymmetry.

![Refitted structural geometry and simulation horizons](figures/geometry.png)

The nine-region Louvain and Leiden consensus partitions have adjusted Rand index .958. This measures agreement between algorithms on this panel. The [refitted descriptive regions](refit_geometry.csv) are separate from transferred historical labels. The stage-six partition has 140 locally sufficient cases, 107 high-frontier finite-size cases and 107 deep-branching cases. These labels result from a new descriptive fit.

### What remains uncertain

- On Alibaba, two-hop error is about .010 and DMP error .082. Google has the largest DMP discrepancy among the five at .194, with a simulation SE of .341. There is no uniform winner.
- Packet and flow estimates on MAWI are −.332 (SE .176) and +.022 (SE .169). The first 150,000 records span 0.683 and 4.822 seconds respectively. Packet repetition, protocol selection and time coverage all change. This comparison cannot isolate a causal effect of the flow definition.
- In the [observation checks](stability.csv), family-mean rank correlations for simulated shifts are .758 under rounding, .599 under clipping, .817 under half retention and .761 under half truncation. Operator eligibility differs. The original group-size safeguard limits simulation after participant unions. Structural descriptors remain available for eligible transforms.
- The SI model acts on participating pairs, even where the underlying record has a direction. A stock and order, machine and task, or peer and collector are distinct kinds of observation. These results concern modeled propagation on their incidence structure.

## Independently measured endpoints

![Physical and computing outcomes](figures/measured.png)

The [14 km urban fibre data](https://doi.org/10.5281/zenodo.13369496) report fidelity of 99.04% without background at 40 seconds of drift and 96.24% at 160 seconds. Corresponding values with background are 93.70% and 90.71%. Detector time tags alone do not establish the denominator of attempted entanglements. The nine settings support an observed fidelity comparison, with no SI interpretation.

For [Google scheduling](audit_google_load.csv), the finish share among schedules with a matched termination falls from 46.9% for one start per machine-minute to 11.7% for four to seven starts. Workload mix, censoring and rescheduling can all affect that association. [Alibaba response times](audit_cloud_load.csv) are service-second summaries, and [Nasdaq execution-message shares](audit_nasdaq_activity.csv) use symbol-minutes. Neither supports a causal saturation claim without further controls.

## Reading the files

Each CSV has a matching Parquet table. The [inventory](inventory.csv) reconciles 1,537 existing source records. The nonredundant count rises from 4,701,806,327 to 5,818,356,287 with elapsed-time additions. The Dryad robot swarm contributes 147,018 verified events on 840 nodes. Correcting this entry removes 92,613 events from the earlier count. The network analyses already used the corrected stream. The elapsed inventory also excludes 14,146 undated Mangal rows. Including the slot-indexed successful SOL transfers gives 6,032,923,685 under a different clock scope. The latter includes zero-value instructions and self-transfers. Failed instructions, flows and detector hits do not increase either primary total.

- [New eligibility and descriptors](new_eligibility.csv), [clocks](clocks.csv), [baseline propensity](new_group_propensity.csv), [priority-selected propensity](propensity_selected.csv) and [sensitivity](new_group_propensity_sensitivity.csv) give observation-level inputs.
- [Full spectra](rank_spectra.csv), [kernel results](new_multiplicity.csv), [simultaneous support](new_ordering_bootstrap.csv), [response grid](phase_grid.csv), [reinforcement](reinforcement.csv) and [alternative references](alternative_references.csv) separate the primary and legacy protocols.
- [Simulation settings](new_spreading.csv), [ladder curves](new_horizon_ladder_curves.csv), [crossovers](new_crossovers.csv), [observation operators](new_observation_robustness.csv), [expanded primary table](expanded_primary.csv) and [residual mechanisms](refit_residual_mechanisms.csv) contain the figure inputs. The figures directory also provides vector PDFs.
- Columns named stream identify private reconstructions. Dataset IDs connect to the source catalogue. School IDs append a year to the original ID. The flow ID appends a flow suffix. Blank values indicate unsupported or unevaluated quantities. Reuse requires source-specific attribution. No event-level expansion payload is distributed here.
