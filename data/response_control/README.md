# Choosing interventions under uncertainty

[Figure 6](../../figures/fig6_operational_applications.pdf) · [Figure S20](../../figures/wan_sg696.pdf) · [Figure S21](../../figures/figS21_intervention_robustness.pdf) · [Methods and code](../../experiments/response_control/) · [Proposition H.1](../../lean/Curvature/DecisionBounds.lean)

The analyses in Part H distinguish uncertainty about the response on a given contact record from the loss incurred when a decision is transferred to another record. Each application has its own outcome and denominator.

## Panel data

| Panel | Evidence | How to read it |
| --- | --- | --- |
| 6a and S21a | [Cost and saturation grid](resources/cost_phase_diagram.csv) · [Source-specific responses](resources/cost_heterogeneity_curves.csv) | With a 20% edit budget and a cost of two percentage points, 285 of 349 networks exceed the tolerance for every available rule. Imposing saturation by four contacts reduces the count to 71. |
| 6a and S21b–c | [Window estimates](resources/drift_decomposition.csv) · [Decision summaries](resources/drift_cures_summary.csv) | Use `fixed_6win` for the same 93 networks at every training length. At five windows, the mean-contrast rule fails in 25 of 90 qualifying cases. The all-window rule fails in 3 of 40, with 53 decisions left open. |
| 6b and S20 | [Trial records and regional contrasts](../../experiments/distributed_gossipsub/wan_2026/resource_sub/results_1284/) · [Provisioning](resources/drift_sla_provisioning.csv) | The Singapore experiment comprises 696 of 1,284 assignments. Compare policies within deployment and topology. F2a and F2b describe the two segments of an interrupted deployment. |
| 6c and S21d | [Human contact rankings](resources/contact_tracing_human.csv) · [38 site-days](resources/facility_audit.csv) · [Colony outcomes](resources/contact_tracing_ants.csv) | Average days within each site, then give each of the six sites equal weight. The human outcome is a model score. The ant comparison uses measured fungal detection in 22 colonies. |
| 6d, practice | [Recall curves](resources/duolingo_dose_curves.csv) · [Within-learner contrasts](resources/duolingo_within_user_fe.csv) · [Allocations](resources/duolingo_t8_allocation.csv) | The four-trial contrast is 4.76 percentage points using pooled means and 1.36 after matching learners, days and retention intervals. Error status was observed during practice. |
| 6d, advertising | [Exposure groups](resources/star_digital_regimes.csv) · [Unrounded differences and intervals](resources/star_digital_summary.json) | The assignment randomized ad content. Impression frequency depended on browsing, so the difference between frequency groups is descriptive. |

**Precision of the advertising contrast.** The two arm differences are 5.8191376 and 0.2644844 percentage points. Subtracting before rounding gives 5.5546532, or **5.55** to two decimals. Subtracting the displayed values, 5.82 and 0.26, gives **5.56** as printed in Figure 6d. The underlying estimates and bootstrap interval are in `jump_gt5_vs_le5`.

## Inputs to the decision analyses

The [source register](sources.csv) connects IDs to families. [Eligibility](eligibility.csv) and [intervention constraints](intervention_constraints.csv) record the sampled windows and permitted edits. The [candidate rank spectra](candidate_spectra.parquet) and [capacity contrasts](envelopes.parquet) support a rerun of the cost and transfer calculations without obtaining individual event records.

[Reactive tracing](resources/reactive_tracing.csv), [rolling histories](resources/multiday_rolling.csv), [budget substitution](resources/budget_substitution.csv), [outbreak simulations](resources/contact_tracing_sir.csv), [held-out recall](resources/duolingo_cv_prediction.csv) and [advertising channels](resources/star_digital_channels.csv) provide the additional Part H comparisons.
