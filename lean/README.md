# Lean proofs for the curvature principle

[Submission PDF](../manuscript/Temporal_Network_Curvature_manuscript.pdf) · [Library](Curvature.lean) · [Axiom audit](Audit/CurvatureAxiomAudit.lean)

The tables follow the **14 numbered mathematical statements** in the Supplementary Information. Page numbers refer to the full PDF. Several declarations can support one result. The axioms audit counts declarations separately and includes auxiliary results.

## A. From repeated contacts to local responses

| Result | Page | Lean declarations and scope |
| --- | ---: | --- |
| A.1 · Marginal-response representation | 34 | [Finite ensembles](Curvature/MultiplicitySpectrum.lean) `marginal_response_representation` and [countable multiplicities](Curvature/DecisionBounds.lean) `pooled_marginal`. The latter assumes absolute summability of the joint rank contributions. |
| A.2 · Multiplicity-spectrum representation | 34 | [`multiplicity_spectrum_representation` and `multiplicity_spectrum_representation_countable`](Curvature/MultiplicitySpectrum.lean). The countable case requires summability of the absolute second differences weighted by the tail. |
| A.3 · Necessary and sufficient ordering | 35 | [`multiplicity_ordering_iff`](Curvature/MultiplicityOrdering.lean) and [`CountableContactEnsemble.ordering_iff`](Curvature/DecisionBounds.lean). The class requires a positive first response. |
| A.4 · Crossing spectra | 35 | [`crossing_spectra_opposite_orderings`](Curvature/MultiplicityOrdering.lean) and [`crossing_spectra`](Curvature/DecisionBounds.lean) use the two witnessing capacities. |
| A.5 · Complete response representation and exact sensitivity | 35 | [`response_distance`](Curvature/DecisionBounds.lean) proves equality of the two real suprema for countable multiplicities. `response_sensitivity_iff` gives the finite form for every error tolerance. The zero-distance case gives equivalence. [`equal_spectra_equal_response`](Curvature/MultiplicityOrdering.lean) handles general finite kernels. |
| A.6 · Curvature of a general hit threshold | 36 | [`single_hit_curvature_neg`, `rhit_curvature_formula` and `rhit_curvature_sign_boundary`](Curvature/ThresholdCurvature.lean) cover the one-hit and higher-threshold cases. `six_contact_reversal_example` checks Figure 1e. |

A finite ensemble is a weighted collection of integer partner multiplicities. A countable ensemble stores the total nonnegative weight at each multiplicity and has finite, positive contact volume. These are the pooled objects after averaging over contact records. The first marginal rank in the paper is indexed by zero in the Lean sums.

## C. From paths to certified reach

| Result | Page | Lean declarations and scope |
| --- | ---: | --- |
| C.1 · Transmission via a specified intermediary | 52 | [`TemporalGraph.first_exposure_escape_explicit`](Curvature/TwoHopReachability.lean), with the streaming and batch recurrences. |
| C.2 · Exact two-hop reachability | 53 | [`TemporalGraph.exact_twohop_reachability`](Curvature/TwoHopReachability.lean) for finite pairwise graphs with independent contact openings. Paths use strictly increasing times. |
| C.3 · Branching and saturation | 54 | [`branching_saturation_decomposition`](Curvature/TwoHopReachability.lean) gives the log identity for positive reach quantities. |
| C.4 · Certified multi-hop reach and reversal | 54 | [`TemporalGraph.certified_multihop_sandwich_exact` and `certified_spreading_reversal_exact`](Curvature/CertifiedBounds.lean) use a common opening probability. `certified_sandwich_ensemble_average` gives the finite weighted comparison. |
| C.5 · Minimax contrast and two-hop residual | 55 | [`log_contrast_bounds`, `interval_minimax`, `log_contrast_midpoint` and `two_hop_log_residual`](Curvature/ReachIntervals.lean) prove the interval, unique minimizer, geometric-mean expression and residual bounds. |
| C.6 · Link-probability uncertainty | 56 | [`coupled_full_reach_mono` and `coupled_mean_mono`](Curvature/ReachIntervals.lean) verify path inclusion and monotonicity using common eventwise thresholds. `endpoint_reach_certificate`, `weighted_reach_certificate` and `strict_policy_order` give the comparison once pointwise certificates are supplied. |

**Scope of C.6.** The graph construction for C.4 uses a common probability. The derivation of the pointwise two-hop and upper recurrences for different probabilities on different events remains in the paper. The Lean proof of C.6 takes the endpoint inequalities as hypotheses. The log comparison uses the same positive-reach algebra as C.5.

## E and H. Observation and intervention

| Result | Page | Lean declarations and scope |
| --- | ---: | --- |
| E.1 · Conditional contraction of log-hazard heterogeneity | 76 | [`conditional_contraction_log_hazard_measure`](Curvature/ObservationContraction.lean) uses nested sigma-fields on a probability space. It assumes coordinate and gap integrability explicitly. Strict contraction requires a nonconstant coordinate difference on a set of positive probability. |
| H.1 · Worst-case regret under a shared concave response | 108 | [`capacity_regret_attained`](Curvature/DecisionBounds.lean) exhibits a capacity and competitor attaining the bound for finite schedules with fixed costs. Take the cutoff at the largest contact count, or at a smaller common saturation limit. The response is normalized at zero and one. |

[Domain extensions](Curvature/DomainExtensions.lean) include the embedded XOR calculation and other auxiliary identities. Part G reports experiments. The proofs cover mathematical statements, and the [empirical checks](../docs/REPRODUCIBILITY.md) cover the reported data.

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan). Run the following commands in `lean/` with the pinned Lean and Mathlib 4.30.0 dependencies.

```sh
lake exe cache get
lake build --wfail
lake env lean -DwarningAsError=true Audit/CurvatureAxiomAudit.lean
python scripts/check_lean_placeholders.py
```

The build treats warnings as errors. The audit prints the dependencies of 71 declarations. The permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`. The Python scanner checks project-owned Lean files for placeholders and new axiom declarations.
