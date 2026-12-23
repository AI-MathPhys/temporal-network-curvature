# Lean proofs for the curvature principle

[Zenodo preprint](https://doi.org/10.5281/zenodo.25469638) · [Paper PDF](../manuscript/Temporal_Network_Curvature_manuscript.pdf) · [Library](Curvature.lean) · [Axiom audit](Audit/CurvatureAxiomAudit.lean) · [Verification commands](#verify-the-library)

The library covers the **14 numbered mathematical statements** in the Supplementary Information. The tables below give the page in the full paper and the declarations to inspect. All declarations live in the `Curvature` namespace.

## How the proofs fit together

| Starting point | What the library derives | Used in |
| --- | --- | --- |
| [Rank spectra](Curvature/Response/Spectrum.lean) | One [spectral identity](Curvature/Response/Contrast.lean) gives ordering, crossings, sensitivity and an attaining capacity for both finite and countable ensembles. [Capacity kernels](Curvature/Response/Capacity.lean) also identify the worst-case response for a decision with fixed costs. | A.1–A.5, H.1 |
| [Independent contact openings](Curvature/MathlibExt/ProductBernoulli.lean) | A fresh batch contributes only when an eligible target was previously unreached. This gives the [exact update](Curvature/Reach/Transmission.lean) for a specified intermediary and the [upper update](Curvature/Reach/Propagation.lean) for longer paths. | C.1–C.4, C.6 |
| [Reach bounds](Curvature/Reach/Bounds.lean) | [Monotonicity of the product law](Curvature/MathlibExt/BernoulliOrder.lean) extends the bounds to uncertain rates. The same [interval calculations](Curvature/MathlibExt/LogIntervals.lean) handle fixed and uncertain log contrasts. | C.4–C.6 |
| [Log-sum-exp](Curvature/MathlibExt/LogSumExp.lean) | The supporting-plane inequality controls the size of the gap and gives conditional contraction, including its strict case. | E.1 |

Use `import Curvature` for the whole library. Smaller imports such as `Curvature.Response.Comparison` and `Curvature.Reach.Uncertainty` bring in just the relevant dependencies.

## A. From repeated contacts to local responses

| Statement | Page | Lean entry points |
| --- | ---: | --- |
| A.1 · Marginal-response representation | 34 | [`marginal_response_representation` and `pooled_marginal`](Curvature/Response/Spectrum.lean) express the contact-weighted marginal response. The countable case assumes absolute summability of the joint rank contributions. |
| A.2 · Multiplicity-spectrum representation | 34 | [`multiplicity_spectrum_representation`, `multiplicity_spectrum_representation_countable` and `integrable_difference`](Curvature/Response/Spectrum.lean) allow unequal contact volumes. Each countable tail must be summable against the absolute second differences. |
| A.3 · Necessary and sufficient ordering | 35 | [`IsSpectralContrast.ordering`](Curvature/Response/Contrast.lean) applies to both [finite and countable ensembles](Curvature/Response/Comparison.lean). `normalized_ordering` allows a common positive reference for each kernel. |
| A.4 · Crossing spectra | 35 | [`IsSpectralContrast.crossing`](Curvature/Response/Contrast.lean) gives opposite strict comparisons at the two witnessing capacities. |
| A.5 · Complete response representation and exact sensitivity | 35 | [`response_distance` and `response_equivalence`](Curvature/Response/Comparison.lean) follow from [attainment and agreement](Curvature/Response/Contrast.lean). [`equal_spectra_equal_response`](Curvature/Response/Spectrum.lean) extends equality to general integrable kernels. |
| A.6 · Curvature of a general hit threshold | 36 | [`single_hit_curvature_neg`, `rhit_curvature_formula`, `rhit_curvature_zero_below_support` and `rhit_curvature_sign_boundary`](Curvature/Response/Threshold.lean) cover the one-hit case and all higher thresholds. `six_contact_reversal_example` checks Figure 1e. |

A finite ensemble stores weighted partner multiplicities. A countable ensemble pools the weight at each multiplicity and requires finite, positive contact volume. Lean indexes the first marginal by zero.

## C. From contacts to certified reach

A [schedule](Curvature/Reach/Schedule.lean) has a finite set of vertices and timestamped, loopless contacts. Every contact permits transmission from `u` to `v`. The field `bidirectional` defaults to true, so an undirected contact shares one opening indicator across its two directions. Paths have strictly increasing times. Each batch uses the sender states just before that timestamp.

| Statement | Page | Lean entry points |
| --- | ---: | --- |
| C.1 · Transmission via a specified intermediary | 52 | [`first_exposure_escape_explicit`](Curvature/Reach/TwoHop.lean) expands the constant-rate law in chronological order. [`transmission_at_time`](Curvature/Reach/Transmission.lean) derives the batch update from the schedule. A single contact is a singleton batch. |
| C.2 · Exact two-hop reachability | 53 | [`exact_twohop_reachability`](Curvature/Reach/TwoHop.lean) factors the escape probability over disjoint sets of contacts, including on cyclic graphs. |
| C.3 · Branching and saturation | 54 | [`branching_saturation_decomposition`](Curvature/Reach/TwoHop.lean) gives the log identity for positive reach and opportunity counts. |
| C.4 · Certified multi-hop reach and reversal | 54 | [`certified_multihop_sandwich_exact` and `certified_spreading_reversal_exact`](Curvature/Reach/Bounds.lean) use [strictly timed paths](Curvature/Reach/Paths.lean) and [batch propagation](Curvature/Reach/Propagation.lean). `constant_rate_sandwich` specializes the result to a common rate. |
| C.5 · Minimax contrast and two-hop residual | 55 | [`log_contrast_bounds`, `interval_minimax`, `log_contrast_midpoint` and `two_hop_log_residual`](Curvature/MathlibExt/LogIntervals.lean) give the interval, unique minimizer, geometric-mean expression and residual bounds. |
| C.6 · Link-probability uncertainty | 56 | [`TemporalGraph.endpoint_reach_certificate`](Curvature/Reach/Uncertainty.lean) derives both endpoints from the schedule and the probability box. `ReachScenario.policy_order`, `weighted_bounds` and `log_interval` cover policy comparisons, nonnegative weighted averages and log contrasts. |

**Using C.6.** Supply the lower, actual and upper probabilities as functions on the contact indices. The probabilities satisfy `0 ≤ lo ≤ p ≤ hi ≤ 1` componentwise. For the common-rate case, use `fun _ => r`. The proof establishes monotonicity of the expected full reach itself. It needs no monotonicity assumption on the upper approximation. The guarantee is conditional on independent openings and on the actual rates lying inside the box.

```lean
import Curvature.Reach.Uncertainty
open Curvature

example {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : TemporalGraph V m) (i : V) (D : ℝ) {lo p hi : Fin m → ℝ}
    (h0 : 0 ≤ lo) (hl : lo ≤ p) (hu : p ≤ hi) (h1 : hi ≤ 1) :
    G.twoHopMean i D lo ≤ G.meanReach i D p ∧
    G.meanReach i D p ≤ G.upperReach i D hi :=
  G.endpoint_reach_certificate i D h0 hl hu h1
```

## E and H. Observation and intervention

| Statement | Page | Lean entry points |
| --- | ---: | --- |
| E.1 · Conditional contraction of log-hazard heterogeneity | 76 | [`conditional_contraction_log_hazard_measure`](Curvature/ObservationContraction.lean) uses nested sigma-fields and integrable coordinates. `integrable_logHazardGap` derives gap integrability. The middle inequality is strict if the difference of the two conditional means is nonconstant across coordinates with positive probability. |
| H.1 · Worst-case regret under a shared concave response | 108 | [`capacity_regret_attained`](Curvature/Response/Regret.lean) exhibits a capacity and competitor attaining the bound for a finite set of schedules with fixed costs. The cutoff covers all observed counts or a smaller common saturation limit. |

[Additional identities](Curvature/DomainExtensions.lean) include the embedded XOR calculation in Part E. The [reproducibility guide](../docs/REPRODUCIBILITY.md) covers the empirical results.

## Verify the library

Install [Elan](https://github.com/leanprover/elan) and run these commands in `lean/`. The toolchain and Mathlib are pinned to 4.30.0.

```sh
lake exe cache get
lake build --wfail
lake env lean -DwarningAsError=true Audit/CurvatureAxiomAudit.lean
python scripts/check_lean_placeholders.py
```

The [audit](Audit/CurvatureAxiomAudit.lean) prints the dependencies of the manuscript entry points. It also checks every theorem declaration in the imported project modules, including private and generated helpers. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The [source scanner](scripts/check_lean_placeholders.py) provides a separate check for placeholders and local axiom declarations.
