# Conditional-interface dependency audit

Audit date: 2026-07-22

This audit began by comparing all 133 `conditional_interface` records in
`supplement_statement_ledger.json` with the actual LaTeX statements in
`Paper/manuscript.tex` and the current public declarations under `Renewal/`.
It does not treat a component lemma, an interface field, or a theorem with
stronger unverified hypotheses as a matching proof.

## Classification summary

| Class | Count | Meaning |
|---|---:|---|
| `near` | 28 | Remaining finite/direct arguments or short wrappers once the dependencies named in the row are available. |
| `bridge` | 29 | Most mathematics exists, but one precise semantic, representation, measurability, or transfer bridge is missing. |
| `major` | 33 | Requires a substantial new stochastic, infinite-volume, spectral, or large-deviation development. |
| `input` | 10 | An explicit model assumption that must be verified for a concrete model, rather than proved from the present generic setup. |
| `issue` | 7 | The manuscript statement needs an additional hypothesis or correction before faithful promotion. |
| `meta` | 1 | A status/qualification statement, not a mathematical theorem suitable for `proved`. |

Six initially `near` records were implemented and promoted:
`cor:quenched`, `prop:RW-reset-aware-modulus`,
`prop:explicit-overlap-slack`, `thm:collective-mode`, and
`thm:secant-loss-contraction`, and `cor:collective-shape-ot`. Each promotion
has one named theorem matching all manuscript clauses and is included in
`Audit/AxiomAudit.lean`. A second tranche promoted ten additional near-term
records: `cor:canonical-KS`, `thm:global-random-fidelity`,
`cor:regular-scaling`, `thm:balanced-region-contraction`, `thm:local-memory`,
`thm:graphical-local-memory`, `cor:total-local-memory`,
`thm:one-branch-memory-coefficient`, `prop:trigger-defect-coefficient`, and
`lem:reward-Lipschitz-contraction`. The latest tranche additionally promoted
`lem:unique-envelope-zero-root` and `prop:balanced-hyp-reset`. The current
tranche promoted `thm:dobrushin-transfer`, `cor:stationary-chaos`,
`thm:sharp-homogeneous-block`, `thm:sharper-homogeneous-threshold`, and
`cor:phase-target-preservation`. The
classification table now describes the remaining 108 conditional records;
promoted rows are retained below and
marked `proved` so the original 133-row audit remains traceable.

## Random-hypergraph fidelity and block contraction

| Label | Class | Exact remaining dependency |
|---|---|---|
| `ass:wp` | bridge | The finite bounded and locally singular PDMPs, non-explosion, and deterministic-time conditional intensities are built.  The statement still requires a packaged natural filtration and arbitrary-real-stopping-time strong Markov theorem. |
| `ass:single-defect` | input | Model-specific conditional partner-product means and the uniform one-defect estimate must be verified for the cavity law. |
| `ass:dependency` | input | The actual path variables must be constructed and their dependency graph, time-uniform independence, chromatic number, and bound verified. |
| `cor:canonical-KS` | proved | `Renewal.canonical_disjoint_block_fidelity`. |
| `lem:cone-moments` | bridge | `Renewal.CausalCone` constructs the finite backward closure and proves sharp deterministic size bounds. `Renewal.BatchBirthLaw` constructs the concrete fixed-time batch-birth law and proves its exact first two moments, while `Renewal.CausalConeDomination` proves the complete coupling-to-moment transfer. Only the pathwise stochastic coupling from the locally finite graphical clock exploration remains. |
| `prop:regular-cone-coupling` | major | Configuration-model exploration, collision coupling, and annealed probability estimate. |
| `prop:ER-cone-coupling` | major | Binomial-hypergraph exploration, degree cap, Chernoff tail, and coupling. |
| `thm:finite-random-fidelity` | bridge | Instantiate the proved deterministic fidelity reduction with either random causal-cone coupling and the stationary chaos defect. |
| `thm:global-random-fidelity` | proved | `Renewal.global_random_fidelity`. |
| `cor:regular-scaling` | proved | `Renewal.regular_configuration_scaling`. |
| `cor:quenched` | proved | `Renewal.RandomGraphTransfer.annealed_to_quenched`. |
| `thm:dobrushin-transfer` | proved | `Renewal.MeasurableDobrushin.dobrushin_transfer`. |
| `cor:stationary-chaos` | proved | `Renewal.MeasurableDobrushin.stationary_chaos_rate`. |
| `ass:block-contractive` | input | Concrete block coupling, stopped supermartingale, time-Lipschitz semigroup, and root-observable bounds. |
| `lem:time-trigger-stability` | major | Coupling of integrated hazards, focal event times, and size-biased trigger marks. |
| `thm:ideal-wasserstein-contraction` | major | Full ideal-star post-event kernel and the coupled trigger/reset estimate. |
| `prop:one-step-wasserstein` | major | Couple the finite graphical kernel to the ideal causal block through a random horizon. |
| `thm:stationary-block-chaos` | bridge | Wasserstein invariant-law perturbation once both kernels and contraction are packaged. |
| `lem:survival-block-lipschitz` | bridge | Lift the current cavity Feynman--Kac identity through the block coupling and control the random integrated hazard. |
| `thm:closed-stationary-KS` | bridge | Combine the preceding stationary block and survival Lipschitz bridges with the proved fidelity estimate. |
| `cor:closed-regular-rate` | near | Explicit substitution and exponent arithmetic after the closed stationary bound. |
| `cor:closed-ER-rate` | near | Same, with the binomial degree-cap/Chernoff term. |
| `thm:common-reset-contraction` | bridge | The scalar generator drift is proved; a process-level supermartingale and semigroup time-Lipschitz theorem for the autonomous block are still needed. |
| `thm:weighted-interacting-block` | major | Construct the finite interacting block coupling and convert its coordinate drift matrix into process-level contraction and time regularity. |
| `cor:exact-rooted-block-transfer` | bridge | Instantiate the finite-graph transfer with the actual multiplicative rooted block after the preceding construction. |
| `thm:PF-optimal-margin` | major | Perron--Frobenius/Collatz--Wielandt theory for irreducible finite Metzler matrices, connected to the exact coupling generator. |
| `thm:sharp-homogeneous-block` | proved | `Renewal.HomogeneousContraction.sharp_homogeneous_block`, together with `homogeneous_three_way_criterion` for the spectral-sign equivalence. |
| `thm:depth-uniform-tree` | major | Infinite weighted hypertree coupling, summable radial metrics, and uniform truncation passage. |
| `cor:tree-block-constants` | near | Evaluate constants from the radial-weight theorem. |
| `cor:closed-tree-q` | near | Substitute those constants into the ideal-star contraction coefficient. |
| `cor:family-contrast-tests` | near | The hazard moduli and interaction-order cutoff are already kernel-checked; a statement-shaped wrapper remains. |
| `prop:explicit-block-constants` | near | Product-block tensorization of the scalar coupling constants. |
| `thm:closed-scaled-block-criterion` | bridge | Process-level scaled block contraction plus the focal time/trigger estimate. |
| `cor:hyperexponential-contraction` | near | The hyperexponential modulus, continuity at zero contrast, and nonempty small-contrast region are proved; package the displayed bound. |
| `cor:regularized-weibull-contraction` | near | The regularized-Weibull counterpart is likewise present componentwise. |
| `thm:concrete-family-fidelity` | bridge | Requires the finite/ideal block identification and stationary random-graph transfer, not merely the family inequalities. |

## Reset-aware and optimal-transport contraction

| Label | Class | Exact remaining dependency |
|---|---|---|
| `thm:reset-aware-scalar` | bridge | The exact reset-aware modulus and scalar drift bound are proved; derive the autonomous process supermartingale. |
| `thm:reset-aware-block` | major | Full finite block generator inequality and Metzler optimality for the reset-aware influence matrix. |
| `thm:sharper-homogeneous-threshold` | proved | `Renewal.HomogeneousContraction.sharper_homogeneous_threshold_full`. |
| `cor:reset-aware-hypertree` | major | Repeat the radial infinite-tree construction with the reset-aware matrix. |
| `prop:RW-reset-aware-modulus` | proved | `Renewal.regularizedWeibull_resetAware_interaction_criterion`. |
| `prop:balanced-hyp-reset` | proved | `Renewal.balancedHyperexponential_resetAware_interaction_criterion`. |
| `thm:exact-statewise-ot` | issue | Finite primal/dual equality and optimal plans are proved.  A Borel optimizer needs explicit measurable state-space and measurable coefficient/reward hypotheses absent from the statement. |
| `thm:balanced-region-contraction` | proved | `Renewal.TransportOptimization.balanced_region_contraction`. |
| `prop:explicit-overlap-slack` | proved | `Renewal.AgePDE.explicit_overlap_slack`. |
| `thm:average-ot-coercivity` | bridge | Apply the existing compensated coupling/Dynkin and integral Gronwall machinery to the statewise optimal coupling. |
| `thm:linearized-ot-curvature` | major | Uniform Taylor expansion of multiplicative rates plus sensitivity of the finite optimal transport value. |
| `cor:collective-shape-ot` | proved | `Renewal.LinearOverlap.collective_shape_ot`. |
| `prop:thinning-pathwise-derivative` | major | A measurable dominating-Poisson thinning construction and almost-sure stability of accepted marks under initial perturbations. |
| `ass:dominated-first-variation` | input | Uniform Taylor remainder and invariant-law integrability for the chosen finite block. |
| `thm:stationary-coupling-first-variation` | bridge | Interchange the pathwise first variation with stationary expectation and the right time derivative. |
| `ass:uniform-local-rate-window` | input | Verify uniform lower/upper rate bounds along the proposed graphical schedule. |
| `thm:pure-graphical-age-box` | major | Construct the prescribed window event and prove its depth-uniform probability/minorization bound. |
| `lem:uniform-nonhomogeneous-motif-curvature` | near | Compactness/Taylor argument around the nonzero derivative point. |
| `thm:pure-interaction-stationary-gain` | bridge | Combine invariant age-box mass with the stationary first-variation interchange. |
| `cor:strict-visible-field-contraction` | near | Direct integration of the two preceding pointwise bounds. |

## Additive, arrest, PDE, and spectral statements

| Label | Class | Exact remaining dependency |
|---|---|---|
| `thm:large-m` | near | Dominated convergence for the selected roots and uniqueness-based subsequence identification; the fixed-rate functional limit is already proved. |
| `thm:harris` | issue | The arrest probability bound is available, but “Harris recurrent on that communicating class” needs an explicit state space, irreducibility/reference measure, and proof that the arrested path contradicts that definition. |
| `cor:old-cone` | near | Monotonicity and tail-product integrability imply the uniform arrest-cone bound once `thm:harris` is repaired. |
| `thm:age-PDE` | bridge | Global characteristic density existence/uniqueness and weak equations are proved.  The converse identifying every classical solution with the nonlinear process still needs weak measure-valued uniqueness/PDMP representation. |
| `lem:feedback` | issue | The stated integrability at multiplier one does not ensure a two-sided derivative.  The Lean theorem correctly requires a local exponential domination margin `delta>0`. |
| `thm:selection-window` | issue | The exact Weibull iteration/window is proved, but the general local-attraction iff inherits the missing derivative hypothesis from `lem:feedback`. |
| `prop:PDE-spectrum` | major | Linearize the weak age equation, construct the spectral domain, solve the eigenfunction ODE, and justify all integrals. |
| `prop:reduced-determinant` | near | Integral rearrangement and real-root argument after `prop:PDE-spectrum`. |
| `cor:weibull-real-mode` | near | Weibull moment algebra is proved; attach it to the determinant/eigenvalue theorem. |
| `thm:zero-free-neighborhood` | major | Complex Laplace-transform integration by parts and a uniform Rouché/triangle estimate. |
| `cor:spectral-openness-families` | bridge | Quantitative continuity of the determinant remainder for the two hazard families. |
| `thm:PDE-global-contraction` | promoted | Exact initial-Wasserstein contraction is now iterated through the global restart atlas for any two integrable characteristic probability solutions; explicit stationary attraction, uniqueness, and mean/feedback consequences are also kernel-checked. |
| `cor:PDE-spectral-gap` | bridge | Differentiate the nonlinear semigroup on the zero-mass KR tangent space after the unrestricted PDE contraction theorem. |
| `cor:PDE-global-RW` | promoted | `Renewal.AgePDE.regularizedWeibull_gluedSlabDensities_decay` proves strict positivity of the displayed rate and all-time contraction of the constructed global restart atlas, using family estimates only on physical ages. The exact `m=3`, `delta=0.1`, `alpha=1/2` bound `> 0.568` is also kernel-checked. |
| `cor:PDE-global-hyperexp` | promoted | `Renewal.AgePDE.balancedHyperexponential_gluedSlabDensities_decay` proves strict positivity and all-time characteristic-PDE contraction at the exact manuscript exponent. The exact harmonic renewal rate, boxed criterion, and `m=3`, `mu=1`, `Delta=0.1` bound `> 0.790` are kernel-checked. |

## Residual memory and directing phases

| Label | Class | Exact remaining dependency |
|---|---|---|
| `ass:embedded` | input | Construct the stationary post-event chain of the concrete PDMP and verify its second moment. |
| `thm:local-memory` | proved | `Renewal.PerturbativeMemory.perturbative_local_memory`. |
| `thm:collective-mode` | proved | `Renewal.EmbeddedChain.RewardChain.collective_mode_criterion`. |
| `lem:packet-Efron-Stein` | proved | `Renewal.PacketEfronStein.packet_efron_stein_effective_degree`. |
| `ass:local-reward-sensitivity` | input | Concrete reverse graphical reward bound. |
| `prop:verify-local-R` | major | Reverse-packet disintegration, bounded density comparison, truncation, and tail removal. |
| `ass:local-sector-contraction` | input | Uniform spectral contraction of the concrete local sector. |
| `thm:graphical-local-memory` | proved | `Renewal.LocalMemoryBounds.graphical_local_memory`. |
| `cor:total-local-memory` | proved | `Renewal.LocalMemoryBounds.total_local_memory`. |
| `ass:one-branch-fluctuation` | input | Model-specific first Hoeffding sector and kernel convergence. |
| `thm:one-branch-memory-coefficient` | proved | `Renewal.LocalMemoryBounds.explicit_one_branch_local_memory_coefficient`. |
| `prop:trigger-defect-coefficient` | proved | `Renewal.LocalMemoryBounds.trigger_defect_coefficient`. |
| `thm:finite-graph-memory-transfer` | major | Couple multiple consecutive focal intervals, including stationary initial environments and truncation tails. |
| `cor:regular-local-memory` | near | Substitute the regular causal-cone estimate and logarithmic horizon. |
| `lem:asymmetric-packet-covariance` | near | Conditional resampling/telescoping covariance inequality. |
| `prop:one-packet-complete-transition` | major | Pathwise stability of event time, trigger, reset, and terminal environment under one packet replacement. |
| `lem:reward-Lipschitz-contraction` | proved | `Renewal.KernelLipschitz.reward_lipschitz_contraction`. |
| `thm:forward-only-memory` | major | Combine one-packet stability, asymmetric covariance, and the forward kernel contraction. |
| `cor:remove-reverse-gap-inputs` | near | Direct specialization after the forward-only theorem. |
| `cor:complete-memory-no-persistent-response` | bridge | Join forward local memory to the existing persistent-field decomposition with compatible effective-degree normalizations. |
| `thm:directing-recursion` | major | Construct the exchangeable infinite-star conditional law and identify its de Finetti directing measure after a random interval. |
| `thm:directing-phase-contraction` | bridge | Lift block semigroup contraction to Wasserstein contraction of the directing-measure recursion. |
| `cor:no-persistent-collective-response` | near | Uniqueness of the directing invariant law implies trivial hidden-phase covariance. |
| `thm:stationary-propagation-chaos` | major | Tight exchangeable limits, de Finetti, stationarity transfer, and uniqueness of the directing phase. |
| `thm:frozen-phase-memory` | proved | `Renewal.FrozenPhase.frozen_phase_memory`: the conditional iid pair is an actual product Markov kernel mixed over the measurable phase law; directing-law freezing, covariance at every positive lag, and strict positivity iff the phase mean is nonconstant are kernel-checked. |
| `cor:phase-target-preservation` | proved | `Renewal.PhaseTarget.exact_target_preservation_within_every_measurable_phase`. |
| `thm:collective-memory-classification` | bridge | Package the directing-phase results and reconcile their local/collective effective-degree estimates. |

## Infinite-volume phases and collective metastability

| Label | Class | Exact remaining dependency |
|---|---|---|
| `thm:finite-block-uniform-coalescence` | bridge | `Renewal.FiniteBlockCoalescence` proves deterministic cover-schedule coalescence, the exact boxed clock probability, the coupling inequality, invariant uniqueness, and geometric convergence. The all-edge common/excess coupling is now a complete non-explosive timed finite PDMP. `Renewal.GlobalAttractiveTimedMarginal` identifies both coordinate pushforwards with the original bounded finite-PDMP law for the complete timed candidate path and at every fixed physical time, including the measurable random last-candidate cutoff. `Renewal.FiniteBlockGraphicalSplit` splits every edge rate into baseline, common-residual, and lower-residual clocks, proves exact rate reconstruction, the uniform aggregate residual bound `|H|(qPlus-qMinus)`, deterministic coalescence of a baseline cover, and exact equality of the split post-reset PMF with the common/excess reset PMF. `Renewal.FiniteBlockTimedSplit` lifts that equality through timestamps and exponential flow. `Renewal.FiniteBlockProposalSplit` then proves that the split law itself is obtained from fixed state-independent baseline-edge clocks plus one aggregate residual proposal clock, with exact raw-rate and PMF recovery after state-dependent residual thinning. `Renewal.FiniteBlockProposalTimed` proves equality of the corresponding reset kernel, candidate kernel, and entire timed candidate-skeleton law with the split and original attractive PDMP laws. `Renewal.FiniteBlockProposalRecords` constructs complete pre-state/post-state/mark records, recovers the original candidate kernel by projection, and proves that the whole sequence of `(exponential gap, coarse proposal category)` pairs has the exact iid product law; hence the gap and category sequences are jointly independent, not merely separately iid. Every finite prefix is unzipped into the exact binary product of its full gap-vector and category-vector laws, arbitrary measurable marked rectangles have their exact product probability, and both baseline and aggregate-residual singleton category masses are evaluated. `Renewal.ExponentialRace` proves the full nonempty finite-family joint superposition law: the minimum of independent positive-rate exponential clocks is exponential with the summed rate, independent of its winning coordinate, and coordinate `i` wins with probability `rate i / ∑ j, rate j`. `Renewal.FiniteBlockExponentialSuperposition` specializes this exactly to the manuscript's baseline-edge/residual proposal PMF and proves its iid infinite restart law. `Renewal.ExponentialRenewalCount` constructs the measurable cumulative-arrival count of an iid exponential renewal clock and proves its complete time-`T` pushforward law is Poisson; `Renewal.IndependentExponentialRenewalCounts` lifts this to the exact independent product of Poisson laws for any finite family of category clocks. Consecutive records are almost surely chronologically consistent; the first `K` proposals equal any prescribed ordered baseline cover with exact probability `(qMinus / totalBlockProposalRate)^K`; and a pathwise induction plus measure transfer proves actual record-`K` coalescence with at least this strictly positive probability. `Renewal.FiniteBlockPoissonCounts` separately constructs the independent per-cover baseline and aggregate-residual Poisson count law, proves its cover/no-residual event has exactly the boxed minorization probability, expands its counted rings into a concrete schedule, and proves eventwise coalescence of that schedule. `Renewal.FiniteBlockClockSchedule` converts the independent first-ring witness into an explicit valid schedule of exact duration `K delta`, proves its clock-to-output map measurable, and packages the exact positive probability plus pathwise coalescence. The remaining bridge for the manuscript's exact deterministic-time constant is now the stationary-increment law for disjoint cover windows and chronological merging of the independent category clocks into the kernel-identified marked proposal path; finite-candidate positive-probability coalescence itself is proved. |
| `cor:no-finite-volume-phase-coexistence` | near | Immediate from uniform ergodicity once the preceding theorem is proved. |
| `lem:attractive-basic-coupling` | bridge | Deterministic graphical order preservation, measurable state-dependent common/excess thinning with exact full post-state coordinate PMFs, its exponential-time Ionescu--Tulcea trajectory, atomless countable clocks, all-real-horizon global finiteness, and coherent chronological merging are proved under globally summable rates. The total states are packaged as a single real-time graphical path, and both horizon consistency and attractive order at all nonnegative times hold simultaneously on one probability-one event. Measurability of this totalized path as a random element is not yet proved. For the locally finite but globally nonsummable graph, `Renewal.CausalConeLocality` proves that the marked backward cone is an exact sufficient set of inputs: changing initial ages outside its vertices or thinning decisions outside its marks cannot change the focal block. Random-cone almost-sure finiteness under the concrete clock law and measurability of the cone-restricted chronological output remain. |
| `thm:extremal-cavity-phases` | major | Boundary-condition monotonicity, tight local limits, infinite-volume invariance, and extremal sandwich. |
| `thm:disagreement-erasure-uniqueness` | major | Infinite-volume disagreement process and its drift/branching domination. |
| `thm:secant-loss-contraction` | proved | `Renewal.PhaseContraction.secant_loss_contraction`. |
| `prop:strict-ordered-phase-response` | bridge | Stochastic-order integral comparison plus construction of the ordered invariant phases and strict separation. |
| `thm:unique-Maxwell-point` | near | One-dimensional potential-depth differentiation plus the already proved stationary LDP; the existing `maxwell_envelope_strict` is only the sign core. |
| `thm:barrier-transfer-exponential-lumping` | issue | Convergence of the good coupling event merely to probability one does not control its expectation contribution: take the reduced time equal to `exp(I d)`, and the other time equal to it with probability `1-1/d` but to `exp(J d)` with probability `1/d`, where `J>I`. Both displayed far-tail conditions hold, yet the expectation exponent is `J`. Require exponentially negligible bad-event expectation or a quantitative exponentially small failure bound. |

## Path LDP, continuum action, and Hamilton--Jacobi certificates

| Label | Class | Exact remaining dependency |
|---|---|---|
| `thm:full-age-path-LDP` | major | Concrete path space, exponential tightness, nonlinear-generator convergence, controlled representation, lower/upper bounds, and goodness. |
| `cor:LDP-zero-cost-age-PDE` | bridge | The zero-cost control identity is proved at finite level; transfer it through the full path LDP and invoke PDE uniqueness. |
| `thm:finite-bin-path-LDP` | major | Stochastic finite-bin process LDP and identification of the exact flow-constrained action. |
| `cor:multibin-action-liminf` | bridge | Current abstract weak-measure dual liminf theorem still needs the manuscript's uniform-in-time embedding and sampled-dual domination. |
| `thm:multibin-regular-recovery` | major | Construct positive discrete flows approximating a regular controlled continuum path and prove action convergence. |
| `thm:multibin-barrier-convergence` | major | Equicoercive minimizer compactness, duration control, recovery, and age-tail removal. |
| `cor:precise-status-V15-barrier` | meta | This records a qualification rather than asserting a new mathematical conclusion; it is better retained as encoded documentation. |
| `prop:no-exact-two-state-lumping` | issue | The general obstruction is proved, but the first sentence needs equal reset contribution (or a non-cancellation hypothesis); different boundary fluxes alone need not imply different total projected drift. |
| `thm:adaptive-two-age-envelope` | major | Compact moment-problem duality, concave/convex envelopes, and two-point attainment on the hazard range. |
| `thm:scalar-action-lower-bound` | major | Contract the continuum controlled equation to the hazard moment and identify the relaxed scalar Hamiltonian/action. |
| `cor:hidden-profile-penalty` | bridge | Insert the exact contact-set gap into the continuum dual action at a measurable maximizing momentum. |
| `thm:continuum-Hamilton-equations` | major | Infinite-dimensional variational differentiation, adjoint equation, boundary terms, gauge, and energy conservation. |
| `prop:scalar-momentum-noninvariance` | major | The finite second-derivative obstruction exists; the three-age analytic witness and isolated-zero argument remain. |
| `cor:no-generic-fixed-manifold-instanton` | near | Apply the preceding obstruction to the two concrete nonconstant hazard ranges. |
| `ass:regular-scalar-uphill` | input | Verify strict convexity, negative drift, coercivity, and local uniformity for the concrete envelope. |
| `lem:unique-envelope-zero-root` | proved | `Renewal.HamiltonJacobi.unique_envelope_zero_root_on_Icc`. |
| `thm:exact-relaxed-scalar-quasipotential` | major | One-dimensional Hamilton--Jacobi verification plus construction/approximation of the infinite-time heteroclinic. |
| `cor:quadratic-profile-penalty` | near | `quadratic_profile_penalty` proves the exact modulus inequality; prove positivity from finite transverse/nondegenerate contacts. |
| `lem:reset-born-characteristic-density` | bridge | Formula and recent-age floor are proved for the defined born component; derive that component from every controlled weak/density solution. |
| `thm:dynamic-profile-relaxation-penalty` | bridge | Integrate the born-mass representation against a measurable supporting slack. |
| `cor:generic-envelope-nonattainability` | near | Strict monotonicity/analytic zero-set argument on the recent-age interval. |
| `thm:strict-continuum-barrier-above-envelope` | bridge | Apply the uniform dynamic profile gap to arbitrary minimizing sequences and pass to the quasipotential infimum. |
| `lem:continuum-projection-consistency` | bridge | The finite-bin Hamiltonian consistency theorem exists; extend it uniformly to arbitrary capped probability measures and lifted `C2` tests. |
| `cor:computable-continuum-HJ-defect` | near | Combine projection consistency with the proved convex-repair subsolution theorem. |
| `lem:clipped-local-subsolution` | issue | A minimum of viscosity subsolutions is not generally a subsolution.  Extra radial monotonicity/junction verification is required, or the clipping construction must be changed. |
| `lem:restricted-active-patching` | near | Standard maximum stability once the clipped local branch is a valid global viscosity subsolution; the active-region hypothesis is sufficient because the other branches are nonnegative. |

## Recommended implementation order

The best first tranche, balancing impact and proof size, is:

1. `thm:dobrushin-transfer`.
2. `thm:local-memory` and `lem:packet-Efron-Stein`.
3. `lem:asymmetric-packet-covariance` and
   `lem:reward-Lipschitz-contraction`.
4. The two family contraction corollaries, after their block-contraction
   parent theorem is available.
5. The set-restricted `lem:unique-envelope-zero-root` and the positivity
   clause of `cor:quadratic-profile-penalty`.
6. `thm:unique-Maxwell-point`.

The highest-leverage bridge remains weak measure-valued PDE uniqueness and
PDMP--PDE representation.  The highest-leverage major construction remains
the chronological infinite-volume process.  The full stochastic path LDP
should still be undertaken last.
