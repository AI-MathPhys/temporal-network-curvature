# Formalization status

## Reproducible environment

- Package: `renewal-formalization`, version `0.1.0`
- Lean: `leanprover/lean4:v4.30.0`
- mathlib input revision: `v4.30.0`
- resolved mathlib commit: `c5ea00351c28e24afc9f0f84379aa41082b1188f`
- Strict local build: `lake build --wfail` succeeds.

## Status vocabulary and counts

The authoritative CSV and JSON ledgers contain the same 215 records.

| Status | Count | Interpretation |
|---|---:|---|
| `proved` | 94 | A matching named declaration is kernel-checked. |
| `conditional_interface` | 104 | Depends on explicit analytic hypotheses or infrastructure not built here. |
| `computer_certified` | 1 | Conditional rational certificate wrapper; external trace validation is not kernel-checked. |
| `statement_encoded` | 16 | Source statement mapped without a matching Lean declaration. |
| `not_started` | 0 | Reserved status. |

No statement is classified as `proved` merely because its conclusion occurs as
an interface field or theorem parameter.

### Conditional-interface dependency audit

The original 133 conditional records were re-audited statement by statement against
`Paper/manuscript.tex` and the current Lean declaration inventory.  The full
133-row dependency map is in
[`Artifacts/conditional_dependency_audit.md`](Artifacts/conditional_dependency_audit.md).
The first implementation pass promoted six of the 53 near-term rows:
`cor:quenched`, `prop:RW-reset-aware-modulus`,
`prop:explicit-overlap-slack`, `thm:collective-mode`, and
`thm:secant-loss-contraction`, and `cor:collective-shape-ot`.  The next tranche
promoted ten more: `cor:canonical-KS`, `thm:global-random-fidelity`,
`cor:regular-scaling`, `thm:balanced-region-contraction`, `thm:local-memory`,
`thm:graphical-local-memory`, `cor:total-local-memory`,
`thm:one-branch-memory-coefficient`, `prop:trigger-defect-coefficient`, and
`lem:reward-Lipschitz-contraction`. The remaining conditional pool, after
the later exact packet Efron--Stein promotion, therefore contains 28
near-term rows, 28 rows
blocked by one precise representation or transfer bridge, 33 substantial
new developments, 10 concrete-model inputs, 7 needing an additional
hypothesis or correction, and 1 as a status statement rather than a theorem.
No ledger record was promoted merely because a component lemma is now proved.

The latest additive large-order refinement promotes `thm:large-m`.  It
kernel-checks both exponential normalization moments, a global exponential
Taylor remainder, an explicit two-piece integrable majorant derived directly
from the manuscript's quadratic Laplace-domination condition, the exact
integrated expansion, compact unique-root selection, and pointwise
convergence of the additive marginal to the selected exponential law.

The current tranche promoted `lem:unique-envelope-zero-root` and
`prop:balanced-hyp-reset`. The new
compact-interval theorem uses joint continuity only on
`I × [0,∞)`, a one-sided derivative at momentum zero, strict convexity and
coercivity, and proves the unique positive root, continuity on `I`, positive
uphill velocity, and relative `C^k` regularity. In parallel,
`Renewal.FiniteDobrushin` proves the complete finite-state TV contraction and
invariant-law perturbation argument. The measurable-state manuscript label
`thm:dobrushin-transfer` is deliberately not promoted by that finite
specialization. The balanced two-component hyperexponential development
proves the exact hazard and derivative, the unique positive solution of
`x tanh(x/2)=1`, the global clipped-profile maximum, the strict
`theta_hyp < 1/2` improvement, the metric and reset-aware moduli, and the
displayed interaction inequality.

The newest tranche promoted five further statements:
`thm:dobrushin-transfer`, `cor:stationary-chaos`,
`thm:sharp-homogeneous-block`, `thm:sharper-homogeneous-threshold`, and
`cor:phase-target-preservation`.  The Dobrushin proof now works on an
arbitrary nonempty measurable state space.  The homogeneous development
includes the quadratic-form spectral-sign equivalence, degree-floor and
regular optimal margins, and both recovery and strict-improvement clauses
of the reset-aware threshold.  Phasewise target preservation is proved on a
general measurable phase space.  Algebraic closed-block coefficient bounds
were also added, but their labels remain conditional until the process-level
contraction and focal-trigger bridges are proved.

The subsequent phase tranche promoted `thm:frozen-phase-memory`.  Its Lean
statement constructs two conditionally independent emissions as the product
of a measurable phase kernel, proves that every phasewise invariant directing
law stays frozen at all event indices, derives the positive-lag covariance by
kernel Fubini, and proves strict positivity exactly when the conditional mean
is not almost surely constant.

The packet-variance tranche promoted `lem:packet-Efron-Stein`.  The proof
works for finitely many independent, non-identically distributed measurable
packet laws, derives the sharp independent-copy factor `1/2`, preserves
indexed packet-size multiplicities, and proves the manuscript's exact
`L²/(2 d_pkt)` form.  It is pointwise in any outer conditioning parameter,
so no regular-conditional-law axiom is hidden in the theorem.

The family-PDE tranche evaluates the exact nonlinear contraction margin for
both bounded target families. For regularized Weibull hazards, Lean proves
the displayed dimensionless rate, positivity from the boxed contrast
condition, a uniform comparison with the exact margin for every renewal rate
in the admissible interval, and the exact three-body numerical bound
`> 0.568`. For balanced hyperexponential hazards, Lean proves the harmonic
renewal-rate formula, the literal `rho ^ k` expansion printed in the
manuscript, positivity from the boxed condition, and the exact three-body
numerical bound `> 0.790`.  The physical-support contraction layer now proves
the drift estimate using only nonnegative-age range, metric, and reset
estimates; identifies it with the constructed characteristic coupling;
optimizes over initial couplings; and iterates the result across the global
restart atlas.  Consequently `cor:PDE-global-RW` and
`cor:PDE-global-hyperexp` are promoted: their named theorems prove strict
positivity of the displayed exponent and all-time contraction of the global
restart-compatible characteristic densities.

## Headline theorem status

| Manuscript claim | Status | What is actually kernel-checked |
|---|---|---|
| Static mean balancing | ✅ Proved | Balancing feasibility, homogeneous normalization, and preservation of the target aggregate mean hazard. |
| Complete-hypergraph preservation | ✅ Proved | Elementary-symmetric collision control and complete/mixed-order preservation under explicit convergence hypotheses. |
| Sparse preservation | ✅ Proved | Sparse local self-averaging from the stated dependency/concentration and effective-degree hypotheses. |
| Exact cavity survival | ✅ Proved, including bounded and locally singular finite cavity constructions | The abstract product/Feynman–Kac identity is kernel-checked. Both the bounded finite marked cavity PDMP and the non-explosive locally singular finite cavity process are constructed and used to instantiate it. In the locally singular theorem, the target and deleted-edge fluctuation integrability conditions are explicit because cavity-segment local integrability alone does not imply them. |
| Uniform `O(d_eff⁻¹)` fidelity | ✅ Proved as a quantitative reduction | Explicit survival-error bounds from a centered sub-Gaussian cavity functional and the exact cavity identities. Verification of those hypotheses for the complete random model remains separate. |
| Additive distortion and limit | ✅ Proved | Closed form, quadratic floor, functional limit, and interval self-consistency/uniqueness from the manuscript's derivative bound. |
| Two-ended arrest and Weibull freezing | ◐ Main finite probability result proved | Endpoint criterion, Weibull freezing, and the exact whole-system no-event probability. Infinite-volume Harris nonrecurrence is not proved. |
| Residual-memory dichotomy | ✅ Proved in finite state spaces | Exact memory operator, covariance decay, two-sided representation, reducing/lumpable splitting, persistent-field dichotomy, hidden-phase variance, exact two-state switching memory, and the environment-blind iid-renewal/zero-covariance theorem. |
| Stationary age law | ✅ Proved at the renewal-law, nonlinear-PDE, and bounded real-time PDMP levels | Construction and normalization of the stationary age measure, observed mean hazard, finite/`L²` identities, and the full constant-multiplier scaled-renewal calculation `p_c`, `M(c)`, and `g(c)` are checked. The balanced density `rho exp (-H(a))` is proved to have bare mean `rho`, feedback multiplier one, renewal flux `rho`, probability normalization, and the full closed nonlinear characteristic transport semantics. Lean now also constructs the bounded scalar real-time PDMP from this law and proves that every nonnegative-time marginal is exactly the same renewal measure. |
| Finite-bin stationary convergence | ✅ Proved | For every bounded continuous test, normalized finite-bin expectations converge along refining fixed-cap meshes. Under a positive global hazard lower bound, the cap atom vanishes and the capped laws converge to the full scaled renewal law. Locally uniform finite-bin selection maps transfer every simple continuum root. |
| Two-age bistability | ✅ Proved | The sharp two-critical-point threshold, explicit ordered spinodal points and rates, exactly three equilibria for every intermediate rate, the stable--unstable--stable drift pattern, and uniqueness at/below threshold and for `m = 2` are kernel-checked. |
| Finite QSD switching | ✅ Proved | Exact killed-kernel QSD switching rate and a geometric metastable-residence lower bound. |
| Birth–death potential and hitting formulas | ✅ Proved | The finite CTMC expectation is constructed as the monotone limit of finite-horizon expected holding times, proved to satisfy the generator equation, and identified with both exact potential sums. |
| Collective stationary LDP | ✅ Proved | Uniform lattice-potential convergence and the closed-set upper/open-set lower bounds with rate `V_r - min V_r`, including zero-probability events via `log 0 = -∞`. |
| Collective switching exponents | ✅ Proved for the finite collective CTMC | At the manuscript's exact floor indices, both mean hitting-time exponents are proved throughout the bistable interval, including strict positivity of both quasipotential barriers. Subexponential comparison transfers both exponents to switching probabilities. |
| Full age-PDMP path-space LDP | ❌ Not proved; finite and continuum action duality advanced | The exact finite empirical nonlinear generator, finite-dimensional Hamilton–Jacobi inequalities, and the exact zero-cost characterization for every finite controlled path are checked. Scalar and finite-channel Poisson costs are proved to equal the supremum of their Hamiltonian dual families even when controlled intensities vanish. Exponential canonical tilting is now proved to calibrate the finite-channel Hamiltonian dual exactly to the Poisson entropy action, pointwise and after time integration. On every finite time–age control measure, the integrated Poisson action is exactly the supremum over all integrable Hamiltonian tilts, including zero controlled intensities; Lean constructs an explicit finite recovery tilt and proves its exact `ε × total mass` error. Logarithmic-ratio attainment, joint endpoint continuity/lower semicontinuity, Fatou lower semicontinuity of the nonnegative integrated action under pointwise control convergence, explicit finite-channel coercive bounds, compactness of every finite nonnegative path-action sublevel, attainment of the action minimum on every nonempty closed nonnegative constraint set, strict positivity of that attained barrier whenever the set excludes the nominal path, and an integrated `L¹` control bound are checked. The manuscript's Hamilton–Jacobi subsolution certificate is fully proved: the integrated Fenchel/chain-rule estimate is pathwise, and conditional infima give the endpoint barrier `inf_B Φ - sup_A Φ`. Convex repair is also proved in an arbitrary real momentum module: the exact weight `ε/(σ+ε)` mixes a numerical defect with a strict calibrator into a genuine subsolution. Its fixed-time variational proposition is also proved: exact zero-cost waiting at an equilibrium makes the positive-time minimal actions antitone and their large-time limit equal to the variable-time quasipotential. Because real-valued `sInf` is used, Lean makes the implicitly required fixed-time nonemptiness and common lower bound explicit. Capped-interval uniform finite-bin Hamiltonian consistency and the complete abstract dual-supremum argument transferring convergence of every sampled dual functional into the action liminf lower bound are also checked. That argument is instantiated with Mathlib's genuine weak topology on finite measures: weak convergence automatically gives convergence of every bounded continuous sampled dual integrand. The stochastic tightness layer proves the exact Poisson MGF and cumulant, the optimized relative-entropy upper tail at speed `d`, and finite-window union bounds. `Renewal.EmpiricalPathTightness` supplies the abstract deterministic geometry bridge. `Renewal.FinitePDMPPathTightness` completes its model-specific instantiation: an edge reset costs at most `2B |e|/d`; every record in the constructed marked trajectory satisfies the flow/reset recursion almost surely; retained timestamps obey the independent exponential clock tail; and the actual measurable real-time interpolation satisfies an explicit exponential modulus bound for every bounded Lipschitz empirical-age cylinder. `Renewal.EmpiricalAgeMeasurePath` packages every age vector as a genuine probability measure, proves weak-test identities and compact weak support containment. `Renewal.EmpiricalAgeProkhorov` strengthens this to the whole explicit weak metric: aging is unit-speed, an edge reset costs at most `|e|/d`, consistent prefixes satisfy the summed Lévy–Prokhorov budget, and arbitrary short physical-time windows satisfy a uniform Chernoff estimate. The latter is checked both in explicit speed-`d` form and as the manuscript-style `2 exp (-d R)` criterion. `Renewal.SkorokhodJ1` constructs the càdlàg J₁ Borel path space, proves measurable endpoint evaluations and Arzelà–Ascoli transfer, while `Renewal.EmpiricalAgeSkorokhod` places the actual trajectory there using the concrete Lévy–Prokhorov state metric. The remaining obligations are Borel measurability of the clock-sequence-to-J₁ trajectory map, a càdlàg J₁ compactness theorem converting the proved modulus into exponential tightness, the continuum upper/lower probability bounds, and controlled-path recovery. |
| Continuum barrier certificate | ⚙️ Checker proved | Lean verifies the conclusion from a supplied rational `BarrierCertificate`. The concrete manuscript trace/certificate data are absent, so verification is not end-to-end. |
| Nonlinear age PDE and global contraction | ✅ Proved for the bounded continuous characteristic-solution class | For bounded continuous hazards and arbitrary integrable probability initial densities, Lean constructs the unique characteristic density globally by compatible finite slabs, proves probability preservation, and proves the accumulated smooth weak generator equation. A Bielecki-weighted backward Volterra map gives arbitrary-horizon scalar PDMP–PDE equality, including noncompact initial laws. The full path law of each common/excess coupling coordinate is its scalar uniformization law; arbitrary dominating clocks leave the density unchanged. The exact finite-horizon Wasserstein estimate is now iterated across the genuine global restart atlas, yielding the manuscript's all-time pairwise bound from the true initial Wasserstein distance. The explicit stationary renewal density is an integrable nonlinear characteristic solution; Lean proves global exponential attraction to it, literal uniqueness among stationary global slab solutions, and the stated hazard-mean and feedback-multiplier bounds. Extension from the characteristic class to an independently defined larger weak measure-valued class remains a possible generalization. |
| Infinite-volume extremal phases and stationary chaos | ◐ Coherent all-time chronological merge proved in the globally summable-rate regime; phase theory open | Product edge rates are proved antitone for nonincreasing hazards, and common/lower-excess resets preserve coordinatewise age order. Lean constructs the deterministic evolution of every countably infinite graphical schedule, proves order, projective locality, prefix/restart consistency, and uniqueness from matching prefixes. It also constructs the product-exponential clock law, proves exact finite-edge projective marginals, mutual independence of all edge/candidate clocks, atomlessness of every positive cumulative clock time, and simultaneous absence of timestamp ties. Under summable positive edge rates there is one probability-one event on which every real horizon has finitely many candidates and the chronological merged states are projectively consistent for every pair of nonnegative real times; the coupled lower/upper states preserve order almost surely. Measurability of this all-time path as a process law, the locally finite but globally nonsummable graphical construction, local weak limits, invariance, extremality, de Finetti transfer, thermodynamic limits, and phase coexistence remain open. |
| Transport/contraction theory | ✅ Finite transport theory proved | Exact overlap reward, primal and dual attainment, general finite strong duality, complementary slackness and rigidity, product plans, the complete canonical decomposition and drift consequence, normalized-incidence algebra, and the model-level ordered-state OT no-go theorem are kernel-checked. Nonlinear infinite-state contraction remains a separate headline. |

### Latest path-space refinement

The path-LDP row remains conservative about the stochastic LDP, but its
former deterministic “construct a càdlàg weak-measure path” subtask is now
complete. `Renewal.FinitePDMPRealTime` proves right continuity and finite left
limits of the actual marked age-vector interpolation on every regular record,
gives regularity an equivalent measurable countable formulation, and builds a
globally measurable càdlàg version by modifying only the null irregular set.
`Renewal.EmpiricalAgeMeasurePath` proves that the empirical-measure map is
weakly continuous and Giry measurable, pushes the age path to a measurable
càdlàg weak probability-measure path, constructs its probability law, and
identifies all fixed-time marginals with the physical finite-PDMP empirical
age laws. `Renewal.EmpiricalAgeProkhorov` equips them with Mathlib's explicit
Lévy--Prokhorov metric and proves common-source and exceptional-set coupling
bounds, unit-speed aging, the sharp edge-mass reset bound `|e|/d`, their
finite-prefix composition, arbitrary physical-time-window estimates, and a
uniform exponential short-window modulus under the constructed clock law.
The latter combines a horizon count tail with simultaneous Chernoff control
of every shifted proposal-clock block, and has both an explicit speed-`d`
form and the manuscript-style `2 exp (-d R)` criterion.
`Renewal.SkorokhodJ1` now
constructs the compact-horizon ambient
Skorokhod discrepancy from increasing interval time changes, proves identity,
symmetry, time-change composition, path-mismatch composition, and the full
triangle inequality without assuming existence of an optimizing time change,
and packages the resulting J₁ uniformity as a pseudo-extended metric space.
It also proves separation on the stronger right-continuous subtype by a
near-optimal inverse-time-change argument, yielding a genuine extended metric
space without quotienting càdlàg paths, and defines the explicit finite-left-
limit càdlàg subspace. `Renewal.EmpiricalAgeSkorokhod` identifies the actual
finite-PDMP empirical age trajectory with a point of this compact-horizon
càdlàg J₁ space. Arzelà--Ascoli compactness for continuous controlled
families is transferred from uniform topology into J₁. The stochastic
arbitrary-window exponential modulus needed for tightness is now proved.
The remaining topology work is Borel measurability of the stochastic
J₁-valued trajectory and a càdlàg J₁ compactness theorem turning that modulus
into compact containment; the continuum upper/lower probability bounds also
remain. Mathlib does not presently supply this path space.

## Kernel-checked public modules

- `Renewal.Foundations`
- `Renewal.Balancing`
- `Renewal.Collision`
- `Renewal.CompletePreservation`
- `Renewal.CavityMean`
- `Renewal.Cavity`
- `Renewal.EffectiveDegree`
- `Renewal.Additive`
- `Renewal.AdditiveLargeOrder`
- `Renewal.Freezing`
- `Renewal.Selection`
- `Renewal.Memory`
- `Renewal.EmbeddedChain`
- `Renewal.FiniteDobrushin`
- `Renewal.MeasurableDobrushin`
- `Renewal.ResidualMemory`
- `Renewal.VarianceCriteria`
- `Renewal.StationaryAge`
- `Renewal.Concentration`
- `Renewal.QSDSwitching`
- `Renewal.FiniteBin`
- `Renewal.Fidelity`
- `Renewal.GlobalFidelity`
- `Renewal.CanonicalFidelity`
- `Renewal.KernelLipschitz`
- `Renewal.LocalMemoryBounds`
- `Renewal.PerturbativeMemory`
- `Renewal.PacketEfronStein`
- `Renewal.SparsePreservation`
- `Renewal.BirthDeath`
- `Renewal.BirthDeathPotential`
- `Renewal.BirthDeathHitting`
- `Renewal.FiniteCTMC`
- `Renewal.FinitePDMP`
- `Renewal.FinitePDMPClock`
- `Renewal.ExponentialClockTail`
- `Renewal.ExponentialCompensator`
- `Renewal.ExponentialMemoryless`
- `Renewal.FinitePDMPResidualClock`
- `Renewal.FinitePDMPFlowRestart`
- `Renewal.FinitePDMPPhysicalRestart`
- `Renewal.FinitePDMPFuture`
- `Renewal.FinitePDMPPhysicalCutoff`
- `Renewal.FinitePDMPIntensity`
- `Renewal.FiniteCavityPDMP`
- `Renewal.FinitePDMPRealTime`
- `Renewal.FinitePDMPLocallySingular`
- `Renewal.FinitePDMPLocallySingularMarginal`
- `Renewal.FinitePDMPStopping`
- `Renewal.AttractiveCoupling`
- `Renewal.TransportReward`
- `Renewal.TransportDuality`
- `Renewal.AgePDE`
- `Renewal.AgePDEWellPosed`
- `Renewal.AgePDEWeak`
- `Renewal.AgePDEMeasureSolution`
- `Renewal.AgePDEContinuation`
- `Renewal.AgePDEContraction`
- `Renewal.AgePDETransport`
- `Renewal.AgePDETransportDefinite`
- `Renewal.AgePDEProcess`
- `Renewal.AgePDEProcessSolution`
- `Renewal.AgePDEDynkin`
- `Renewal.AgePDETimeDependentDynkin`
- `Renewal.AgePDETimeDependentCompensator`
- `Renewal.AgePDEMarginalDynkin`
- `Renewal.AgePDEBackward`
- `Renewal.AgePDEBackwardDensity`
- `Renewal.AgePDEBackwardGlobal`
- `Renewal.AgePDEBackwardDominating`
- `Renewal.AgePDEProcessIdentification`
- `Renewal.RightContinuousPath`
- `Renewal.AgePDERightContinuous`
- `Renewal.AgePDEStoppingTime`
- `Renewal.AgePDECouplingProcess`
- `Renewal.AgePDECouplingDynkin`
- `Renewal.IntegralGronwall`
- `Renewal.AgePDEGlobalContraction`
- `Renewal.AgePDECouplingMarginal`
- `Renewal.AgePDEStationary`
- `Renewal.AgePDEGlobalAttraction`
- `Renewal.AgePDEStationaryProcess`
- `Renewal.InfiniteAttractiveSchedule`
- `Renewal.InfiniteMergedProcess`
- `Renewal.InfinitePhaseOrder`
- `Renewal.FiniteBlockCoalescence`
- `Renewal.FiniteBlockGraphicalSplit`
- `Renewal.FiniteBlockTimedSplit`
- `Renewal.FiniteBlockPoissonCounts`
- `Renewal.FiniteBlockProposalSplit`
- `Renewal.FiniteBlockProposalTimed`
- `Renewal.FiniteBlockProposalRecords`
- `Renewal.FiniteBlockClockSchedule`
- `Renewal.CausalConeMoments`
- `Renewal.CausalCone`
- `Renewal.BatchBirthLaw`
- `Renewal.CausalConeDomination`
- `Renewal.PDEFamilyContraction`
- `Renewal.RandomGraphTransfer`
- `Renewal.PhaseContraction`
- `Renewal.PhaseTarget`
- `Renewal.FrozenPhase`
- `Renewal.HomogeneousContraction`
- `Renewal.FamilyContrast`
- `Renewal.ClosedScaledBlock`
- `Renewal.LinearOverlap`
- `Renewal.GeneralFinitePDMP`
- `Renewal.SwitchingExponent`
- `Renewal.CollectivePotential`
- `Renewal.StationaryLDP`
- `Renewal.HamiltonJacobi`
- `Renewal.PoissonExponentialBounds`
- `Renewal.Certificates.Interval`
- `Renewal.Certificates.K2`
- `Renewal.StatementLedger`
- `Renewal.AllStatements`
- `Renewal.Interfaces.Analytic` (declarations of interfaces only)
- aggregate module `Renewal`

## Kernel-proved paper mappings

The proved ledger entries include the following matching kernel-checked identifiers:

- `Renewal.static_mean_preservation`
- `Renewal.corrected_cavity_mean_formula`
- `Renewal.integrated_cavity_mean_bound`
- `Renewal.exact_cavity_survival_product`
- `Renewal.uniform_survival_fidelity`
- `Renewal.explicit_additive_distortion_floor_from_refractory`
- `Renewal.functional_infinite_degree_additive_limit`
- `Renewal.two_endpoint_criterion_iff`
- `Renewal.weibull_freezing_criterion`
- `Renewal.whole_system_no_event_probability_extended`
- `Renewal.hiddenPhaseCovariance_eq_weightedVariance`
- `Renewal.VarianceCriteria.overlap_corrected_second_moment`
- `Renewal.VarianceCriteria.reinforced_inverse_participation_independent`
- `Renewal.Concentration.dependencyGraph_twoSidedTail`
- `Renewal.EmbeddedChain.RewardChain.trajectory_memory_operator_formula`
- `Renewal.ResidualMemory.persistent_field_dichotomy_geometric`
- `Renewal.QSDSwitching.qsd_exact_switching_rate`
- `Renewal.FiniteBin.two_age_is_kOne`
- `Renewal.FiniteBin.finite_bin_stationary_profile`
- `Renewal.StationaryAge.stationary_age_density_observed_hazard_and_L2`
- `Renewal.StationaryAge.stationary_scaled_renewal_states`
- `Renewal.balancing_feasibility_and_homogeneous_normalization`
- `Renewal.Collision.elementary_symmetric_collision_bound`
- `Renewal.CompletePreservation.dynamic_complete_hypergraph_preservation`
- `Renewal.CompletePreservation.mixed_complete_tendstoInMeasure`
- `Renewal.SparsePreservation.sparse_preservation_from_local_self_averaging`
- `Renewal.TransportReward.exact_overlap_reward`
- `Renewal.exact_disjoint_block_specialization`
- `Renewal.TransportOptimization.universal_constructive_reward_bound`
- `Renewal.TransportOptimization.monotone_multiplicative_ot_no_go`
- `Renewal.NormalizedIncidence.normalized_incidence_largest_eigenvalue`
- `Renewal.additive_selfconsistent_on_Icc`
- `Renewal.EmbeddedChain.RewardChain.reversible_absoluteSpectralGap_memory_decay`
- `Renewal.EmbeddedChain.RewardChain.two_sided_memory_formula`
- `Renewal.EmbeddedChain.RewardChain.reducing_projection_memory_split`
- `Renewal.QSDSwitching.metastable_residence_lower_bound`
- `Renewal.exact_two_phase_switching_memory`
- `Renewal.StationaryLDP.collective_stationary_large_deviation_principle`
- `Renewal.AgePDE.boundedAgeWasserstein_gluedSlabDensities_decay`
- `Renewal.FiniteCTMC.collective_meanHittingTime_formulas`
- `Renewal.TransportOptimization.canonical_transport_decomposition_and_drift`

Other elementary helper theorems in the same modules are also kernel-checked
but are not one-to-one mappings of labeled supplement statements.

The complete labeled two-age theorem is mapped to
`Renewal.exact_two_age_bistability_threshold`.  Its component results include
`Renewal.collective_two_critical_points_iff_threshold`,
`Renewal.collectiveEquilibriumCurve_exact_three_roots`,
`Renewal.collective_three_equilibria_stability`, and the non-bistable
uniqueness theorems at/below threshold and for `m = 2`.

The balancing development now also proves the conditional-expectation form
`Renewal.static_mean_preservation_integral` against an explicit conditional
partner measure. The freezing development proves the endpoint power
integrability equivalence and the exact whole-system no-event probability in
the unit-exponential time-change construction.

`Renewal.Cavity` constructs the focal survival event from a measurable cavity
path law and an independent unit-exponential clock.
`Renewal.exact_cavity_survival_product` proves both the exact Feynman--Kac
expectation and its factorization into target survival and the exponential
cavity fluctuation. In the bounded finite setting,
`Renewal.FinitePDMP.bounded_cavity_feynmanKac_identification` constructs that
cavity law by deleting focal incident edges, maps its marked proposal skeleton
to a jointly measurable real-indexed age path, and instantiates the abstract
identity. Thus `thm:fk` no longer takes a supplied path law in the bounded
finite model. The separate manuscript assumption `ass:wp` also requests a
strong-Markov theorem at arbitrary real stopping times. The locally singular
recursively restarted process is now constructed below under an explicit
uniform integrated-intensity non-explosion criterion, but its cavity/Feynman--
Kac identification is now also instantiated by the constructed non-explosive
locally singular cavity trajectory under the exact target/deleted-edge
integrability hypotheses. Arbitrary-stopping-time strong-Markov semantics
remain conditional.
`Renewal.FinitePDMP` proves
finite integrated intensity on every deterministic no-jump segment, constructs
a normalized Markov candidate transition and its infinite Ionescu--Tulcea
trajectory law, and proves almost-sure non-explosion of the dominating
exponential clock.  A deterministic real-time cadlag interpolation is now
constructed from timed candidate skeletons.  Under the timed trajectory law
itself, every one-step transition is proved to increase the physical timestamp
almost surely, and the entire timestamp sequence is therefore strictly
increasing almost surely.  More strongly, the timestamp marginal of every
complete candidate transition is exactly the current time plus a rate-`Λ`
exponential law; this is proved by composing the exponential flow marginal
with the Dirac timestamp marginal of the reset kernel.  This law is now also
lifted through the Ionescu--Tulcea construction: conditionally on the complete
finite candidate history, the next timestamp has the current-time-plus-
exponential kernel. `Renewal.FinitePDMPClock` now closes the corresponding
whole-trajectory gap: the complete sequence of inter-candidate increments has
exactly the infinite product law of independent rate-`Λ` exponential random
variables, the complete physical timestamp process is its cumulative-sum
image, and the actual timed Ionescu--Tulcea trajectory is almost surely locally
finite below every finite horizon. For an arbitrary probability initial law,
the same module now also proves the exact candidate-index marginal recursion
`Law(X_{n+1}) = K ∘ Law(X_n)` and its iterated form
`Law(X_n) = K^n ∘ Law(X_0)`. Thus the constructed skeleton has a literal
kernel semigroup, not merely the regular conditional one-step statement. On
every measurable event determined by the history through index `n`, Lean now
also proves the exact restricted next-state kernel integral. A corollary gives
this identity on every stopping-index atom that factors through that finite
history. This is the discrete atomwise strong-Markov building block; summing
atoms and transporting it through the physical-time interpolation remain.
The exponential-clock part of that transport is now kernel-checked separately:
`Renewal.ExponentialMemoryless` proves both the exact conditional residual-tail
law and equality of the full translated conditional probability measure with
the original exponential law. `Renewal.FinitePDMPResidualClock` transports
this measure-valued identity through any measurable candidate-gap observable
with exponential pushforward law. `Renewal.FinitePDMPFlowRestart` then proves
that conditioning the complete timed deterministic-flow segment to survive
for `s` units is exactly the exponential-flow law restarted from the state
advanced by `s`. A general conditioning-through-bind lemma for kernels that
exactly preserve an observable then shows that conditioning the complete
post-reset candidate law itself gives the fresh candidate kernel from the
advanced state. This is also stated directly at physical time `t`, with
elapsed time `t - t_n`. Thus no
memorylessness or deterministic-flow restart assumption remains at a fixed
point inside a candidate interval. The outstanding theorem is the conditional
law of the complete post-stopping-time marked path. The next-candidate part of
that decomposition is now complete in `Renewal.FinitePDMPPhysicalRestart`:
Lean proves full history-dependent one-step disintegration, the restart
identity for a measurable random physical time on every fixed cutoff atom,
and its countable sum over a represented random cutoff. This physical restart
identity is stable under binding an arbitrary measurable state-dependent
continuation law. The discrete-skeleton
iteration is now complete in `Renewal.FinitePDMPFuture`: partial and full
continuation kernels have the exact `K^m` coordinate marginals; averaging the
full continuation kernel reconstructs the original trajectory measure;
arbitrary joint history/future events disintegrate correctly; and these
identities sum over every represented adapted natural stopping index to a
whole-future skeleton strong-Markov theorem. What remains is instantiating the
generic physical-restart/continuation composition with the concrete shifted
real-time path, and packaging the finite-history atom representation from the
real stopping-time filtration.
`Renewal.FinitePDMPPhysicalCutoff` additionally constructs jointly measurable
finite-history approximations to the last candidate before a physical time,
proves exact eventual stabilization at the canonical supremum cutoff, and
deduces almost-everywhere measurability of that cutoff at every measurable
random time (hence at every finite real stopping time) under the already
proved strict/local-finite path regularity. The remaining restart-law gap is
therefore conditional distribution, not measurability of the cutoff, selected
embedded timed state, stopped physical state, or shifted path.
`Renewal.FinitePDMPIntensity` adds the
canonical marked extension: it retains every pre-reset state and accept/reject
mark, proves that forgetting them recovers the original timed transition, and
identifies the regular conditional mark law given the pre-reset state. The
proposal-rate identities `Λ p_e=λ_e` and
`Λ p_{\mathrm{accepted}}=∑_eλ_e`, together with their interval-integrated
compensator forms along every no-jump segment, give the bounded finite model's
continuous-time conditional-intensity semantics. The complete marked
trajectory retains the exponential product clock and has locally finite
accepted-edge counting processes. These facts are now bundled by
`Renewal.FinitePDMP.BoundedFinitePDMPSemantics` and constructed unconditionally
by `Renewal.FinitePDMP.bounded_finite_pdmp_semantics`; the package includes the
probability law, next-record regular conditional law, non-explosion, exact
edge intensities, and accepted-count local finiteness.

`Renewal.Fidelity` proves the manuscript's bulk--tail argument with explicit
constants `fidelityConstant A M` and `fidelityThreshold A`. The theorem derives
the nonnegative-time KS bound from a centered sub-Gaussian cavity functional,
nonnegative killing, and the two exact cavity identities. The module also
connects the existing finite dependency-coloring theorem to the required
sub-Gaussian proxy. This discharges `thm:KS-rate`; `ass:dependency` and
`ass:wp` remain hypotheses because the theorem in the manuscript assumes them.

The bounded finite-PDMP development now retains physical candidate times,
constructs the corresponding infinite Ionescu--Tulcea trajectory measure, and
identifies the regular conditional law of the next timed state given the whole
finite candidate history.  For the canonical exponential clock, positivity,
strict increase, and local finiteness of candidate times are kernel-checked.
Strict increase is now also proved directly under the timed candidate
trajectory measure, by a generic Ionescu--Tulcea support-lifting theorem.
The full candidate kernel's exact exponential timestamp marginal and its
regular conditional form given the complete finite trajectory history are
also kernel-checked. The whole infinite-trajectory/product-law identification,
its cumulative timestamp image, and local finiteness under the actual timed
trajectory law are now kernel-checked in `Renewal.FinitePDMPClock`.
The coordinate laws of every homogeneous candidate skeleton are additionally
proved to satisfy the exact Markov recursion and Chapman--Kolmogorov power
formula from an arbitrary probability initial law. This supplies the
deterministic-index semigroup foundation for stopped-index theorems. The exact
next-state identity is also proved on every finite-history measurable event
and on every represented stopping-index atom. These atomwise identities are
now summed over every adapted natural-valued stopping index in
`Renewal.FinitePDMPStopping`, both as a countable transition-law sum and as the
kernel integral `Pr(X_{τ+1} ∈ B) = ∫ K(X_τ,B)`. It is not yet the physical-time
or arbitrary real-stopping-time strong Markov identity.
The scalar physical-time compensation bridge is now complete. The new
`Renewal.ExponentialCompensator` module proves the real and nonnegative
layer-cake identities for a stopped exponential clock, including signed
bounded integrands. `Renewal.FinitePDMPClock` supplies the bounded measurable
history/next-state disintegration theorem. `Renewal.AgePDEDynkin` instantiates
both results for the scalar reset generator, sums them over deterministic
candidate truncations, proves stabilization at the random locally finite
cutoff, and justifies the expectation limit by dominated convergence with
explicit bounds. The resulting `integral_scalarAgeRealTime_dynkin` is the
expected physical-time Dynkin identity for every bounded `C¹` test and every
probability initial age law.
The deterministic interpolation is proved to age at unit speed and to be
continuous between candidates, right-continuous at candidate timestamps, and
to have the stated pre-reset left limits. The complete scalar interpolation is
now proved right-continuous at every real time almost surely. Joint evaluation
is measurable on the resulting right-continuous path space, every finite real
stopping time is proved ambient-measurable, and its stopped physical-age value
is measurable on the pulled-back skeleton filtration. The complete shifted
future path `s ↦ A(τ+s)` is also a measurable right-continuous-path-valued
random variable. What remains from the
bounded part of `ass:wp` is the conditional restart-law identity at arbitrary
real stopping times. The bounded finite
Poisson-uniformized process now has the full marked conditional laws, exact
instantaneous edge and total intensities, integrated no-jump compensators, and
local finiteness under its own trajectory measure. These results completely
discharge the bounded finite case of `ass:wp`. The bounded marked
cavity law is now constructed in `Renewal.FiniteCavityPDMP` by deleting every
edge incident to the focal vertex, proving domination by the full
uniformization bound, and instantiating the complete bounded-PDMP semantics.
`Renewal.FinitePDMPRealTime` packages the complete interpolation as a
measurable random element of `ℝ → V → ℝ`, proves its mapped law is a
probability measure, proves regularity of the actual marked trajectory almost
surely, and performs the bounded cavity Feynman--Kac identification.
`Renewal.FinitePDMPLocallySingular` formalizes the non-bounded segment layer:
local integrability of every edge-product clock after every restart implies
local integrability of the total clock and the exact exponential time-change
survival law. At every positive-rate event state it also constructs the exact
hazard-proportional hyperedge mark PMF and proves its normalization. If a
restarted cumulative intensity is continuous and diverges,
Lean now proves that every nonnegative exponential threshold has an exact
finite nonnegative inverse time; dependent choice selects these inverse gaps
simultaneously at every restart. It also supplies a concrete sufficient non-explosion
criterion: if every restarted cumulative intensity is bounded by `Λ T`, any
realized time-change gap dominates its unit-exponential clock divided by
`Λ`; hence the selected recursive timestamps diverge and only finitely many
events occur before each finite horizon whenever the driving clock sums
diverge, in particular almost surely for the canonical exponential clocks.
The file now additionally defines a canonical first-passage inverse and proves
that continuity forces exact threshold attainment. A countable rational
generalized inverse is jointly measurable whenever the cumulative clock is
jointly measurable at rational times; divergence and nonnegativity prove that
this inverse is finite. For every continuous cumulative clock monotone after
time zero, Lean proves that this rational generalized inverse equals the exact
canonical first-passage inverse. Consequently the exact inverse is jointly
measurable whenever the cumulative clock is measurable at rational times.
Lean now verifies those hypotheses for the concrete locally integrated
hypergraph intensity, constructs the deterministic exact gap/post-flow-state
Markov kernel, and composes it with a unit-exponential clock to obtain an
actual probability-preserving one-segment kernel with the exact integrated-
hazard survival law. A total measurable mark kernel agrees with the
hazard-proportional edge law at every positive-rate state and records an
explicit fallback only at zero total rate. Lean composes the clock, mark, and
edge reset into a timed one-jump Markov kernel, recursively iterates it by
Ionescu--Tulcea to obtain a probability trajectory law, and proves the exact
regular conditional next-state law at every deterministic jump index. The
cumulative intensity is jointly measurable in restart state and elapsed time.
Mapping every realized transition through its integrated intensity gives an
exact unit-exponential law, and the complete recovered-clock sequence has the
infinite product law of independent unit exponentials. The physical gaps are
nonnegative almost surely. Under the uniform integrated-intensity bound, Lean
transfers exponential-clock divergence directly to the constructed trajectory
law and proves that only finitely many realized events occur before every
finite physical horizon. Moreover, if total intensity is positive at every
restart state, every segment, marked segment, candidate, timed, and full
trajectory law is independent of the arbitrary zero-rate fallback mark. The
physical timestamps are also proved strictly increasing almost surely. The
file maps the completed jump trajectory to a jointly measurable real-indexed
age path, proves that its image law is a probability measure, proves the exact
between-jump interpolation identity, and packages start time zero, strict
timestamps, and divergence to infinity in
`LocallySingularFinitePDMPRealTimeSemantics`. The remaining general-PDMP
qualifications are a packaged strong Markov theorem at arbitrary real stopping
times and a real-indexed counting-process compensator/martingale theorem. The
locally singular cavity/Feynman--Kac identity is now instantiated by the
constructed non-explosive cavity trajectory under explicit focal-functional
integrability hypotheses. The physical waiting-time
conditional-intensity semantics itself is now complete: the reset candidate
and timed kernels have the exact integrated-hazard survival and event-time
laws, and that survival identity is the regular conditional next-jump law
given every finite trajectory history.
Local integrability alone
still does not imply this uniform criterion, so arbitrary locally integrable
singular hazards are not claimed to be non-explosive.

The constructed scalar real-path space now has its canonical natural
filtration in `Renewal.AgePDE.scalarAgeNaturalFiltration` and the standard
right-continuous augmentation
`Renewal.AgePDE.scalarAgeRightContinuousFiltration`. The coordinate process is
kernel-checked to be strongly adapted, the augmented filtration is
right-continuous by construction, and deterministic physical times are proved
to be stopping times. `Renewal.RightContinuousPath` proves measurable joint
evaluation by countable upper-lattice approximation, both for real paths and
for paths valued in an arbitrary pseudo-metric Borel space; its generic
future-path shift is measurable as well. Thus the same path-space tool is
available for finite-dimensional and weak-measure LDP state spaces, while
`Renewal.AgePDEStoppingTime` proves that every finite real stopping time is
ambient-measurable and that the stopped scalar age is a genuine measurable
random variable on the concrete skeleton filtration. This makes the remaining
strong-Markov obligation precise: prove the restart/conditional-law identity
for every such stopping time. No Markov or martingale identity is assumed by
the filtration definitions.

The general asymptotic formulation of `thm:two-endpoint` is under-specified as
written in the manuscript: behavior at zero and infinity alone does not rule
out a nonintegrable singularity at an intermediate positive age. A complete
general version requires local integrability on every compact subset of
`(0,∞)`. The existing ledger mapping proves the exponent equivalence, while
`Renewal.two_endpoint_power_integrability_iff` now proves the corresponding
endpoint power-integrability facts. No full asymptotic-comparison theorem is
claimed until the missing interior regularity hypothesis is added to the
source statement.

The hypothesis of `lem:feedback` is also insufficient for its displayed
two-sided derivative as written.  Integrability of
`survival * (1 + cumulativeHazard)` at exponent one does not imply that
`I(c) = ∫ survival^c` is finite for any `c < 1`; for example, integrable tails
of order `1 / (a (log a)^p)` with `p > 2` have the stated logarithmic moment
but no left power-integrability neighborhood.  The source needs either a
one-sided derivative or an explicit power-integrability/dominating hypothesis
on `c` near one.  Consequently `lem:feedback` and the generic local "if and
only if" portion of `thm:selection-window` are not promoted.

`prop:no-exact-two-state-lumping` also needs a qualification in its first
sentence. Equal young mass and different boundary density do not alone force
different young-mass drift: the old-cell reset flux could differ by exactly
the compensating amount. Its proof explicitly uses the stronger witness in
which the reset flux is the same. More generally, autonomy forces the *sum*
of transport and reset contributions to be determined by the cell masses;
separate determination of each contribution requires an independent-variation
assumption. `Renewal.ProfileObstruction` kernel-checks the corrected finite
logic for both hidden boundary flux and hidden within-cell reset averages, but
the ledger statement is not promoted until the manuscript hypotheses are
made precise.

The adjacent `thm:no-one-moment-Hamiltonian-closure` does not have that
problem and is now promoted. `Renewal.ProfileObstruction` differentiates the
manuscript's exact exponential reset channel twice, proves that its second
momentum derivative is `x (h(0)-x)^2`, and constructs inside every
nondegenerate hazard interval a Dirac law and a symmetric equal-weight
two-point law with the same mean and different cubic profile moments. The
no-closure theorem permits an arbitrary profile-dependent term linear in
momentum and any feedback multiplier that is nonzero on the interval. Since
a representation asserted for every probability law would in particular
hold on these two-point laws, this finite witness proves the full negative
claim without constructing the continuum age-profile process.

`cor:profile-dispersion-observable` is now promoted as well. The same module
first proves the exponential reset-channel expansion with an explicit
uniform third-order bound, lifts that bound through arbitrary finite measures
using Mathlib's product-filter integral asymptotics, and then proves the exact
equal-mean Hamiltonian difference. The coefficient of `θ` is the difference
of the complete first-profile terms, while the coefficient of `θ²/2` is the
common feedback multiplier times the difference of the cubic profile moments.
The theorem states the necessary Bochner integrability conditions explicitly;
bounded measurable hazards under probability laws are the manuscript case.

`prop:exact-contact-set-gap` is now fully promoted. For an arbitrary
probability measure, `Renewal.ProfileObstruction` proves that the affine
supporting-line gap is exactly the integral of its nonnegative slack and that
zero gap is equivalent to full mass on the contact set. It also proves the
rigidity clause: if there are exactly two distinct contacts, the mass and mean
constraints force the displayed barycentric two-Dirac law. The degenerate
one-contact interpretation is the corresponding coincident-endpoint case.

`cor:quadratic-primal-dual-gap` is now promoted. `Renewal.HamiltonJacobi`
computes both derivatives of the dimensionless exponential residual, applies
Taylor's theorem on the full residual interval, and obtains the manuscript's
exact coefficient `exp(R) * (1 + R) / 2`. The pointwise identity is then
lifted through an arbitrary measure, giving the time--age path estimate once
that measure is instantiated as the controlled path occupation measure.

`thm:continuum-primal-dual-gap` is now promoted in its exact weak-equation
form. On an arbitrary occupation measure, Lean identifies action minus dual
with the Poisson entropy against the exponentially tilted intensity, proves
nonnegativity, and proves that equality holds exactly when the controlled
intensity equals the exponential tilt almost everywhere. The controlled-path
chain rule is exposed as the precise identity identifying the manuscript's
boundary/test-field expression with the integrated dual.

`thm:finite-bin-primal-dual-gap` is now promoted too. A single finite channel
type represents the disjoint union of the aging and reset flows. The theorem
integrates the exact channelwise identity in time, permits zero controlled
flows, proves nonnegativity, and characterizes zero gap by the exponential
tilt of every channel almost everywhere. The finite continuity-equation
chain rule is stated explicitly as the path-dual identity.

`prop:strict-envelope-calibrator` is now promoted. Lean proves the strict
convex chord estimate between zero momentum and the positive zero-energy root,
then uses the extreme-value theorem on the compact mean corridor to obtain a
uniform positive margin. A final envelope-domination theorem transfers that
margin to every profile Hamiltonian whose mean lies in the corridor.

`prop:interaction-order-cutoff` is now fully promoted. `Renewal.InteractionOrder`
constructs the unique positive root of
`m * delta * (1 + delta)^(m - 1) = 1`, proves the exact scalar threshold,
derives the model common/excess inequality from the stated relative hazard
bounds, verifies the elementary `delta <= 1/(3m)` criterion, constructs the
unique positive solution `W(1)` of `w * exp w = 1`, and proves
`m * delta_m -> W(1)`.

`prop:reset-aware-order-cutoff` is also fully promoted. For each fixed
`theta` in `[0,1]`, Lean constructs the unique positive reset-aware root,
proves the exact strict threshold and the elementary
`1 / (3 * (m - 1 + theta))` sufficient bound, establishes the same `W(1)`
high-order limit, and proves strict finite-order improvement over the original
cutoff whenever `theta < 1`.

`prop:canonical-bridge-action` is now promoted in its finite classical-solution
form. Lean checks that the first canonical equation produces the exponentially
tilted admissible flux, identifies the canonical `p · xdot - H` integral with
the Poisson entropy action, obtains the variational quasipotential upper bound,
and proves constancy of the Hamiltonian from the canonical chain rule. This is
a deterministic finite-dimensional theorem and does not assume or establish
the stochastic path-space LDP.

`lem:regularized-weibull-modulus` is now fully promoted. The concrete
real-power hazard is defined in `Renewal.HazardFamilies`; Lean proves its
physical-age range, differentiates both branches, establishes the sharp
derivative bound `Delta * |alpha - 1| / tau`, and derives the bounded-age
metric modulus `ell <= Delta` at scale `|alpha - 1| / tau`.

`lem:hyperexponential-modulus` is now fully promoted as well. For an arbitrary
finite positive probability vector, Lean normalizes the posterior weights,
identifies the hazard as their rate mean, proves that its derivative is minus
their variance, proves Popoviciu's sharp `Delta_mu^2 / 4` bound, and obtains
the bounded-age metric modulus `ell <= Delta_mu` at
`eta = Delta_mu / 4`. The zero-contrast constant-hazard case is included.

`lem:derivative-reset-bound` is fully promoted in its literal pointwise
modulus form. Lean proves that any constant bounding
`|q'(s)| min(s, eta⁻¹)` bounds the positive signed-reset drift by
`C r_eta(a,b)`. The argument formalizes the truncated-age triangle
inequality, reset visibility, and the mean-value theorem, and in fact does
not require monotonicity of the hazard.

The strict reset-aware regularized-Weibull calculation is also kernel-checked:
the one-variable power profile is increasing up to its cutoff and decreasing
afterward, the resulting constant is identified exactly with both displayed
branches of `vartheta_alpha`, it lies strictly between zero and one, and it
controls the exact positive signed-reset drift. This does not yet promote
`prop:RW-reset-aware-modulus`, because that labeled proposition additionally
calls the still-conditional homogeneous block threshold a sufficient process
contraction criterion.

For both hyperexponential and regularized-Weibull V3 bounds, Lean now defines
the manuscript's explicit `beta`, `Ahat`, `Bhat`, and `Qhat` expressions,
proves `Qhat(0)=1/(1+c)`, proves continuity at zero, and derives a genuine open
neighborhood on which `Delta < hminus` and `Qhat < 1`. The two printed
three-body numerical inequalities (`< 0.900` and `< 0.907`) are checked by
exact rational normalization. The labeled contraction corollaries remain
conditional only because the passage from these algebraic constants to the
actual block coefficient `q_infty` uses the unconstructed V3 transfer.

The exact Weibull part of `thm:selection-window` is nevertheless proved
without analytic interfaces.  `Renewal.Selection` identifies the map with
multiplication by `((m : ℝ) - 1) * (1 / α - 1)` in logarithmic coordinates,
proves the formula for every iterate, proves global convergence from every
positive initial scale when the multiplier has modulus below one, and solves
that inequality as the manuscript's two exact stability windows (`m = 2` and
`m ≥ 3`).

## New finite analytic foundations

The following developments are now kernel-checked without importing
`Renewal.Interfaces.Analytic`:

- `Renewal.EmbeddedChain`: explicit finite kernels, invariant laws,
  transition rewards, kernel powers, and the finite residual-memory operator
  identity;
- `Renewal.ResidualMemory`: the finite law-of-total-covariance decomposition,
  weighted Cauchy--Schwarz control of the empirical residual, the exact
  geometric variance bound, and the nonzero persistent-response consequence;
- `Renewal.EnvironmentBlind`: deterministic inversion of independent iid
  exponential thresholds, the exact integrated-intensity survival law, iid
  focal intervals, zero covariance at every positive lag, and the
  constant-intensity Poisson specialization;
- `Renewal.Concentration`: independent-within-color sub-Gaussian aggregation,
  the chromatic proxy bound, scaling, and exact one- and two-sided Chernoff
  consequences;
- `Renewal.VarianceCriteria`: overlap-corrected finite covariance bounds and
  the exact independent inverse-participation variance identity;
- `Renewal.QSDSwitching`: finite killed kernels, quasi-stationary geometric
  survival, and exact reciprocal mean exit time;
- `Renewal.FiniteBin`: the algebraic `K=1` identification, the normalized
  finite-bin profile with its terminal-bin correction, and the complete
  stationary-profile convergence theorem.  Its logarithmic error is bounded by
  `A h c² H² / 2`; exponentiation and a proved Riemann-sum estimate give
  locally uniform convergence of every survival-product prefix.  The scaled
  interior normalizer and terminal atom are both controlled explicitly, and
  their exact sum is proved to converge to the capped continuum normalizer.
  Normalized expectations converge for every bounded continuous test; a
  positive hazard lower bound yields integrability of the full renewal law,
  removal of the cap, and vanishing of the tail atom.  A nonzero derivative at
  a continuum root gives the strict local brackets needed to transfer roots
  under locally uniform finite-bin approximation;
- `Renewal.AgePDE`: explicit initial and renewal-born characteristics, their
  transport--killing ODEs, the assembled characteristic solution, the
  nonlinear characteristic fixed-point operator and its exact initial/
  renewal-boundary semantics, the integrating-factor converse identifying
  every classical transport solution with that characteristic formula on
  the physical quadrant, plus mass conservation for every weak solution;
- `Renewal.AgePDEWellPosed`: complete scalar path spaces, quantitative
  Volterra estimates, an invariant closed cone, a derived Banach contraction,
  unique local finite-horizon nonlinear mild solutions, identification of the
  scalar fixed point with the density's actual hazard mean, and exact
  integrated old/reset-born characteristic equations. The continuity,
  invariance, Lipschitz, contraction, and fixed-point results also have
  restart-compatible versions requiring only an integrable nonnegative
  unit-mass density. These theorems use no age-PDE interface or
  project-specific axiom;
- `Renewal.AgePDEWeak`: exact characteristic mass balances, preservation of
  unit mass, probability-density slices, and the smooth compact-test weak
  generator identity with the nonlinear renewal reset term. Integrability,
  old-mass differentiation and balance, total-mass preservation, probability
  slices, and bare-mean closure are additionally proved for merely integrable
  restart data;
- `Renewal.AgePDEMeasureSolution`: probability-measure packaging of every
  nonlinear density slice and the full measure-valued weak generator
  identity;
- `Renewal.AgePDEContinuation`: causality of the scalar Volterra update,
  exact compatibility of both characteristic branches across horizons, and
  restriction/gluing of bounded mean-path fixed points and their complete
  characteristic densities on shorter physical rectangles, plus unique local
  restart solutions, the unique infinite probability-preserving chain of
  consecutive nonlinear slabs, and its canonical absolute-time glued density
  with exact initial slice, probability slices, arbitrary-horizon accumulated
  weak generator equation, and choice independence;
- `Renewal.AgePDEContraction`: the bounded age cost, signed reset changes,
  the exact common/excess nonlinear generator, reset and mismatch bounds,
  probability-slice hazard-mean bounds, exact feedback-power Lipschitz
  coefficient, the manuscript contraction-margin identity, and the continuous
  Grönwall decay step;
- `Renewal.AgePDETransport`: concrete probability couplings, the bounded
  Wasserstein infimum, hazard-mean control without assuming optimizer
  attainment, and the induced nonlinear feedback mismatch estimate;
- `Renewal.AgePDECouplingProcess`: the measurable bounded three-mark
  common/excess coupling trajectory from deterministic or arbitrary
  probability-coupled initial ages, exact marginal reset rates, flow-cost
  invariance, exact rate-sum generator identity, an integrable total-rate
  bound, and the one-candidate-step contraction estimate. The distributed
  trajectory has its exact supplied time-zero law, almost-sure strict
  timestamps, and its real-time interpolation is proved to start from the
  supplied coupling with exactly the supplied expected cost. The actual
  candidate kernel now satisfies an exact resolvent identity: expected
  post-candidate cost is the exponential-flow average of current cost plus the
  nonlinear generator drift divided by the dominating rate;
- `Renewal.AgePDEProcess`: the bounded scalar renewal process, including
  arbitrary probability-distributed initial ages, measurable real-time
  interpolation, almost-sure strict timestamps under distributed initial laws,
  probability fixed-time marginals, exact recovery of the supplied law at
  physical time zero, and preservation of nonnegative ages by the one-step
  kernel, complete skeleton, interpolation, and fixed-time marginals;
- `Renewal.AgePDEProcessSolution`: the concrete scalar real-time PDMP driven
  by a nonlinear mild solution's feedback and initialized from its complete
  initial age-density law, whose physical-time-zero marginal is proved equal
  to the analytic density measure and whose every fixed-time marginal is
  proved supported on the nonnegative age half-line;
- `Renewal.AgePDEDynkin`: exact finite-candidate and physical-time pathwise
  Dynkin decompositions for the constructed scalar interpolation, exact
  assembly of characteristic pieces into the time integral, the scalar
  candidate jump-resolvent and compensated-increment identities, and
  Chapman--Kolmogorov power formulas
  for arbitrary initial trajectory laws. At every fixed nonnegative horizon,
  the pathwise identity is also proved almost surely under both fixed-start
  and probability-distributed-start non-explosive scalar trajectory laws,
  with its random finite cutoff;
- `Renewal.AgePDETimeDependentDynkin`: the corresponding deterministic
  Dynkin decomposition for observables depending jointly on age and physical
  time, stated using the derivative along age characteristics;
- `Renewal.AgePDETimeDependentCompensator`: timestamp-aware one-step
  uniformization and stopped exponential-clock compensation, finite-chain
  compensation, random-cutoff stabilization, explicit dominated-convergence
  bounds, the full expected time-dependent Dynkin identity, and conservation
  of expectations for bounded characteristic-smooth backward-generator
  solutions;
- `Renewal.AgePDEBackward`: joint continuity of the backward characteristic
  formula, a complete-space Volterra boundary operator, its explicit
  `T*C*H` contraction estimate and unique fixed point on short slabs,
  characteristic generator identities, a globally bounded slab extension,
  and exact terminal-to-initial duality for both path expectations and the
  constructed fixed-time PDMP marginal;
- `Renewal.AgePDEBackwardDensity`: continuous forward/backward Volterra
  reciprocity, its renewal-flux specialization, exact compact-test duality
  for the characteristic density, invariance under the physical half-line
  hazard clamp, and equality of the concrete PDMP marginal with the analytic
  density measure on every backward-contracting slab;
- `Renewal.AgePDEBackwardGlobal`: a Bielecki-weighted backward boundary map,
  its exact `C*H/α` contraction estimate, arbitrary-horizon existence and
  uniqueness of the boundary trace, and literal arbitrary-horizon equality
  of both the unclamped and physical clamped-hazard PDMP marginals with the
  characteristic density measure;
- `Renewal.AgePDEBackwardDominating`: the same arbitrary-horizon
  PDMP--density identification for any supplied nonnegative uniformization
  bound on the feedback multiplier, proving that the clock bound is an
  implementation parameter rather than part of the renewal law;
- `Renewal.AgePDECouplingMarginal`: exact one-step, finite-prefix, complete
  candidate-path, and physical-time coordinate projections of the
  common/excess coupling; identification of its larger clock with an ordinary
  doubled-bound scalar clock; and literal terminal-time coupling of two
  nonlinear characteristic-density measures;
- `Renewal.AgePDEStationaryProcess`: the bounded scalar real-time trajectory
  initialized from the balanced renewal law, its probability-path-law
  construction, and exact equality of every nonnegative-time marginal with
  the same renewal measure;
- `Renewal.AgePDEMarginalDynkin`: Fubini transfer of the expected scalar
  Dynkin identity to the fixed-time marginal measures and the resulting full
  measure-valued weak generator equation;
- `Renewal.AgePDEProcessIdentification`: specialization of that marginal
  equation to the feedback of the constructed nonlinear mild solution,
  proving equality of the PDMP and density weak equations (but not yet
  equality of their measures);
- `Renewal.RightContinuousPath`: measurable right-continuous paths valued in
  any pseudo-metric Borel space, plus the corresponding construction for any
  pseudo-metrizable Borel topology (including weak probability-measure
  topologies),
  countable upper-lattice approximation of arbitrary times, measurable joint
  path evaluation, measurable evaluation at random times, and a measurable
  future-path shift;
- `Renewal.FinitePDMPRealTime`: the marked real-time finite-PDMP age vector is
  right-continuous at every real time and has a finite left limit at every
  positive time on every regular record. Regularity is also given an
  equivalent countable formulation, its trajectory event is proved
  measurable, and globally measurable right-continuous and càdlàg versions
  are constructed by changing the path only off that almost-sure event;
- `Renewal.EmpiricalAgeMeasurePath`: the finite empirical-measure map is
  continuous in Mathlib's weak topology and independently measurable for its
  Giry sigma algebra. It sends the measurable right-continuous age-vector
  version to a measurable right-continuous weak empirical-measure path.
  The resulting path law is a probability measure, agrees almost surely with
  the actual physical-time empirical trajectory, and every fixed-time
  marginal is identified exactly with the empirical age marginal of the
  constructed bounded finite PDMP. The same construction is packaged on the
  nonnegative-time càdlàg subtype, with a probability path law and exact
  fixed-time marginal pushforwards;
- `Renewal.EmpiricalAgeProkhorov`: quantitative Lévy--Prokhorov coupling
  bounds, unit-speed empirical aging, the `|e|/d` hyperedge-reset estimate,
  consistent-prefix and arbitrary-window weak-metric budgets, shifted clock-
  block union bounds, and uniform exponential short-window estimates for the
  constructed finite PDMP, including speed-`d` and `2 exp (-d R)` forms;
- `Renewal.SkorokhodJ1`: finite-horizon increasing time changes, uniform
  time distortion, time-changed path mismatch, the optimized J₁ extended
  discrepancy, its identity/symmetry/triangle laws, separation on
  right-continuous paths, the explicit càdlàg subspace with its genuine
  extended metric uniformity, and transfer of Arzelà--Ascoli compact
  continuous families into J₁;
- `Renewal.EmpiricalAgeSkorokhod`: compact-horizon J₁ realization of the
  constructed finite-PDMP empirical age-measure trajectory, including its
  finite-left-limit càdlàg witness;
- `Renewal.AgePDERightContinuous`: deterministic right continuity of every
  strict locally finite scalar interpolation and its almost-sure realization
  under the constructed bounded scalar trajectory law;
- `Renewal.AgePDEStoppingTime`: ambient measurability of finite real stopping
  times, the pulled-back physical-time skeleton filtration, and measurability
  of both the scalar age and the complete shifted future path evaluated at
  every such stopping time;
- `Renewal.AgePDEGlobalContraction`: expected nonlinear generator contraction
  derived from primitive hazard, feedback, reset-excess, and coupling
  hypotheses; the integral Dynkin-to-exponential decay theorem for the
  actually constructed real-time coupling; and passage from all concrete
  initial couplings to the Wasserstein infimum without assuming optimizer
  attainment;
- `Renewal.AgePDECouplingProcess`: the homogeneous common/excess candidate
  contraction is iterated and algebraically Poissonized, both for deterministic
  initial states and arbitrary probability-distributed initial couplings; the
  Poissonized powers are not yet identified with the fixed-time real-path law;
- `Renewal.AgePDECouplingDynkin`: exact stopped one-step compensation,
  deterministic truncation sums, random-cutoff stabilization, dominated
  convergence, physical-time Dynkin identity, marginal Fubini identity, and
  interval integrability of the marginal coupling generator;
- `Renewal.IntegralGronwall`: an absolutely-continuous integrating-factor
  proof of exponential decay directly from an interval-integral equation and
  an almost-everywhere measurable drift, without a continuity or pointwise
  derivative assumption;
- `Renewal.BirthDeathPotential`: reversible product weights, detailed balance,
  normalization, logarithmic weight sums, and discrete potential increments;
- `Renewal.HamiltonJacobi`: Poisson entropy nonnegativity and exact vanishing
  criterion, zero action iff every nominal intensity is followed on an
  arbitrary finite controlled path, exact exponential tilt gaps, finite
  primal--dual identities, exact scalar and finite-channel supremum duality
  including zero controls, exact integrated supremum duality over all
  integrable tilts on finite control measures (with explicit zero-intensity
  recovery), Fatou lower semicontinuity for the integrated nonnegative action,
  compactness of every finite nonnegative path-action sublevel, and
  segment/path subsolution lower bounds;
- `Renewal.ProfileObstruction`: exact finite logical obstructions to an
  autonomous cell-mass projection from hidden boundary fluxes or hidden
  within-cell reset averages, plus an explicit two-point probability-law
  witness proving that the cubic profile moment in the Hamiltonian's second
  momentum derivative cannot be represented by the mean on any nondegenerate
  interval;
- `Renewal.Certificates.Interval`: sound exact-rational ball arithmetic and a
  reified Boolean nonpositivity checker.
- `Renewal.Collision`: a finite marked-subset double count and the exact
  elementary-symmetric collision inequality;
- `Renewal.StationaryAge`: constructed stationary density and observed-hazard
  identities, the constant-multiplier scaled-renewal law and exact selection
  identities, plus a finite triangular-array `L²` convergence criterion;
- `Renewal.BirthDeathHitting`: exact finite potential sums and the upward
  and downward detailed-balance backward systems, reflecting endpoint
  equations, and uniqueness of both finite boundary-value problems;
- `Renewal.CompletePreservation`: the exact three-factor error estimate for a
  complete interaction layer and its finite convex-mixture analogue;
- `Renewal.SparsePreservation`: the manuscript's interval-integral error
  estimate, convergence-in-probability transport, survival Lipschitz bound,
  and the uniform-integrability-to-`L¹` upgrade;
- `Renewal.SwitchingExponent`: finite maximum-term logarithmic bounds,
  vanishing-error exponent convergence, and transfer through
  subexponential switching-probability comparison.
- `Renewal.FinitePDMP`: bounded continuous finite-state intensities, measurable
  age flow and resets, normalized state-dependent event-mark and reset kernels,
  exponential waiting/flow kernels, age-only and timed Ionescu--Tulcea infinite
  candidate-chain laws, discrete natural-filtration conditional distributions,
  exact conditional timestamp increments with rate-`Λ` exponential law,
  almost-sure strict increase and non-explosion of the separate dominating
  exponential candidate clock, and deterministic real-time interpolation with
  exact one-sided path limits.
- `Renewal.FinitePDMPClock`: finite-cylinder factorization for transition
  observables of homogeneous Ionescu--Tulcea chains, identification of the
  complete timed-candidate gap process with the independent rate-`Λ`
  exponential product law, identification of timestamps with cumulative gap
  sums, and almost-sure local finiteness of the actual timed trajectory.
- `Renewal.FinitePDMPIntensity`: a marked candidate-record kernel and infinite
  trajectory whose post-state marginal is the existing timed PDMP, the exact
  regular conditional mark law at each pre-reset state, edgewise and total
  conditional-intensity identities, interval-integrated compensator
  identities, the marked exponential product-clock law, and local finiteness
  of every accepted-edge counting process.
- `Renewal.FinitePDMPLocallySingular`: local segment integrability and exact
  time-change survival, normalized hazard-proportional event marks, and a
  concrete uniform integrated-intensity
  criterion which compares every recursive physical gap to an independent
  exponential clock and yields almost-sure non-explosion. These results are
  assembled into `LocallySingularFinitePDMPSemantics`, carrying the complete
  probability law, natural-filtration next-state law, independent integrated
  clocks, nonnegative gaps, and non-explosion in one kernel-checked object.
  Its real-time extension additionally has strictly increasing timestamps,
  almost-sure divergence to infinity, measurable between-jump interpolation,
  and a probability law on real-indexed age paths, assembled in
  `LocallySingularFinitePDMPRealTimeSemantics`.
- `Renewal.FinitePDMPLocallySingularMarginal`: probability of every fixed-time
  marginal and exact identification of the physical-time-zero marginal with
  the prescribed deterministic initial age vector.
- `Renewal.FinitePDMPLocallySingularIntensity`: exact integrated-hazard
  survival and complementary event-time laws for the reset candidate and
  timed transition kernels, together with the corresponding regular
  conditional next-jump survival law given every finite trajectory history.
  Combined with the hazard-proportional event-mark kernel, this gives the
  constructed locally singular trajectory its physical-time conditional
  intensity semantics at each deterministic jump index. The same survival
  law is also summed exactly over the atoms of every adapted natural-valued
  stopping index.
- `Renewal.FinitePDMPLocallySingularCavity`: measurable focal killing on the
  exact cavity skeleton's physical-time interpolation and the end-to-end
  Feynman--Kac product/factorization theorem for the constructed non-explosive
  locally singular cavity law, with the necessary focal-functional
  integrability assumptions stated explicitly.
- `Renewal.FinitePDMPStopping`: countable summation of the finite-history
  stopping atoms and the exact transition-kernel identity at every adapted
  natural-valued stopping index.
- `Renewal.ExponentialMemoryless`: factorization of exponential upper tails
  and the exact conditional residual-lifetime law, both tailwise and as an
  equality of probability measures.
- `Renewal.ExponentialRace`: zero tie probability, exact two-clock winning
  probabilities, independence of the winning time and winning side, its
  labeled extension, and the complete nonempty finite-family superposition
  theorem. For independent positive-rate exponential clocks, Lean proves that
  the minimum is exponential with summed rate, is independent of the
  recursively selected winning coordinate, and that every coordinate has the
  explicit probability `rate i / ∑ j, rate j`. The theorem is also iterated
  under the infinite product law: fresh finite races give the exact iid
  infinite sequence of `(minimum gap, winning coordinate)` records.
- `Renewal.ExponentialRenewalCount`: measurable exact-arrival-count events
  for cumulative iid exponential gaps, almost-sure existence and uniqueness
  of the count at every fixed nonnegative horizon, and the full exact
  Poisson formula. The least-event-index count is constructed as a measurable
  natural-valued random variable, and its complete pushforward measure is
  kernel-checked to be `poissonMeasure (rate * T)`.
- `Renewal.IndependentExponentialRenewalCounts`: coordinatewise lifting of
  the preceding theorem. A finite family of independent exponential-renewal
  clocks is proved to have the exact independent product of Poisson count
  laws at every fixed nonnegative horizon, including exact measurable
  rectangle probabilities.
- `Renewal.FiniteBlockProposalCounts`: composition of the retained
  finite-block trajectory's proved iid exponential gap law with the renewal
  count theorem. The actual physical-time proposal count is therefore a
  measurable random variable with the exact Poisson law of parameter
  `totalBlockProposalRate * T`; Poisson tail and compact-containment
  estimates no longer need this count law as a supplied hypothesis. The
  accumulated gap clock is proved to telescope to the timestamps of the
  complete proposal records, and the renewal count agrees almost surely
  with the canonical physical-time record cutoff. Consequently that actual
  cutoff itself has the same exact Poisson law.
- `Renewal.FinitePDMPCandidateCounts`: the same exact count-law transfer for
  both the timed bounded-uniformization trajectory and its retained marked
  record trajectory. In particular, the proposal count driving the concrete
  real-time empirical-age interpolation has law `Poisson(Λ*T)`. On every
  regular candidate interval, Lean also identifies this measurable renewal
  count pathwise with the canonical last-candidate index used by the
  physical-time interpolation, both before and after retaining the proposal
  marks. The constructed trajectory laws are almost surely regular, so this
  identification holds almost surely and the actual last-candidate cutoff
  itself has the exact `Poisson(Λ*T)` pushforward law in both representations.
- `Renewal.FiniteBlockExponentialSuperposition`: exact specialization of the
  finite exponential-race theorem to one baseline clock per block edge and
  one aggregate residual clock. Lean identifies the resulting gap/category
  law with the actual finite-block proposal PMF and proves the corresponding
  infinite iid restart law.
- `Renewal.FinitePDMPResidualClock`: transport of exponential memorylessness
  through a general measurable candidate-kernel gap observable, including the
  full residual-gap pushforward law.
- `Renewal.FinitePDMPFlowRestart`: exact deterministic-time and physical-time
  restart of the complete post-reset timed candidate kernel, based on a
  reusable conditioning-through-observable-preserving-bind theorem.
- `Renewal.FinitePDMPPhysicalRestart`: history-dependent next-state
  disintegration, atomwise measurable-random-time restart, and countable
  summation over a represented random physical-time cutoff.
- `Renewal.FinitePDMPFuture`: finite-offset semigroup laws for partial and full
  Ionescu--Tulcea continuation kernels, full history/future disintegration,
  and whole-future strong-Markov disintegration at adapted skeleton stopping
  indices.
- `Renewal.FinitePDMPStoppingDependent`: strong-Markov disintegration at an
  adapted natural stopping index for next-state events that may depend
  measurably on the entire stopped history, enabling random-stopped-state
  physical survival formulas.
- `Renewal.FinitePDMPPhysicalCutoff`: measurable finite-history
  approximations to the last physical-time candidate, pathwise stabilization,
  and almost-everywhere cutoff measurability at measurable random times.
- `Renewal.AttractiveCoupling`: antitonicity of product edge rates under
  coordinatewise age order, exact common/excess rate decomposition, and
  order preservation by every finite valid graphical flow/reset schedule.
- `Renewal.AgePDE`: the two explicit initial and reset-born characteristic
  branches of the nonlinear age equation, their exact transport/killing ODEs,
  initial and renewal-boundary traces, nonnegativity, interface matching, and
  explicit mean-field closure functionals.
- `Renewal.StationaryLDP`: the exact collective stationary weights, uniform
  lattice-potential approximation, lattice approximation of open sets,
  compact minimization on closed sets, and the stationary LDP in its
  epsilon/eventual form. The extended logarithm treats zero-probability
  lattice events as minus infinity.

These results establish reusable finite foundations. They do not by themselves
prove the manuscript's infinite/general-state extensions, continuum
controlled-path identity, or continuum HJ certificate. Ledger notes
explicitly identify results proved in finite form.

## Explicit analytic boundary

`Renewal.Interfaces.Analytic` declares reusable class fields for Feynman--Kac
representations, distributional fidelity, age-PDE contraction, embedded-chain
covariance, extremal phases, path-space LDP data, and K=2 interval validation.
The class fields themselves remain hypotheses supplied by an instance. The
cavity and fidelity formulas now have concrete theorems in `Renewal.Cavity`
and `Renewal.Fidelity`; merely compiling the other interfaces still does not
construct their instances or prove the corresponding paper theory.

The repository declares no project-specific global axioms. Unbuilt analytic
infrastructure is represented only by explicit interface parameters; any
downstream theorem using it must expose that dependency in its signature.

The path-LDP interface remains mathematically under-specified: Lean checks the
type `Path → ENNReal` of the action and records goodness and lower/upper bounds
as obligations of type `Prop`, but those fields do not yet encode the topology,
probability laws, speed, open-set lower bound, or closed-set upper bound. It
must not be advertised as a fully statement-checked LDP.

See [ANALYTIC_FEASIBILITY_AUDIT.md](ANALYTIC_FEASIBILITY_AUDIT.md) for an audit
against the pinned mathlib source tree and a prioritized roadmap. The
embedded-chain identity, generic concentration reductions, finite birth--death
asymptotics, finite-dimensional dual certificates, and validation of supplied
interval traces are plausible next targets. Infinite-volume phase theory and
the continuous-age path-space LDP require research-scale infrastructure.

## Computational certificate boundary

`Renewal.Certificates.K2` kernel-checks exact rational endpoints, their order,
and the bracket implication from a `BarrierCertificate`. The repository does
not contain reified outward-rounded interval traces or a verified parser that
constructs the certificate. The ledger therefore records precisely one
`computer_certified` wrapper and documents its external dependency.

The sound interval-expression checker is now present, but the manuscript-named
`V20_computational_certificate.json`, `V21_computational_certificate.json`,
and `V21_lower_certificate_validator.py` are not in the repository. Concrete
end-to-end K=2 validation therefore remains impossible from the currently
available artifacts. The prose reports aggregate validator statistics but does
not contain the 645,322-box subdivision trace, the 80,000 target-boundary
segments, the 500 stored spline/control knots, or the 320,000 upper-action
validation cells. Those missing values cannot be reconstructed soundly from
the printed endpoints.

## Statement changes during Lean 4.30 repair

No theorem proposition was weakened or changed mathematically. Binder names
using the now-reserved token `λ` were alpha-renamed. Definitions involving
real division, real powers, or suprema were marked `noncomputable`; their types
and equations are unchanged. The analytic interface's intended `lowerLaw` and
`upperLaw` fields were separated so Lean parses them as two fields.

For exact cavity survival, no manuscript formula was weakened. The new theorem
makes the manuscript's supplied-law boundary explicit: the cavity probability
law, measurability and nonnegativity of cumulative killing, and the two time
integrability conditions are parameters. The still-unbuilt construction of
that marked cavity law is recorded separately by `ass:wp`.

For uniform fidelity, the manuscript's existential constants are replaced by
the explicit witnesses `fidelityConstant A M` and `fidelityThreshold A`; this
strengthens rather than weakens the conclusion. The formal KS supremum is
restricted to `t >= 0`, exactly as in the manuscript statement.

For the persistent-field dichotomy, the theorem is formalized on an arbitrary
finite probability space. The four `ConditionalCentering` fields are exactly
the mean and cross-orthogonality identities supplied by conditioning on the
persistent phase. The conditional variance hypotheses are used through their
integrated finite-space second-moment consequences. The resulting error bound
is exactly `sqrt (A * B) / d * r ^ lag`; no asymptotic conclusion is assumed.
The later infinite-volume collective-memory classification remains
conditional and is not implied by this finite theorem.

For additive self-consistency, `Renewal.additive_selfconsistent_on_Icc`
derives the contraction directly from the manuscript's derivative bound on a
closed invariant interval. It kernel-checks fixed-point existence, uniqueness,
reciprocal-integral identification, and convergence of every iterate. The
older global-`ContractingWith` theorem remains available as a helper.

For the birth--death lemma, `Renewal.FiniteCTMC` supplies the missing
expectation semantics without an extra axiom. Finite-horizon Markov reward
recursions accumulate the mean exponential holding times before absorption;
their monotone limit satisfies the first-step generator equation. Uniqueness
then identifies this CTMC mean hitting time with the exact upward and downward
potential sums for the concrete collective rates.

For stationary age, `stationaryAgeMeasure` now constructs the age measure from
the survival density and `stationaryAgeMeasure_isProbability` proves it is a
probability measure. The observed-hazard identity is also proved as an
integral against that constructed measure. Mean normalization, the
hazard-density identity, and finite covariance inputs remain explicit; no full
stationary PDMP is claimed.

The complete-preservation development now proves the incident-hyperedge sum
identity, an explicit order-dependent `1/N` normalization rate, the full
`C_m (r_i + r_* + 1/N)` estimate for every `r_i < 1`, convergence in measure,
and the finite mixed-order corollary. Both complete-interaction ledger labels
are therefore unconditional. The sparse-preservation development defines the
actual compact-time suprema and proves uniform integrated-intensity and
survival convergence in measure from local multiplier self-averaging, together
with the `L¹` upgrade under explicit measurability and uniform-integrability
hypotheses. Its ledger label is therefore also unconditional.

The switching-exponent module proves the finite maximum-term/Laplace step and
the subexponential comparison step. It now proves the manuscript's
model-specific finite collective-CTMC switching theorem at the exact floor
phase indices: the three ordered equilibria and strict positivity of both
barriers follow from the spinodal hypotheses, and the two mean hitting-time
logarithms converge to their quasipotential barriers. The paired comparison
theorem transfers these limits to any switching probabilities whose inverse
is comparable up to subexponential factors. It also proves the complete
two-phase large-deviation memory law: the reciprocal total switching
probability has exponent `min Iminus Iplus`, the stationary phase-weight
product has exponent `-|Iminus - Iplus|`, and a positive limiting switching
ratio gives a strictly positive Maxwell-point variance amplitude. The uniform
discrete-potential approximation and the CTMC hitting-time semantics used here
are both kernel-checked; no path-space LDP is assumed.

The concrete two-age birth--death rates are now formalized in
`Renewal.CollectivePotential`. Lean checks the manuscript rate formula, the
exact adjacent birth/death ratio, cancellation of the aging scale, and the
closed reversible weight
`choose d k * r^k * interactionWeight d a m k`. Its logarithm is split into
the binomial entropy, refresh, and smooth interaction contributions, with the
last contribution proved equal to
`(m-1) * ∑_{j<k} log (1 + a*j/d)`. This reduces the outstanding uniform
potential estimate further: the smooth sum now has the kernel-checked uniform
left-Riemann error bound `0 ≤ error ≤ log (1+a)/d` for every `k ≤ d`.
The binomial term now has an exact entropy-plus-factorial-remainders
decomposition, and Mathlib's global Stirling-sequence bounds give explicit
two-sided estimates for every interior lattice point. These estimates are
assembled with the smooth Riemann error in
`normalized_log_weight_error_bounds`, giving a fully explicit comparison of
the normalized log weight with `scaledCollectivePotential`. In addition,
`uniform_log_choose_entropy_error` bounds the binomial error on the full
lattice, including both endpoints, by one explicit logarithmic envelope
independent of `k`. Lean now proves that this envelope divided by `d` tends to
zero, combines it with the interaction bound into
`collectiveApproximationEnvelope`, and proves the manuscript-style eventual
epsilon estimate simultaneously for every `0 ≤ k ≤ d` in
`uniform_normalized_log_weight_convergence`. The lattice-coordinate integral
is now rescaled exactly, `scaledCollectivePotential_eq_quasipotential`
identifies the finite potential with the manuscript's dimensionless `V_r(k/d)`
on the full lattice, and `collectiveQuasipotential_closed` proves the displayed
closed formula when `a ≠ 0`. Thus
`uniform_normalized_log_weight_to_quasipotential` kernel-checks the paper's
uniform weight--potential approximation. `Renewal.StationaryLDP` now proves
the general finite maximum-term logarithmic bounds and the exact normalized
event estimate with leading exponent `-(min_event V - min_all V)`, uniform
weight loss `2ε`, and explicit logarithmic cardinality corrections. The
topological limiting step is now also kernel-checked: compactness supplies
global and closed-event minimizers, canonical floor lattice points eventually
belong to every open neighborhood, and all finite-size errors vanish. The
headline theorem states the resulting closed upper and open lower bounds in
their epsilon/eventual form and handles empty lattice events with
`extendedNormalizedLog`. The stationary-LDP ledger label is therefore
promoted to `proved`; the manuscript proposition itself was not weakened.

The exact nonlinear age Hamiltonian is now kernel-checked as a finite
empirical-generator identity. For every positive particle count, Lean expands
`d⁻¹ exp (-dF) L (exp (dF))` into the empirical transport average and the
reset term with exponential increment `exp (f zeroAge - f age) - 1`.

The stated barrier-transfer theorem is under-specified as written. Mere
convergence of the exponential-comparison coupling event to probability one,
together with the displayed far-tail condition, does not control the
expectation contributed by the coupling's bad event at exponential speed.
An exponentially small bad-event bound or an explicit truncated-expectation
comparison is needed before this label can be proved faithfully.

No concrete interval certificates were integrated: a repository-wide artifact
search found no interval trace or validator beyond the statement ledger and
Lake manifests. The exact-rational checker is ready, but there is no input
artifact to translate.

Nine ledger statements were promoted from `conditional_interface` to
`proved`: the two finite variance criteria, chromatic two-sided tail, Weibull
freezing criterion, extended-intensity whole-system arrest formula, finite
trajectory memory operator, finite QSD switching law, `K=1` rate
identification, and normalized finite-bin profile. Their mathematical source
statements were not weakened; ledger notes record where the checked theorem is
the finite form of a more general analytic presentation.

A further ten ledger statements were promoted in the next finite batch:
stationary age, balancing feasibility, the elementary-symmetric collision
bound, additive self-consistency under an explicit contraction, spectral and
two-sided memory, the lumpable memory split, a metastable residence lower
bound, exact two-phase switching memory, and finite birth--death hitting sums.
No interface field or project-specific axiom is used by these declarations.

Three additional statements were promoted after completing the finite-size
normalization and probability wrappers: dynamic complete-hypergraph
preservation, its mixed-order corollary, and sparse preservation from local
self-averaging.

The exact overlap-reward lemma was also promoted after formalizing reset maps
and coordinate-additive weighted metrics. Lean checks that all coordinates
outside the hyperedge intersection cancel and that the remaining triangle
slacks are nonnegative.

The next finite batch promoted exact disjoint-block specialization, the
universal residual-product transport reward bound, and the normalized
incidence eigenvalue identity. `Renewal.TransportDuality` now supplies the
previously missing general finite strong-duality theorem via
finite-dimensional Sion minimax. It constructs primal and dual optimizers with
equal values and complementary slackness, and proves the complete canonical
residual decomposition together with its generator-drift consequence.
Equality rigidity is also kernel-checked: equality in weak duality implies
full complementary slackness, positive transported entries saturate their
dual constraints, and positive row/column prices force capacity saturation.
The ordered-state no-go theorem, including its monotone- and antitone-hazard
realizations and zero off-diagonal coercivity conclusion, is kernel-checked.

One additional ledger statement, `prop:canonical-transport-decomposition`,
was consequently promoted from `conditional_interface` to `proved`. No source
statement was weakened.

The selection-gain differentiation has also been formalized with the analytic
hypothesis actually needed by dominated differentiation. Theorems
`Renewal.StationaryAge.scaledSurvivalIntegral_hasDerivAt_one` and
`Renewal.StationaryAge.scaledSelectionGain_hasDerivAt_one` prove
\(I'(1)=-\int H e^{-H}\) and
\(g'(1)=\int H e^{-H}/I(1)-1\), respectively, from integrability of
\(H e^{-(1-\delta)H}\) for some \(0<\delta<1\).

The manuscript label `lem:feedback` was deliberately **not** promoted. Its
printed assumption only requires integrability of
\(e^{-H}(1+H)\). In general this does not dominate \(H e^{-cH}\) on any
two-sided neighborhood of \(c=1\), so the dominated-convergence step in the
paper proof is under-specified. A local exponential-integrability margin such
as the one in the checked theorem, or a different one-sided formulation, is
needed. No source statement was silently strengthened in the ledger.

All abstract analytic clauses of `lem:unique-envelope-zero-root` are now
checked without an interface. In `Renewal.HamiltonJacobi`, strict convexity on
the nonnegative half-line, the zero value at the origin, negative derivative
at the origin, and coercivity imply existence and uniqueness of a positive
zero and strict positivity of its derivative. Joint continuity traps nearby
roots between persistent sign brackets and proves continuity of the root map.
The final `C^k` clause is connected to Mathlib's implicit-function theorem:
the selected global root agrees locally with the implicit branch and inherits
its `ContDiff` regularity. The umbrella theorem is
`Renewal.HamiltonJacobi.unique_envelope_zero_root`.

The ledger label is now promoted. The final theorem
`Renewal.HamiltonJacobi.unique_envelope_zero_root_on_Icc` states the required
joint continuity, one-sided derivative, strict-convexity, coercivity, and
relative implicit-function hypotheses directly on the manuscript's compact
interval, and proves every displayed conclusion.

The balanced two-component hyperexponential calculation is also complete in
`Renewal.BalancedHyperexponential`. Lean checks the exact logistic hazard and
derivative, proves existence and uniqueness of the positive solution of
`x * tanh (x / 2) = 1`, proves that this root gives the global maximum of the
clipped derivative-weight profile, derives `0 < theta_hyp < 1/2`, and obtains
both the metric and reset-aware moduli together with the manuscript's
interaction coefficient. This promotes `prop:balanced-hyp-reset` without a
numerical oracle or certificate.

The complete finite algebra behind `prop:explicit-overlap-slack` is now also
kernel-checked. `Renewal.AgePDE` proves the truncated-age triangle-slack lower
bound, the single common-coordinate bound, the fixed sunflower-core bound,
and passage of either pointwise estimate to the residual-product mean.
`Renewal.TransportOptimization.le_meanProductReward_of_le_on_positive_support`
supplies the general finite averaging step.

That manuscript label was not promoted because its displayed conclusion is
false in the explicitly defined degenerate case `P * Q = 0`: the mean reward
is then defined to be zero, while the asserted positive lower bound need not
vanish, and the quantified support-pair premise is vacuous if one support is
empty. The checked theorems add the necessary hypotheses `0 < P` and `0 < Q`.
The paper statement should add these hypotheses (or state the conclusion only
when `P * Q > 0`) before the ledger can honestly mark it `proved`.

The manuscript's `lem:exact-signed-block-generator` is now unconditional.
`Renewal.TransportReward.exact_signed_block_generator` defines the operational
finite common/excess reset generator, proves that a simultaneous edge reset
removes exactly the weighted disagreement carried by that edge, and derives
the displayed decomposition while retaining both one-sided reset increments
with their genuine signs. This promotes one ledger entry from
`conditional_interface` to `proved`.

For the local quadratic Hamilton--Jacobi exit certificate,
`Renewal.HamiltonJacobi.quadratic_exit_hamiltonian_nonpos_of_bounds` now checks
the complete scalar aggregation of the Lyapunov/Taylor estimates: the printed
certificate inequality forces the sum of the bounded linear and exponential
remainder contributions to be nonpositive. The full source label remains
`statement_encoded` because its finite-dimensional matrix-analysis front end
still needs to derive those two bounds from `P`, `J`, `D²b`, and the reaction
vectors, and its first-exit action conclusion must then be connected to the
existing subsolution path certificate.

The infinite-volume foundation now includes an actual probability law for
the countable clock family. `Renewal.FinitePDMP.infiniteEdgeClockLaw` is the
nested infinite product of the successive exponential clocks of every edge.
Its restriction to every finite edge set is proved to be exactly the
corresponding finite product law, the complete edge sequences are mutually
independent, and all individual `(edge, candidate-index)` thresholds are
mutually independent.
For countable edge types,
`Renewal.FinitePDMP.ae_infiniteEdgeClockLaw_all_regular` proves simultaneously
that each edge's candidate timestamps are strictly increasing and locally
finite on every bounded horizon. For countable locally finite hypergraphs,
`Renewal.FinitePDMP.ae_infiniteEdgeClockLaw_incident_locallyFinite` then proves
simultaneous vertex-local finiteness of every finite incident-edge union.
Under globally summable positive edge rates,
`Renewal.FinitePDMP.ae_totalMergedAttractiveStateAt_preserves_order_of_summableRates`
turns the almost surely finite candidate set into a stable chronological
list, inserts every deterministic flow gap and reset, and proves that the
resulting merged lower/upper state remains ordered. Positive cumulative
exponential times are now proved atomless; independence across distinct edges
and strict monotonicity within one edge therefore give simultaneous absence of
all positive-label timestamp ties.
`Renewal.FinitePDMP.ae_infiniteEdgeClockLaw_globalPositiveCandidates_finite_all_horizons`
places finiteness at every real horizon on one probability-one event, and
`Renewal.FinitePDMP.ae_totalMergedAttractiveStateAt_horizon_consistent_all_times`
proves on that same pathwise foundation that reading any nonnegative time from
any larger horizon agrees exactly with the state constructed directly there.
The states are now packaged by
`Renewal.FinitePDMP.totalMergedAttractivePath` as one real-time graphical
path; horizon consistency and attractive order at every nonnegative time
hold simultaneously on a single probability-one event. Establishing
measurability of that totalized path as a random element, and
treating locally finite graphs whose total edge rate is not globally
summable, are the next construction steps.

The phase-uniqueness consequences have also been separated from those
remaining existence problems. `Renewal.InfinitePhaseOrder` proves that an
invariant lower/upper sandwich has a unique invariant phase exactly when its
two extremal phases agree. It also proves the full disagreement-erasure
argument from the local stationary generator balance: after taking a sequence
approaching the supremal disagreement, the manuscript's strict coefficient
gap forces every disagreement probability to vanish, including cancellation
of the common homogeneous coefficient and regular degree.
`Renewal.FiniteBlockCoalescence` proves positivity and the upper-unit bound for
the manuscript's exact finite-block minorization constant. It now also
constructs the finite product law of independent restarted baseline
exponentials and the independent unmatched-event clock, proves that the
successful event has exactly the boxed probability (including the equal-rate
boundary case), and proves deterministically that a common-reset edge-cover
schedule with no unmatched reset coalesces arbitrary initial copies. A general
pushforward coupling inequality then yields the rowwise Dobrushin estimate,
uniqueness of the invariant probability law, and geometric skeleton-time
convergence. The finite-block headline still requires identifying the
pushforward graphical coupling's two marginals with the concrete time-`T`
renewal kernel. The state-dependent thinning part of that bridge is now
constructed rather than assumed. `Renewal.StateDependentThinning` defines the
three-way idle/common/lower-only PMF from an ordered pair of edge rates, proves
nonnegativity and normalization, and proves that its lower and upper
acceptance marginals are exactly `rLower / Λ` and `rUpper / Λ`, including the
complementary rejection masses. It packages these laws as measurable Markov
kernels on ordered nonnegative age pairs and maps every sampled mark to a
state-to-state transition which preserves the order. The model-specific edge
kernel obtains the required rate order directly from a nonincreasing hazard.
`Renewal.AttractiveCandidateSchedule` connects finite sampled mark lists to
the existing graphical schedule and proves exact coalescence whenever no
lower-only mark occurs and the common marks cover the block.
`Renewal.AttractiveCandidateTrajectory` then iterates the genuine
state-dependent edge kernels by Ionescu--Tulcea into a probability trajectory
law for an arbitrary candidate-edge sequence.
`Renewal.AttractiveTimedCandidate` further inserts an exponential waiting
segment and simultaneous deterministic aging before every thinned reset, and
constructs the resulting timed candidate-index trajectory as a probability
law. `Renewal.SingleEdgeThinning` independently constructs the one-copy edge
mark and reset kernels. The coupled reset kernel's entire lower and upper
post-state pushforwards are exactly those one-copy kernels, strengthening the
earlier scalar acceptance identities. `Renewal.SingleTimedEdgeCandidate`
then carries this intertwining through the exponential flow bind and through
the inhomogeneous Ionescu--Tulcea recursion: at every candidate index, both
coordinate marginals of the complete timed attractive trajectory equal the
corresponding independently constructed one-copy trajectory marginal.
What remains for the finite-block headline is to superpose the prescribed
edge sequence into the manuscript's all-edge candidate mechanism, transfer
the equality through the random physical-time cutoff, and identify that
cutoff law with the existing full finite-renewal semigroup.

For the locally finite, globally nonsummable route,
`Renewal.CausalCone.marked` now implements the manuscript's finite-horizon
backward proposal exploration on every finite chronological realization,
recording both discovered vertices and the proposal labels actually needed.
Its vertex projection is exactly the least backward-closed set containing the
focal seed, and every recorded mark comes from the supplied proposal list.
For proposals of cardinality at most `m`, the construction also proves the
sharp deterministic bounds
`|vertices| ≤ |seed| + proposals.length * (m - 1)` and
`|recorded marks| ≤ proposals.length`; these are the finite-realization size
estimates used before the stochastic batch-birth comparison.
This promotes `def:causal-cone` to `proved`.
`Renewal.CausalConeLocality` now proves the missing deterministic meaning of
that exploration: two initial configurations agreeing on the backward vertex
cone, with thinning decisions agreeing only on its recorded proposal labels,
produce exactly the same ages on the focal seed. In particular, replacing
every acceptance decision outside the marked cone by rejection leaves the
observed block unchanged. The remaining locally finite construction is
therefore probabilistic/measurable rather than a locality assumption: prove
almost-sure finiteness of the random cone under the concrete clock law and
package the cone-restricted chronological output as a measurable process.
`Renewal.CausalConeMoments` verifies the exact first- and second-moment
solutions of the manuscript's dominating batch-birth process, their
differential equations, initial values, nonnegativity, and the displayed
exponential bounds after substituting
`q=m-1`, `a=κ b_*`, `γ=qa`, and `s=dq`. The remaining causal-cone work is
probabilistic, but the dominating law is no longer abstract:
`Renewal.BatchBirthLaw` constructs its fixed-time distribution as the sum of
`d` independent shifted-geometric Yule populations, proves the exact mean,
second moment, and variance from Mathlib's geometric probability measure,
and scales it by the batch size `q`. `Renewal.CausalConeDomination` proves
that any pathwise coupling of the graphical cone below this concrete random
variable gives exactly the two manuscript moment estimates, including all
integrability and square-moment transfers. The remaining step is therefore
only to construct that pathwise coupling from the locally finite graphical
clock exploration.

The finite-volume attractive-coupling bridge has now been upgraded from
edgewise thinning to the actual all-edge uniformized process.
`Renewal.GlobalAttractiveThinning` constructs the finite
idle/common/lower-excess mark law and proves that both projected PMFs are
exactly the pre-existing one-copy all-edge uniformized mark PMFs.
`Renewal.GlobalAttractiveKernel` packages this law as a measurable Markov
kernel on ordered nonnegative age pairs, proves pathwise order preservation,
and identifies both post-reset coordinate kernels exactly with
`boundedUniformizedResetKernel`.
`Renewal.GlobalAttractiveCandidate` inserts the shared exponential aging
segment. It proves that clamping the gap at zero changes no law, because the
positive-rate exponential clock is strictly positive almost surely, and
identifies both complete candidate marginals exactly with the original
`boundedUniformizedCandidateKernel`.
Finally, `Renewal.GlobalAttractiveTrajectory` iterates this coupling by
Ionescu--Tulcea and proves exact equality of both coordinate marginals with
the original bounded finite-PDMP trajectory at every candidate index.
`Renewal.GlobalAttractiveTimedProcess` retains the complete timestamp
sequence and proves non-explosion. `Renewal.GenericTimedPhysicalCutoff`
constructs the canonical last-candidate cutoff for an arbitrary timed
physical state, proves its almost-everywhere measurability from strict
timestamps and local finiteness, and interpolates the ordered coupling at
every nonnegative real time.
`Renewal.GlobalAttractiveTimedMarginal` then identifies the full
coordinatewise projected timed path laws, proves that the total negative-gap
clamp changes no exponential-clock law, and proves exact equality of both
fixed-physical-time coordinate marginals with the original bounded
finite-PDMP interpolation law. Thus the all-edge superposition,
candidate-path, and physical-time marginal bridges are complete.
`Renewal.FiniteBlockGraphicalSplit` additionally performs the manuscript's
baseline/common-residual/lower-residual edge-clock decomposition. It proves
nonnegativity, exact reconstruction of the lower-copy edge intensities, the
uniform aggregate residual bound
`H.card * (qPlus - qMinus)`, and deterministic coalescence when the
prescribed baseline cover rings and no residual clock rings. It now also
constructs the normalized split mark law and proves that both its projected
mark PMF and its post-reset state PMF equal the established common/excess
laws. `Renewal.FiniteBlockTimedSplit` lifts this equality through timestamps
and exponential aging: the complete reset kernel, candidate kernel, and
Ionescu--Tulcea candidate-skeleton law of the split presentation equal the
existing all-edge attractive PDMP laws.
`Renewal.FiniteBlockProposalSplit` refines this law into fixed,
state-independent proposal clocks: one baseline clock per edge and one
aggregate residual clock. It proves exact raw-rate normalization, exact
state-independent coarse proposal law, and exact recovery of the split mark
PMF after the state-dependent residual accept/reject decision.
`Renewal.FiniteBlockProposalTimed` lifts that refinement to physical
timestamps and proves equality of its reset kernel, full candidate kernel,
and complete timed candidate-skeleton law with the split and original
all-edge attractive PDMP laws. Its retained refined-mark kernel now also
pushes forward at every pre-reset state to the same fixed coarse
baseline-edge/aggregate-residual proposal law; state independence is a
nested kernel equality, not merely pointwise arithmetic.
`Renewal.FiniteBlockProposalRecords` retains the exponentially flowed
pre-reset state, resulting post-reset state, and refined mark. Forgetting
the metadata recovers the original fixed-proposal timed candidate kernel.
Keeping only the coarse proposal category gives a constant transition
kernel. More strongly, the one-step joint pushforward of the inter-proposal
gap and coarse category is exactly the product of the exponential law and
the fixed proposal PMF. The complete record trajectory is now constructed
and Lean proves that the entire sequence of these gap/category pairs has the
iid infinite-product law. Thus the separate iid gap and category laws, and
their independence from one another across the whole trajectory, are
kernel-checked consequences. Every finite prefix is additionally unzipped
into the exact binary product of its complete exponential-gap vector law
and complete category-vector law, and arbitrary measurable marked
rectangles have their exact product probability. Both baseline-edge and
aggregate-residual singleton masses are evaluated explicitly. In
particular, the event that
the first `K` proposals are a prescribed ordered baseline cover has the
exact product probability
`(qMinus / totalBlockProposalRate)^K`. Consecutive records are now proved
almost surely chronologically consistent with deterministic flow followed
by the retained proposal update. A finite induction proves that the ordered
cover event coalesces the two copies at record `K`; consequently the actual
record trajectory has coalescence probability at least the displayed
product, which is strictly positive when `qMinus > 0`. This completes a
genuine finite-candidate coalescence theorem. The remaining step for the
manuscript's sharper deterministic-time boxed constant is the full
marked-Poisson superposition/restart identification.
`Renewal.FiniteBlockPoissonCounts` now
constructs the independent baseline and aggregate-residual Poisson count
space and proves that its cover/no-residual event has exactly the boxed
minorization probability. It also expands the counted baseline rings into a
concrete graphical schedule and proves that, on the successful count event,
this schedule contains the prescribed cover and coalesces every initial
ordered pair. What remains for the exact boxed event is to construct the
category-specific count law from the retained marked renewal sequence.
`Renewal.ExponentialRace` and
`Renewal.FiniteBlockExponentialSuperposition` now supply the exact
superposition calculation: a nonempty finite family of independent
positive-rate exponential clocks has an exponential minimum with summed
rate, independent of the winner; the winner has its normalized-rate law;
and the baseline-edge/residual specialization is exactly the manuscript's
finite-block proposal PMF. Fresh restarts give the exact iid infinite
gap/category record law. The remaining steps are to construct the measurable
per-clock event times, merge them chronologically, and identify that
concrete Poisson realization with the kernel-identified fixed-proposal timed
process. The candidate-index record law already supplies a simpler
positive-probability ordered-cover event without requiring this sharper
Poisson splitting.
`Renewal.ExponentialRenewalCount` now additionally constructs the measurable
arrival-count random variable of a canonical iid exponential renewal clock
and proves that its entire pushforward law at time `T` is exactly the Poisson
law with parameter `rate * T`. `Renewal.IndependentExponentialRenewalCounts`
lifts this coordinatewise to an exact independent product of Poisson count
laws for every finite family of category clocks. Thus the univariate count
law and the independent fixed-horizon category-count vector are complete.
The remaining sharp-constant bridge is the stationary-increment/window
decomposition needed for the prescribed disjoint cover intervals, together
with chronological merging into the already identified proposal trajectory.
For the already constructed retained proposal trajectory,
`Renewal.FiniteBlockProposalCounts` also proves directly that the actual
number of proposals by physical time `T` has the exact Poisson law with
parameter `totalBlockProposalRate * T`, and now identifies that count almost
surely with the last complete proposal-record index used at physical time
`T`.
`Renewal.FiniteBlockClockSchedule` additionally converts the independent
first-ring samples into an explicit interval-by-interval timestamped
graphical schedule. On the success event Lean proves every flow segment
nonnegative, the residual clock absent through the horizon, and the
resulting schedule coalescing for every initial pair. Its total duration is
exactly `K * delta`, and the clock-to-terminal-state map is now proved
measurable. A specialized certificate constructor shows that the full
minorization theorem follows from one remaining equality: the two
pushforward marginals of this enriched clock construction must equal the
time-`T` finite-PDMP kernel. Thus the remaining identification is
specifically the stochastic superposition/restart marginal-law theorem
placing the measurable restarted-clock output inside the fixed-proposal
trajectory law.

## Audit results

- Existing theorem statements modified in this tranche: none. The marginal
  Dynkin and physical-time coupling bridges are expressed by new declarations;
  no manuscript theorem was weakened and no extra mathematical premise was
  inserted into an existing result.
- Newly kernel-checked modules/declarations include
  `Renewal.ExponentialCompensator`,
  `Renewal.AgePDEMarginalDynkin`, `Renewal.AgePDEProcessIdentification`,
  `Renewal.AgePDECouplingDynkin`, `Renewal.IntegralGronwall`, the marginal weak
  generator equations, the constructed coupling's expected integral Dynkin
  theorem, and its physical-time exponential decay and synchronization
  consequences.
- The latest dependency tranche additionally kernel-checks
  `Renewal.BalancedHyperexponential` and
  `Renewal.balancedHyperexponential_resetAware_interaction_criterion`.
- The current backward-duality tranche adds only new definitions and
  theorems; no pre-existing mathematical theorem statement was weakened or
  modified.
- `Renewal.AgePDEBackward` kernel-checks its Volterra fixed point,
  characteristic generator, path-expectation duality, and fixed-time
  marginal duality theorems.
- `Renewal.AgePDEBackwardDensity` kernel-checks the analytic backward
  representation and the resulting short-horizon equality of PDMP and PDE
  marginal measures.
- `Renewal.AgePDEBackwardGlobal` kernel-checks the exponentially weighted
  Volterra contraction and removes the short-horizon condition from the
  finite-PDMP/PDE marginal representation.
- No newly examined mathematical statement appeared false or
  under-specified. Coordinate-marginal identification is now proved at every
  chosen terminal horizon. The remaining contraction bridge is its coherent
  intermediate-time packaging for a single master-horizon joint process.
- The new all-edge attractive-coupling declarations modify no existing
  theorem statement. They replace the former edge-sequence bridge with an
  exact state-dependent all-edge coupling of the repository's original
  bounded uniformized finite PDMP.
- The generic cutoff, timed path-marginal, physical-time marginal, and
  baseline/residual split declarations are new theorems. No pre-existing
  statement was weakened, and no additional axiom or placeholder assumption
  was introduced.
- No project-owned Lean source contains `sorry`, `admit`, `by?`, `exact?`,
  `unsafe`, or a custom `axiom` declaration.
- `Audit/AxiomAudit.lean` compiles and reports only `propext`,
  `Classical.choice`, and `Quot.sound` for the representative theorems.
- No `sorryAx` remains.
- Statement coverage validation passes for all 215 entries.
- The axiom audit reports no custom analytic axiom and no `sorryAx`.
- Remaining compiler errors: none.
- Remaining compiler warnings under `--wfail`: none.
- Current strict repository build: `Build completed successfully (8633 jobs).`
- Latest path-space checkpoint: the strict build, placeholder scan, all
  215 ledger-record checks, and the full axiom audit pass. The new
  right-continuous finite-PDMP and empirical-measure path results use only
  `propext`, `Classical.choice`, and `Quot.sound`.
- `Renewal.LargeDeviationPrinciple` now gives zero-safe extended-real
  definitions of the closed-set upper bound, open-set lower bound, good rate
  function, and exponential tightness. It proves that a uniform
  `2 exp (-speed * R)` compact-complement estimate implies exponential
  tightness at the exact logarithmic scale.
- `Renewal.AgePathLDP` specializes those definitions to the concrete
  Lévy--Prokhorov-valued càdlàg J1 path space and particle-number speed.
  This is the exact target proposition, not a claim that the still-missing
  continuum probability bounds have been proved.
- The repository still lacks the manuscript's concrete V21 subdivision
  trace, rational enclosures, and validator inputs. The existing interval
  checker is kernel-checked, but no absent certificate artifact was
  reconstructed or fabricated.

## Publication validation notes

- A clean-room rebuild after removing `.lake/build` completed successfully:
  `Build completed successfully (8489 jobs).`
- The bundled Lean 4.30 `leanchecker` completed successfully for
  `Renewal.Balancing`. A replay of the aggregate `Renewal` module was attempted
  twice but did not terminate or emit diagnostics in this Windows environment;
  CI is configured to require the official `lean-action` leanchecker job.
- `nanoda` was not executed locally. CI requires it with
  `nanoda-allow-sorry: false` and will fail rather than silently skip it.
- doc-gen4 is pinned at commit
  `689fdeecf45e08cc048214680d40cfe2491be78b`. Local generation reached its C
  dependencies but cannot complete because this Windows image lacks Visual C
  runtime development headers (`vcruntime.h`). The Pages workflow builds on
  `ubuntu-latest`, where the required C compiler and headers are available.
- Both workflow files parse successfully with PyYAML 6.0.2.

The supplementary source is [Paper/manuscript.tex](Paper/manuscript.tex).
