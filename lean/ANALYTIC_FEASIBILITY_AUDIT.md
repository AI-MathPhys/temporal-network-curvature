# Analytic formalization feasibility audit

Date: 2026-07-19

Environment audited: Lean 4.30.0 and mathlib `v4.30.0`, resolved at
`c5ea00351c28e24afc9f0f84379aa41082b1188f`.

## Executive conclusion

The 159 `conditional_interface` entries are not 159 small omissions that can
be discharged by importing existing mathlib theorems. Mathlib supplies a
strong base in measure theory, probability kernels, conditional expectation,
discrete-time trajectories, ODE existence and estimates, concentration, and
asymptotic analysis. It does not supply the paper-specific PDMP, nonlinear
age-transport semigroup, exchangeable infinite-volume phase theory, or
measure-valued path-space large-deviation principle.

There is nevertheless a worthwhile next formalization tranche. The most
realistic targets are:

1. the embedded-chain covariance identity;
2. a reusable dependency-graph concentration lemma and the deterministic
   concentration-to-fidelity reduction;
3. the finite two-age birth--death stationary quasipotential and switching
   exponent;
4. finite-dimensional Hamilton--Jacobi/primal--dual inequalities;
5. a kernel-checked validator for supplied finite-bin interval certificates.

The full continuous-age PDMP, global transport contraction, de Finetti phase
classification, infinite-volume graphical dynamics, and path-space LDP should
be presented as future work unless the project is expanded into a substantial
multi-stage formalization program.

## What mathlib actually provides

| Need | Available foundation | What remains paper-specific |
|---|---|---|
| Discrete Markov trajectories | `Mathlib.Probability.Kernel.IonescuTulcea.Traj` constructs infinite trajectories from kernels and proves integral, conditional-expectation, and conditional-distribution formulas | Define the post-event state, its kernel, stationarity, rewards, and covariance calculation |
| Kernels and conditioning | `Mathlib.Probability.Kernel.*`, disintegration, conditional distributions, and conditional expectation | Measurability and Markov properties of the renewal dynamics |
| Concentration | `Mathlib.Probability.Moments.SubGaussian` includes independent Hoeffding and conditional/Azuma--Hoeffding bounds | The dependency-graph coloring reduction and model defect bounds |
| ODE estimates | `Mathlib.Analysis.ODE.PicardLindelof`, `ExistUnique`, and `Gronwall` | Reset boundaries, measure-valued weak solutions, nonlinear age transport, and the custom contraction metric |
| Tightness/weak convergence | Prokhorov, Portmanteau, Levy--Prokhorov metric, and projective-family constructions | A topology for the model's paths, exponential tightness, and LDP lower/upper bounds |
| Finite asymptotics | finite sums/products, logarithms, convex analysis, and `Mathlib.Analysis.SpecialFunctions.Stirling` | The birth--death invariant law and paper-specific quasipotential calculation |

Official mathlib documentation for the most relevant components:

- [Ionescu--Tulcea trajectories](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Kernel/IonescuTulcea/Traj.html)
- [Sub-Gaussian concentration](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Moments/SubGaussian.html)
- [Grönwall estimates](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/ODE/Gronwall.html)
- [Picard--Lindelöf/ODE existence](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/ODE/ExistUnique.html)
- [Prokhorov compactness](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Prokhorov.html)
- [Stirling asymptotics](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Stirling.html)

An exact-source search of the pinned mathlib tree did not locate a developed
API for Feynman--Kac formulas for PDMPs, PDMP non-explosion/strong Markov
theory, nonlinear age-structured transport equations, Wasserstein distance,
de Finetti's theorem, general large-deviation principles, or Skorokhod path
spaces. This is a source audit, not a claim that such mathematics cannot be
encoded using lower-level mathlib components.

## Feasibility by analytic interface

The effort bands below assume one contributor already comfortable with Lean
and the mathematics. They are order-of-magnitude estimates, not schedules.

| Interface | Verdict | Reason |
|---|---|---|
| `EmbeddedChainCovariance` | **Near-term: high confidence** | The discrete kernel and conditioning infrastructure exists. Replace the abstract fields with a stationary Markov kernel and rewards, then prove the tower-property calculation. |
| `FidelityRateInterface` | **Theorem proved** | `Renewal.uniform_survival_fidelity` proves the uniform supplied-law KS bound from centering, the chromatic sub-Gaussian proxy, nonnegative killing, and the exact cavity identities. `Renewal.cavity_subgaussian_of_dependency_coloring` connects the finite coloring theorem. Constructing the manuscript's path variables remains part of its stated assumptions. |
| `K2IntervalVerification` | **Near/medium-term if data are supplied** | Exact rational checking is easy. End-to-end verification additionally needs a reified certificate format, outward-rounded interval operations, and the actual trace data. |
| `CavityFeynmanKac` | **Identity proved** | `Renewal.exact_cavity_survival_product` proves the independent exponential-clock probability, the Feynman--Kac expectation, and its target/fluctuation factorization for a supplied measurable cavity path law. Constructing the manuscript's marked cavity PDMP remains part of `ass:wp`. |
| `AgePDEContraction` | **Medium/research-scale** | Characteristics may avoid a general PDE library, but reset boundaries, nonlinear measure-valued solutions, a custom transport distance, and global contraction are all new. |
| `ExtremalPhases` | **Research-scale** | It needs an infinite-volume graphical process, monotone coupling, limiting/invariant laws, and phase comparison. |
| `PathLDP` | **Research program** | The paper needs a good LDP for measure-valued càdlàg paths, including exponential tightness and matching bounds; the required general theory was not found in the pinned library. |

## Manuscript-level triage

The interface classes compress many dependent manuscript statements. The
following classification is more useful than treating all 166 entries alike.

### Tier A: realistic next results

- **Embedded-chain residual-memory identity.** Formalize a stationary kernel,
  centered rewards, kernel powers, and covariance; prove the lag identity by
  conditional expectation. This is the cleanest analytic result to promote.
- **Concentration toolkit.** Prove a finite dependency-graph coloring/moment
  lemma, combine it with mathlib's Hoeffding machinery, and separately prove
  the exponential-moment-to-Kolmogorov--Smirnov reduction. Model-specific
  local-chaos inputs may remain explicit while the generic implication is
  genuinely proved.
- **Two-age stationary quasipotential.** Avoid a general LDP library: derive
  exact invariant weights of the finite birth--death chain, take log ratios,
  and use finite-sum/Riemann-sum and Stirling estimates to prove the stationary
  exponent directly.
- **Finite-dimensional Hamilton--Jacobi certificates.** Abstract
  Fenchel/Young or Hamiltonian inequalities and their integral/telescoping
  consequences before constructing the full continuum action.
- **Certificate checker.** If the real interval trace is published, formalize
  its small arithmetic language and verify every step inside Lean.

These are several focused developments, each more likely to take weeks than
hours. They should produce named theorems, not broader interfaces whose fields
merely restate the desired conclusions.

### Tier B: realistic only as a dedicated project

- **Finite-system renewal PDMP construction.** Build the embedded jump chain,
  holding times and age flow, prove non-explosion and path measurability, and
  instantiate the supplied-law cavity theorem now proved in `Renewal.Cavity`.
- **Age equation through characteristics.** Define mild solutions first,
  establish renewal boundary flux and uniqueness, then connect them to a
  carefully stated weak PDE.
- **Global contraction.** Define the actual weighted coupling/transport
  functional and prove its metric and coupling properties; an arbitrary
  `distance` interface field is not a Wasserstein theorem.
- **Finite random-hypergraph transfer.** Configuration-model exploration,
  local weak limits, collision bounds, and stationary transfer require
  extensive probability and combinatorics beyond generic concentration.

Expect months of concentrated work and multiple intermediate modules.

### Tier C: defer unless it is the main research goal

- **de Finetti/directing-measure dynamics.** Exchangeability definitions and a
  representation theorem would be a significant mathlib contribution before
  the paper's nonlinear recursion is addressed.
- **Infinite-volume extremal cavity phases.** The graphical construction,
  attractiveness, boundary limits, invariant laws, and phase coexistence form
  a major interacting-particle-system development.
- **Continuous-age measure-valued path LDP.** This entails path-space topology
  and measurability, exponential tightness, controlled-process or nonlinear-
  generator machinery, and rate-function identification.
- **Continuum instanton/barrier convergence.** Gamma-convergence and
  finite-bin-to-continuum transfer depend on the preceding path LDP and
  variational infrastructure; finite rational endpoints do not establish it.

These are realistic formalization goals in principle, but not realistic
pre-submission cleanup. A full path-LDP route could be a multi-year program.

## What the count of 159 means

The conditional entries are concentrated in long dependency chains. Counts by
manuscript section include 18 in random-hypergraph graphical verification, 15
in spectral/rooted-hypertree analysis, 26 across the three embedded-chain and
residual-memory sections, 17 across directing-measure and finite-volume phase
sections, and 47 from the collective large-deviation section through the
global K=2 bracket. One missing foundational construction can therefore block
many labels at once.

The current status also merges distinct situations. A future ledger revision
should split `conditional_interface` into at least:

- `reduction_ready`: a generic implication can be proved while model inputs
  remain hypotheses;
- `blocked_model_construction`: the PDMP, kernel, or PDE is not constructed;
- `blocked_missing_theory`: substantial general theory such as de Finetti or a
  path-space LDP is absent;
- `external_certificate_required`: correctness depends on unpublished or
  externally generated trace data.

This improves transparency without deleting statements or pretending an
interface field is a proof.

## Recommended roadmap

1. **Improve ledger classification without changing the proved count.** Record
   the actual blocker for every conditional entry.
2. **Promote the embedded-chain identity.** It has the best ratio of relevance
   to missing infrastructure.
3. **Build reusable finite probability lemmas.** Prioritize dependency-graph
   concentration, stationary kernels, birth--death invariant weights, and
   finite-dimensional duality.
4. **Publish real certificate traces or narrow the certificate claim.** A
   wrapper around a hypothetical certificate is not end-to-end certification.
5. **Choose one analytic spine for phase two.** Use finite PDMP plus
   Feynman--Kac if fidelity is the priority, or the age equation through
   characteristics if mean-field selection is the priority.
6. **Defer infinite-volume phases and the full path LDP.** Keep them explicitly
   conditional until their prerequisite libraries are developed.

For immediate publication, retaining the interfaces is acceptable only with
the current explicit trust-boundary language. Tier A would substantially
strengthen a later release; eliminating all 166 conditional entries before
submission is not realistic.

## Implementation update: 2026-07-19

The first finite Tier A foundations have now been implemented:

- `Renewal.EmbeddedChain` proves an explicit finite stationary reward-chain
  operator identity;
- `Renewal.Concentration` proves the finite dependency-coloring sub-Gaussian
  bound with proxy `q * Σ cᵢ` and its exact two-sided Chernoff tail;
- `Renewal.VarianceCriteria` proves both finite overlap and independent
  inverse-participation variance criteria;
- `Renewal.Freezing` proves the Weibull endpoint criterion and the
  extended-intensity whole-system no-event law;
- `Renewal.QSDSwitching` proves geometric survival and reciprocal mean exit
  time for finite quasi-stationary killed kernels;
- `Renewal.FiniteBin` proves the `K=1` algebraic identification and explicit
  normalized finite-bin profile;
- `Renewal.BirthDeathPotential` proves exact finite reversible weights and the
  discrete logarithmic quasipotential identities;
- `Renewal.HamiltonJacobi` proves finite Poisson primal--dual and HJ
  subsolution inequalities;
- `Renewal.Certificates.Interval` provides a sound exact-rational reified
  interval checker.
- `Renewal.Collision` proves the full finite elementary-symmetric collision
  bound by a checked marked-subset double count;
- `Renewal.EmbeddedChain` now also proves finite spectral memory decay, a
  two-sided weighted-inner-product representation, and the lumpable split;
- `Renewal.Memory` proves the exact stationary two-phase switching covariance;
- `Renewal.QSDSwitching` adds the geometric-tail residence-time lower bound;
- `Renewal.Balancing`, `Renewal.Additive`, `Renewal.StationaryAge`, and
  `Renewal.BirthDeathHitting` discharge their corresponding finite or
  supplied-law statements.

The full manuscript-level statements remain classified conservatively where
they additionally require general-state Markov conditioning, uniform lattice
asymptotics/LDP bounds, continuum chain rules, or external certificate data.
