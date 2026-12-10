# Lean 4 Formalization: Temporal Network Curvature (`Curvature`) & Companion Renewal Dynamics (`Renewal`)

[![Lean verification](https://github.com/AI-MathPhys/temporal-network-curvature/actions/workflows/lean.yml/badge.svg)](https://github.com/AI-MathPhys/temporal-network-curvature/actions/workflows/lean.yml)

This directory contains the Lean 4.30.0 / Mathlib `v4.30.0` formalization accompanying
***A curvature principle governs spreading in temporal networks*** (Aurélien Pélissier, 2026).

It consists of two libraries built under the same pinned toolchain:

1. **`Curvature` (`Curvature.lean` + 7 submodules under `Curvature/`, 0 `sorry`, 0 custom axioms)** —
   Complete machine-checked proofs of **all 10 formal theorems, lemmas, propositions, and corollaries**
   in the manuscript plus **all 4 Supplementary Part G analytical derivations**:
   - `Curvature.MultiplicitySpectrum`: marginal-response identity (`lem:rank_response`), finite & countably infinite summation-by-parts multiplicity-spectrum law (`thm:spectrum`), automatic summability for nonnegative concave kernels, and bounded oscillatory counterexample;
   - `Curvature.MultiplicityOrdering`: necessary-and-sufficient first-order stochastic dominance ordering (`thm:ordering`), capacity-clipping identity $\eta_{\Psi_K}^X = 1 - L_X(K)$, and crossing-spectra opposite-ordering corollary;
   - `Curvature.ThresholdCurvature`: single-hit curvature & bounds, general $r$-hit Binomial curvature formula & sign boundary $p(c+1)=r-1$ (`prop:rhit`), and canonical 6-contact single-hit vs. two-hit reversal;
   - `Curvature.TwoHopReachability`: first-exposure-time conditioned escape & streaming/batch recurrences (`lem:first_exposure`), 3-node counterexample ($0.375$ vs. $0.4375$), graph-exact two-hop reachability on arbitrary cyclic temporal graphs (`thm:twohop`), and branching–saturation factorization (`prop:factorization`);
   - `Curvature.CertifiedBounds`: inductive Boole–monotone multi-hop upper bounds $\bar a_\ell, \bar f_\ell$, certified sandwich $N_2 \le \mathbb{E}[N_{\mathrm{SI}}] \le N_2 + U$, and certified spreading-reversal guarantee (`thm:certified`);
   - `Curvature.ObservationContraction`: shift-invariance, AM–GM nonnegativity, softmax-variance Hessian, full measure-theoretic nested-filtration contraction with strictness (`thm:obs_renorm`), static heterogeneous Poisson counterexample $J(\ln 1, \ln 4)=\ln(5/4)>0$, and cavity-survival variance bound (importing `Renewal.Additive`);
   - `Curvature.DomainExtensions`: compensated shared-wave multi-pool derivative & finite-horizon sign reversal (`supp:G1`), XOR Markov flip & zero-pair-correlation collective-tail counterexamples (`supp:G3`), Bayes risk concavity & Reid–Williamson binary-entropy integral (`supp:G4`), and Bernstein-ellipse excursion bound (`supp:G5`).

   See **[`CURVATURE_FORMALIZATION.md`](CURVATURE_FORMALIZATION.md)** for the full theorem-to-Lean ledger and **`Audit/CurvatureAxiomAudit.lean`** for `#print axioms` verification (`lake build Curvature --wfail && lake env lean Audit/CurvatureAxiomAudit.lean`).

2. **`Renewal` (`Renewal.lean` + 157 modules under `Renewal/`)** —
   Companion formalization of hazard-preserving node-level renewal dynamics, static balancing, exact cavity survival, additive-vs-multiplicative hazards, thinning semigroups, causal-cone locality, and finite-state PDMP foundations:
   The current formal development covers the finite/algebraic core: static balancing,
exact cavity survival, uniform survival fidelity, cavity-mean arithmetic, effective-degree inequalities,
additive-limit algebra,
endpoint criteria, selection-map identities, finite hidden-phase covariance,
two-age bistability, finite stationary reward-chain memory, colored
sub-Gaussian concentration, exact finite birth--death potentials,
finite variance criteria, extended-intensity arrest, finite QSD switching,
explicit finite-bin stationary profiles and their continuum convergence,
finite stationary-age identities,
elementary-symmetric collision bounds, two-sided and lumpable memory formulas,
spectral memory decay, complete- and mixed-interaction factor bounds,
sparse-preservation integral/probability estimates, finite birth--death
hitting expectations with operational CTMC semantics, and finite
switching-exponent maximum-term bounds,
the collective stationary large-deviation principle,
finite-dimensional Poisson primal--dual certificates, the environment-blind
iid-renewal and zero-memory theorem, and a sound rational
interval-expression checker. The finite transport layer also proves primal
and dual attainment, general finite strong duality, the complete canonical
decomposition, complementary-slackness rigidity, and the ordered-state
optimal-transport no-go theorem. The bounded finite cavity law is constructed
as a measurable real-indexed path law and instantiates the exact Feynman--Kac
identity. The stochastic large-deviation layer now also contains the exact
Poisson count MGF, optimized entropy-tail bound, finite-window union bound,
and arbitrary-rate threshold theorem used by exponential-tightness
arguments. It also transfers an independent-exponential-prefix Chernoff
bound to the physical timestamps of the actually constructed uniformized
PDMP. The concrete K=2 trace files are not included.
The bounded nonlinear age-PDE layer additionally proves all-time
restart-atlas contraction for the regularized-Weibull and balanced
hyperexponential families under the manuscript's explicit boxed conditions,
including the quoted three-body numerical lower bounds.

The project is pinned to Lean **4.30.0** and mathlib revision
`c5ea00351c28e24afc9f0f84379aa41082b1188f` (mathlib tag `v4.30.0`).

> Before the first push, replace `AI-MathPhys/temporal-network-curvature` in this file. No Git remote
> was available when the publication files were generated.

## Verification status

The statement ledger contains exactly 215 labeled supplement entries:

| Status | Count | Meaning |
|---|---:|---|
| `proved` | 93 | A matching Lean declaration is kernel-checked. |
| `conditional_interface` | 105 | The paper statement depends on explicit analytic infrastructure that is not constructed here. |
| `computer_certified` | 1 | Lean checks the rational bracket implication from an externally supplied certificate object. |
| `statement_encoded` | 16 | The source statement is mapped, but no matching Lean declaration is implemented. |
| `not_started` | 0 | Reserved status; currently unused. |

The certificate classification does **not** mean the external interval trace is
checked by Lean. `Renewal.Certificates.k2_barrier_bracket` proves the implication
from a `BarrierCertificate`; construction of that object remains outside the
kernel trust boundary.

Unbuilt analytic infrastructure is represented only by explicit interface
parameters. The repository declares no project-specific global axioms; any
downstream conditional theorem must expose its assumptions in its signature.

See [FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md), the
[CSV status ledger](Artifacts/statement_status.csv), the
[JSON statement ledger](Artifacts/supplement_statement_ledger.json), and the
[axiom-audit guide](AXIOM_AUDIT.md). The
[analytic feasibility audit](ANALYTIC_FEASIBILITY_AUDIT.md) identifies which
conditional results are plausible near-term extensions and which require
major new probability, PDE, or large-deviation developments.

## Local build and audit

Install [Elan](https://github.com/leanprover/elan). From the repository root:

```bash
lake exe cache get
lake build Curvature --wfail
lake env lean Audit/CurvatureAxiomAudit.lean
lake build --wfail
bash scripts/check_no_placeholders.sh
python3 scripts/check_statement_coverage.py
lake env lean Audit/AxiomAudit.lean
```

On systems without a POSIX shell, run
`python scripts/check_lean_placeholders.py` directly.

A green CI badge establishes that the pinned project builds without warnings,
contains no proof placeholders or project-specific axiom declarations, passes
ledger validation, compiles the axiom audit, and passes the configured Lean
and independent checker jobs. It does not validate the external interval
certificate trace.

## Repository layout

- `Renewal.lean` — public root import.
- `Renewal/` — finite core, explicit analytic interfaces, and certificate
  wrapper.
- `Audit/AxiomAudit.lean` — representative `#print axioms` audit.
- `Artifacts/` — statement-by-statement CSV and JSON mappings.
- `Paper/manuscript.tex` — supplementary mathematical manuscript.
- `scripts/` — placeholder and statement-coverage validation.
- `docbuild/` — pinned nested doc-gen4 project.
- `.github/workflows/` — verification and GitHub Pages workflows.

## Documentation

API documentation is generated with doc-gen4 and deployed by GitHub Actions.
After the repository is public and Pages is enabled, it will be available at
`https://OWNER.github.io/REPOSITORY/`.

To build it locally:

```bash
cd docbuild
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4
lake update renewal-formalization
lake build Renewal:docs
```

## Computational-certificate reproducibility

The checked source [Renewal/Certificates/K2.lean](Renewal/Certificates/K2.lean)
stores exact rational interval endpoints and checks that the interval is
nonempty. The external arithmetic traces and validator needed to construct a
`BarrierCertificate` are not included. Consequently, the current repository
reproduces the rational consistency layer, not the underlying interval
validation. This limitation is recorded in every relevant status entry.

[Renewal/Certificates/Interval.lean](Renewal/Certificates/Interval.lean)
supplies a kernel-proved exact-rational interval evaluator for reified
expressions. It is ready to consume translated certificate expressions, but
the manuscript-named `V20_computational_certificate.json`,
`V21_computational_certificate.json`, and
`V21_lower_certificate_validator.py` are absent, so no end-to-end K=2 claim is
made.

## Citation and licenses

Citation metadata is in [CITATION.cff](CITATION.cff). Preferred citation:

> Aurélien Pélissier (2026), *Fidelity, Selection, and Freezing of Node-Level
> Renewal Dynamics in Higher-Order Temporal Networks*, with the accompanying
> Lean formalization.

The Lean source and repository tooling are licensed under the
[MIT License](LICENSE). The manuscript in `Paper/` is licensed separately
under [CC BY 4.0](Paper/LICENSE).

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Contributions must preserve theorem
statements, the explicit analytic trust boundary, and the zero-placeholder
policy.

## Reservoir publication

This package is configured for Reservoir but has not been submitted. After the
GitHub repository is public:

1. replace all `AI-MathPhys/temporal-network-curvature` placeholders and verify the public source URL;
2. ensure the tagged clean clone passes CI and Pages deployment;
3. create the `v0.1.0` GitHub release;
4. submit the public GitHub package URL through Reservoir;
5. record acceptance in [RELEASE_CHECKLIST.md](RELEASE_CHECKLIST.md).
