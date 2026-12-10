# Lean 4 Formalization — Temporal Network Curvature

Machine-checked Lean **4.30.0** / Mathlib **`v4.30.0`** formalization accompanying:

> ***A curvature principle governs spreading in temporal networks*** — Aurélien Pélissier (2026)

Every formal mathematical statement in the manuscript (**all 10 theorems, lemmas, propositions, and corollaries**) together with **all 4 Supplementary Part G analytical derivations** is formalized and proved in the `Curvature` library with **0 `sorry`**, **0 `admit`**, **0 custom axioms**, and **0 warnings** (`lake build Curvature --wfail`).

---

## Quick Verification

Install [Elan](https://github.com/leanprover/elan), then run from this directory (`lean/`):

```bash
# 1. Fetch prebuilt Mathlib v4.30.0 oleans (fast, avoids compiling Mathlib from source)
lake exe cache get

# 2. Build the entire Curvature library with warnings treated as errors
lake build Curvature --wfail

# 3. Verify that all 52 audited theorems depend strictly on Lean's standard logical axioms
#    [propext, Classical.choice, Quot.sound] — zero sorryAx, zero custom axioms
lake env lean Audit/CurvatureAxiomAudit.lean

# 4. Scan all 174 project-owned Lean files (Curvature + Renewal + Audit) for sorry/admit/axiom
python3 scripts/check_lean_placeholders.py
```

---

## Architecture: Reusable Mathlib Infrastructure vs. Paper Theorems

To keep proofs modular and reusable, general-purpose mathematical machinery that does not currently live in Mathlib `v4.30.0` is separated into **`Curvature/MathlibExt/`** (`4` files, `1,001` lines, `63` declarations), and the paper's domain theorem files under **`Curvature/`** (`7` files, `3,399` lines, `148` declarations) build cleanly on top of it:

```text
Mathlib v4.30.0 ──┬──► Curvature/MathlibExt/DiscreteCalculus.lean   (180 lines)
                  │       └─► MultiplicitySpectrum ──► MultiplicityOrdering ──┐
                  ├──► Curvature/MathlibExt/BinomialPMF.lean         (85 lines)├─► ThresholdCurvature
                  │       └──────────────────────────┬────────────────────────┘
                  ├──► Curvature/MathlibExt/ProductBernoulli.lean   (414 lines)
                  │       ├─► TwoHopReachability ────┴─► CertifiedBounds
                  │       └──────────────────────────────► CertifiedBounds
                  ├──► Renewal.Additive ──► Curvature/MathlibExt/LogSumExp.lean (322 lines)
                  │                              └─► ObservationContraction
                  └──► Curvature/DomainExtensions.lean              (573 lines)
```

### Layer 1 — Reusable Mathematical Machinery (`Curvature/MathlibExt/`)

| Module | Lines | What It Provides | Built On By |
| :--- | :---: | :--- | :--- |
| [`MathlibExt/DiscreteCalculus.lean`](Curvature/MathlibExt/DiscreteCalculus.lean) | 180 | Forward/second differences (`fwdDiff`, `secondDiff`), positive excess `(c - m)_+`, discrete telescoping, finite & `tsum` Abel summation by parts (`pointwise_abel_finset`, `pointwise_abel_tsum`), automatic summability of second differences for nonnegative discrete-concave functions (`nonneg_concave_second_diff_summable`), and `2 ∑ (c - (m+1))_+ = c(c - 1)`. | `MultiplicitySpectrum`, `MultiplicityOrdering`, `ThresholdCurvature` |
| [`MathlibExt/BinomialPMF.lean`](Curvature/MathlibExt/BinomialPMF.lean) | 85 | Finite-support Binomial PMF (`binomPMF`), support/positivity lemmas, Pascal recurrence (`binomPMF_succ_succ`), normalization (`sum_binomPMF`), and Bernoulli power union bound `1 - (1 - p)^c ≤ p c` (`one_sub_pow_le_mul`). | `ThresholdCurvature`, `TwoHopReachability` |
| [`MathlibExt/ProductBernoulli.lean`](Curvature/MathlibExt/ProductBernoulli.lean) | 414 | Exact finite product Bernoulli(`p`) probability space over `{0, 1}^m` (`bernFactor`, `bernWeight`, `bernProb`), coordinate-support predicates (`DependsOn`), monotonicity & Boole subadditivity (`bernProb_union_le`), marginalization (`bernProb_eq_sum_restricted`), exact coordinate-disjoint independence (`bernProb_disjoint_and`, `bernProb_disjoint_forall`), and cylinder tails (`bernProb_all_false_on`, `bernProb_exists_true_on`). | `TwoHopReachability`, `CertifiedBounds` |
| [`MathlibExt/LogSumExp.lean`](Curvature/MathlibExt/LogSumExp.lean) | 322 | Convex analysis of the normalized log-sum-exp / AM–GM divergence `J(z) = ln((1/k) ∑ exp(z_i)) - (1/k) ∑ z_i`: shift invariance modulo `span(1)`, softmax-variance Hessian identity (`softmax_hessian_quadForm_eq_var`), global strict supporting-hyperplane inequality (`logHazardGap_support_ineq`), AM–GM zero locus (`logHazardGap_nonneg_and_zero_iff`), uniform gradient bound, and pointwise quadratic exponential sandwich (`cavity_survival_pointwise_bound`, importing `Renewal.Additive`). | `ObservationContraction` |

### Layer 2 — Paper Theorem Modules (`Curvature/`)

| Paper Statement | Module | Key Proved Declarations |
| :--- | :--- | :--- |
| **Lemma** (`lem:rank_response`, SI A.2) — Marginal-response identity $e_\Psi^X = \mathbb{E}[\Delta\Psi(R_X-1)]$ | [`MultiplicitySpectrum.lean`](Curvature/MultiplicitySpectrum.lean) | `FiniteContactEnsemble.marginal_response_representation` |
| **Theorem 1** (`thm:spectrum`, Eq. 2, SI A.3) — Exact summation-by-parts multiplicity-spectrum law (finite & countably infinite) + bounded oscillatory counterexample | [`MultiplicitySpectrum.lean`](Curvature/MultiplicitySpectrum.lean) | `multiplicity_spectrum_representation`, `multiplicity_spectrum_difference`, `CountableContactEnsemble.multiplicity_spectrum_representation_countable`, `oscillatoryKernel_abs_secondDiff` |
| **Theorem 2** (`thm:ordering`, SI A.4) & **Crossing-Spectra Corollary** — First-order stochastic dominance $L_X \ge L_Y \iff e_\Psi^X \le e_\Psi^Y$ for all concave kernels via capacity clipping $\Psi_K(c)=\min(c,K)$ | [`MultiplicityOrdering.lean`](Curvature/MultiplicityOrdering.lean) | `capacity_clipping_efficiency`, `multiplicity_ordering_iff`, `multiplicity_ordering_efficiency_iff`, `crossing_spectra_opposite_orderings`, `equal_spectra_equal_response` |
| **Proposition** (`prop:rhit`, SI A.5) — Single-hit concavity & bounds; general $r$-hit Binomial curvature $\Delta^2\Psi_r(c;p)=p^2[\mathbb P(B_c=r-2)-\mathbb P(B_c=r-1)]$, sign change at $p(c+1)=r-1$, and 6-contact reversal | [`ThresholdCurvature.lean`](Curvature/ThresholdCurvature.lean) | `single_hit_curvature_neg`, `single_hit_efficiency_bounds`, `rhit_first_diff`, `rhit_curvature_formula`, `rhit_curvature_zero_below_support`, `rhit_curvature_sign_boundary`, `six_contact_reversal_example` |
| **Lemma** (`lem:first_exposure`, SI C.1), **Theorem 3** (`thm:twohop`, SI C.2), & **Proposition** (`prop:factorization`, SI C.3) — First-exposure conditioning, streaming/batch recurrences, 3-node counterexample (`3/8` vs. `7/16`), graph-exact two-hop reachability on arbitrary cyclic graphs, and $\ln(N_2^{\mathrm{shuf}}/N_2^{\mathrm{orig}})=\mathcal S_{\mathrm{cone}}-\mathcal B_{\mathrm{tree}}$ | [`TwoHopReachability.lean`](Curvature/TwoHopReachability.lean) | `TemporalGraph.first_exposure_escape_explicit`, `streaming_twohop_recurrence`, `batch_twohop_recurrence`, `three_node_twohop_counterexample`, `TemporalGraph.exact_twohop_reachability`, `branching_saturation_decomposition` |
| **Theorem 4** (`thm:certified`, SI C.5) — Boole–monotone update $\Phi_p$, inductive multi-hop upper bounds $\bar a_\ell,\bar f_\ell$, raw-graph cycle-shortcut theorem (`OpenWalkIn.exists_simplePath`), canonical `TemporalGraph.toCertifiedStepSpec` instantiation, and unconditional raw-graph certified sandwich $N_2 \le \mathbb E[N_{\mathrm{SI}}] \le N_2 + U$ & spreading-reversal certificate | [`CertifiedBounds.lean`](Curvature/CertifiedBounds.lean) | `phiUpdate_eq_min`, `boole_independent_update`, `CertifiedStepSpec.prob_reach_le_aBar`, `prob_long_le_fBar`, `TemporalGraph.OpenWalkIn.exists_simplePath`, `TemporalGraph.certified_multihop_sandwich_exact`, `TemporalGraph.certified_spreading_reversal_exact` |
| **Theorem 5** (`thm:obs_renorm`, SI F.2–F.3) — Measure-theoretic nested-filtration conditional contraction (`MeasureTheory.condExp`) with strictness, heterogeneous Poisson counterexample $J(\ln 1,\ln 4)=\ln(5/4)>0$, and cavity-survival variance bound | [`ObservationContraction.lean`](Curvature/ObservationContraction.lean) | `condExp_logHazardGap_le`, `conditional_contraction_log_hazard_measure`, `static_poisson_gap_pos`, `cavity_survival_variance_bound` |
| **Supplementary Part G** (`supp:G1`, `G3`, `G4`, `G5`) — Multi-pool shared-wave derivative & finite-horizon sign reversal; XOR Markov flip & zero-pair-correlation collective-tail mixture; Bayes risk concavity & Reid–Williamson binary-entropy integral; Bernstein-ellipse excursion bound | [`DomainExtensions.lean`](Curvature/DomainExtensions.lean) | `multipool_shared_wave_deriv_zero`, `multipool_shared_wave_sign_reversal`, `xor_markov_flip_probability`, `zero_pair_correlation_collective_tail`, `bayesLoss_concave`, `bayesValue_nonneg`, `binary_entropy_eq_integral_bayesLoss`, `bernstein_ellipse_excursion_le_one` |

See [`CURVATURE_FORMALIZATION.md`](CURVATURE_FORMALIZATION.md) for the full claim-by-claim ledger and [`Audit/CurvatureAxiomAudit.lean`](Audit/CurvatureAxiomAudit.lean) for the complete `#print axioms` verification script.

---

## Scope Notes

- All 10 formal theorems, lemmas, propositions, and corollaries in the manuscript are proved end-to-end without `sorry`, custom axioms, or abstract interface assumptions — including full multi-hop SI certified bounds and spreading-reversal guarantees instantiated directly on arbitrary raw cyclic `TemporalGraph` causal walks (`TemporalGraph.certified_multihop_sandwich_exact`, `TemporalGraph.certified_spreading_reversal_exact`).
- In [`DomainExtensions.lean`](Curvature/DomainExtensions.lean) (`supp:G5`), the Bernstein-ellipse leftmost-excursion bound $W s_{\max}(\rho-1)^2/(4\rho)\le 1$ is proved directly; the classical Trefethen Chebyshev-interpolation theorem itself is a cited textbook estimate outside Mathlib `v4.30.0`.
- Purely numerical scaling diagnostics (e.g., the Weibull effective coarsening exponent $\beta_{\mathrm{eff}}=0.659$) and empirical Atlas benchmarks are verified in the Python test and audit suite (`../experiments/theory_benchmarks/`).

---

## Companion Library: `Renewal` (`Renewal.lean`, `Renewal/`)

This `lean/` workspace also bundles the companion **Hazard-Preserving Renewal Dynamics** library (`160` files, `0 sorry`, `0 custom axioms`, pinned to the same Lean `4.30.0` / Mathlib `v4.30.0` toolchain), which formalizes static balancing, cavity survival, additive-vs-multiplicative hazards, thinning semigroups, causal-cone locality, and finite-state PDMP foundations. `Curvature.MathlibExt.LogSumExp` directly imports `Renewal.Additive` (`Renewal.exp_neg_le_one_sub_add_sq_half`) to prove the pointwise cavity-survival bound.

To build and audit both `Curvature` and `Renewal` together:

```bash
lake build --wfail
lake env lean Audit/CurvatureAxiomAudit.lean
lake env lean Audit/AxiomAudit.lean
python3 scripts/check_lean_placeholders.py
```

Detailed companion ledgers for `Renewal` are in [`FORMALIZATION_STATUS.md`](FORMALIZATION_STATUS.md), [`AXIOM_AUDIT.md`](AXIOM_AUDIT.md), [`Artifacts/statement_status.csv`](Artifacts/statement_status.csv), and [`ANALYTIC_FEASIBILITY_AUDIT.md`](ANALYTIC_FEASIBILITY_AUDIT.md).

---

## Directory Layout

```text
lean/
├── Curvature.lean                      # Public umbrella import for this paper
├── Curvature/
│   ├── MathlibExt/                     # Reusable Mathlib-style foundations (4 files, 1,001 lines)
│   │   ├── DiscreteCalculus.lean       #   Forward/second differences & Abel summation by parts
│   │   ├── BinomialPMF.lean            #   Binomial PMF, Pascal recurrence & Bernoulli union bound
│   │   ├── ProductBernoulli.lean       #   Finite product Bernoulli(p) space & disjoint independence
│   │   └── LogSumExp.lean              #   Log-sum-exp convexity, softmax Hessian & exp sandwich
│   ├── MultiplicitySpectrum.lean       # Lemma lem:rank_response & Theorem 1 (thm:spectrum)
│   ├── MultiplicityOrdering.lean       # Theorem 2 (thm:ordering) & Crossing-Spectra Corollary
│   ├── ThresholdCurvature.lean         # Proposition prop:rhit & 6-contact canonical reversal
│   ├── TwoHopReachability.lean         # Lemma lem:first_exposure, Theorem 3 & prop:factorization
│   ├── CertifiedBounds.lean            # Theorem 4 (thm:certified)
│   ├── ObservationContraction.lean     # Theorem 5 (thm:obs_renorm) & cavity-survival variance bound
│   └── DomainExtensions.lean           # Supplementary Part G (G1, G3, G4, G5)
├── Audit/
│   ├── CurvatureAxiomAudit.lean        # #print axioms audit for all 52 Curvature theorems
│   └── AxiomAudit.lean                 # Representative #print axioms audit for Renewal
├── CURVATURE_FORMALIZATION.md          # Claim-by-claim manuscript-to-Lean ledger
├── Renewal.lean & Renewal/             # Companion hazard-preserving renewal dynamics library
├── scripts/check_lean_placeholders.py  # Scans all 174 files for sorry/admit/custom axioms
├── lakefile.lean & lean-toolchain      # Pinned Lean 4.30.0 / Mathlib v4.30.0 configuration
└── README.md                           # This guide
```
