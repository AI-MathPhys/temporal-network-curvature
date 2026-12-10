# Lean 4 Formalization of *"A curvature principle governs spreading in temporal networks"* (`Curvature`)

This document records the complete theorem-by-theorem Lean 4 / Mathlib formalization of **all 10 formal mathematical statements** (theorems, lemmas, propositions, and corollaries) plus **all 4 Supplementary Part G analytical derivations** in *"A curvature principle governs spreading in temporal networks"*.

- **Toolchain:** Lean `4.30.0`, Mathlib `v4.30.0` (commit `c5ea00351c28e24afc9f0f84379aa41082b1188f`)
- **Modules:** `Curvature.lean` + 4 reusable mathematical infrastructure modules under `Curvature/MathlibExt/` (`1,001` lines, `63` declarations) + 7 paper theorem modules under `Curvature/` (`3,399` lines, `148` declarations); total `12` `.lean` files, `4,442` lines, `211` declarations (reusing `Renewal.Additive` inside `Curvature/MathlibExt/LogSumExp.lean`)
- **Proof completeness:** **100% proved** — **0 `sorry`**, **0 `admit`**, **0 custom axioms**, **0 warnings** (`--wfail`)
- **Axiom verification:** Verified by `lake build Curvature --wfail`, `lake env lean Audit/CurvatureAxiomAudit.lean` (`52/52` audited theorems depend strictly on `[propext, Classical.choice, Quot.sound]`), and `python3 scripts/check_lean_placeholders.py` (`174` Lean files scanned).

---

## Complete Manuscript-to-Lean Theorem Ledger

| Manuscript Reference | Mathematical Statement | Lean Module | Key Verified Declarations | Status |
| :--- | :--- | :--- | :--- | :---: |
| **Lemma** (`lem:rank_response`, SI A.2) | Marginal-response representation $e_\Psi^X = \mathbb{E}[\Delta\Psi(R_X - 1)]$ | `Curvature/MultiplicitySpectrum.lean` | `FiniteContactEnsemble.marginal_response_representation` | Proved |
| **Theorem 1** (`thm:spectrum`, Eq. (2), SI A.3) | Exact summation-by-parts multiplicity-spectrum identity (finite & countably infinite), automatic summability for nonnegative concave kernels, and bounded oscillatory counterexample $\Psi(c)=\mathbf{1}_{c\text{ odd}}$ | `Curvature/MultiplicitySpectrum.lean` | `FiniteContactEnsemble.multiplicity_spectrum_representation`, `multiplicity_spectrum_difference`, `CountableContactEnsemble.multiplicity_spectrum_representation_countable`, `nonneg_concave_second_diff_summable`, `oscillatoryKernel_abs_secondDiff`, `two_mul_sum_posExcess` | Proved |
| **Theorem 2** (`thm:ordering`, SI A.4) | Necessary-and-sufficient first-order stochastic dominance $L_X \ge L_Y \iff e_\Psi^X \le e_\Psi^Y$ across all concave kernels, via capacity-clipping $\Psi_K(c)=\min(c,K)$ ($\eta_{\Psi_K}^X = 1 - L_X(K)$) | `Curvature/MultiplicityOrdering.lean` | `capacity_clipping_efficiency`, `multiplicity_ordering_iff`, `multiplicity_ordering_efficiency_iff`, `equal_spectra_equal_response` | Proved |
| **Corollary** (Crossing spectra, SI A.4) | Crossing rank-tail spectra admit finite-capacity concave kernels yielding strict opposite efficiency orderings | `Curvature/MultiplicityOrdering.lean` | `crossing_spectra_opposite_orderings` | Proved |
| **Proposition** (`prop:rhit`, SI A.5) | Single-hit curvature & bounds; general $r$-hit Binomial curvature $\Delta^2\Psi_r(c;p) = p^2[\mathbb{P}(B_c=r-2)-\mathbb{P}(B_c=r-1)]$, sign change at $p(c+1)=r-1$, and canonical 6-contact reversal (`3.00 → 1.75` vs. `0.00 → 1.00`) | `Curvature/ThresholdCurvature.lean` | `single_hit_curvature_neg`, `single_hit_efficiency_bounds`, `rhit_first_diff`, `rhit_curvature_formula`, `rhit_curvature_zero_below_support`, `rhit_curvature_sign_boundary`, `six_contact_reversal_example` | Proved |
| **Lemma** (`lem:first_exposure`, SI C.1) | Exact first-exposure-time conditioned escape $Q_{j\ell}(D) = \mathbb{E}_{\tau_j}[(1-p)^{n_{j\ell}(\tau_j,D)}]$, streaming & simultaneous-batch recurrences, and 3-node counterexample ($0.375$ vs. flawed sweep $0.4375$) | `Curvature/TwoHopReachability.lean` | `TemporalGraph.first_exposure_escape_explicit`, `streaming_twohop_recurrence`, `batch_twohop_recurrence`, `three_node_twohop_counterexample` | Proved |
| **Theorem 3** (`thm:twohop`, SI C.2) | Graph-exact two-hop reachability $P_{\le 2}(\ell;D) = 1 - (1-p)^{c_{i\ell}} \prod_{j\notin\{i,\ell\}} Q_{j\ell}(D)$ on arbitrary finite (possibly cyclic) pairwise temporal graphs | `Curvature/TwoHopReachability.lean` | `TemporalGraph.exact_twohop_reachability` | Proved |
| **Proposition** (`prop:factorization`, SI C.3) | Exact branching–saturation decomposition $\ln(G_1^X/G_1^Y) = \ln(M_X/M_Y) + \ln(K_X/K_Y)$ with $0 \le K_X \le 1$ | `Curvature/TwoHopReachability.lean` | `branching_saturation_decomposition`, `one_sub_pow_le_mul`, `efficiency_K_bounds` | Proved |
| **Theorem 4** (`thm:certified`, SI C.5) | Boole-monotone multi-hop reachability upper bounds $\bar a_\ell, \bar f_\ell$, raw-graph cycle-shortcut equivalence (`OpenWalkIn.exists_simplePath`), canonical `TemporalGraph.toCertifiedStepSpec` instantiation, and unconditional raw-graph certified sandwich $N_2 \le \mathbb{E}[N_{\mathrm{SI}}] \le N_2 + U$ & spreading-reversal guarantee | `Curvature/CertifiedBounds.lean` | `phiUpdate_eq_min`, `phiUpdate_mono`, `boole_independent_update`, `CertifiedStepSpec.prob_reach_le_aBar`, `prob_long_le_fBar`, `TemporalGraph.OpenWalkIn.exists_simplePath`, `TemporalGraph.fullReachEvent_iff_stageReach`, `TemporalGraph.reachLe2Event_iff_simple12`, `TemporalGraph.certified_multihop_sandwich_exact`, `TemporalGraph.certified_spreading_reversal_exact` | Proved |
| **Theorem 5** (`thm:obs_renorm`, SI F.2–F.3) | Shift-invariance, AM–GM nonnegativity & zero characterization, softmax-variance Hessian identity, exact measure-theoretic nested-filtration contraction $0 \le \mathbb{E}[J(\mathbb{E}[z\mid\mathcal F_2])] \le \mathbb{E}[J(\mathbb{E}[z\mid\mathcal F_1])] \le \mathbb{E}[J(z)]$ with strictness, static heterogeneous Poisson counterexample $J(\ln 1, \ln 4)=\ln(5/4)>0$, and cavity-survival variance bound (importing `Renewal.Additive`) | `Curvature/ObservationContraction.lean` | `logHazardGap_shift_invariant`, `logHazardGap_nonneg_and_zero_iff`, `softmax_hessian_quadForm_eq_var`, `logHazardGap_support_ineq`, `conditional_contraction_log_hazard_measure`, `static_poisson_gap_pos`, `cavity_survival_variance_bound` | Proved |
| **SI Part G.1** (`supp:G1`) | Compensated shared-wave multi-pool derivative $\partial P_{\ge 2}/\partial\lambda_c|_0$ and guaranteed finite-horizon sign reversal for $m \ge 3$ | `Curvature/DomainExtensions.lean` | `multipool_shared_wave_deriv_zero`, `multipool_shared_wave_sign_reversal` | Proved |
| **SI Part G.3** (`supp:G3`) | Embedded XOR Markov flip probability $q = 2\varepsilon/(1+2\varepsilon)$ and zero-pair-correlation collective-tail mixture ($2^{m-1}/m > 1$) | `Curvature/DomainExtensions.lean` | `xor_markov_flip_probability`, `zero_pair_correlation_collective_tail` | Proved |
| **SI Part G.4** (`supp:G4`) | Concavity of Bayes risk $g_t(u)$, nonnegativity of value of information $V(t)\ge 0$, and exact Reid–Williamson binary-entropy integral $\int_0^1 \frac{g_t(u)}{t(1-t)}\,dt = h(u)$ | `Curvature/DomainExtensions.lean` | `bayesLoss_concave`, `bayesValue_nonneg`, `binary_entropy_eq_integral_bayesLoss` | Proved |
| **SI Part G.5** (`supp:G5`) | Bernstein-ellipse leftmost excursion bound $W s_{\max}(\rho-1)^2/(4\rho) \le 1$ and $\exp$-modulus bound $\le e$ | `Curvature/DomainExtensions.lean` | `bernstein_ellipse_excursion_le_one` | Proved |

---

## Reproducing the Lean 4 Verification Locally

```bash
cd lean
lake exe cache get
lake build Curvature --wfail
lake env lean Audit/CurvatureAxiomAudit.lean
```

To also verify the companion renewal/cavity-survival library (`Renewal`, 157 modules):

```bash
lake build --wfail
lake env lean Audit/AxiomAudit.lean
```
