-- Reusable Mathlib-style foundations
import Curvature.MathlibExt.DiscreteCalculus
import Curvature.MathlibExt.BinomialPMF
import Curvature.MathlibExt.ProductBernoulli
import Curvature.MathlibExt.LogSumExp

-- Paper theorem modules
import Curvature.MultiplicitySpectrum
import Curvature.MultiplicityOrdering
import Curvature.ThresholdCurvature
import Curvature.TwoHopReachability
import Curvature.CertifiedBounds
import Curvature.ObservationContraction
import Curvature.DomainExtensions

/-!
# Temporal Network Curvature — Complete Lean 4 Formalization

Root umbrella module importing:

### Reusable Mathematical Infrastructure (`Curvature.MathlibExt.*`)
* `Curvature.MathlibExt.DiscreteCalculus`: forward/second differences, finite & infinite Abel
  summation by parts, concave-kernel second-difference summability.
* `Curvature.MathlibExt.BinomialPMF`: finite-support Binomial PMF, Pascal recurrence,
  normalization, and Bernoulli power union bound.
* `Curvature.MathlibExt.ProductBernoulli`: exact finite product Bernoulli(`p`) probability space,
  coordinate-support predicates `DependsOn`, marginalization, and disjoint independence.
* `Curvature.MathlibExt.LogSumExp`: normalized log-sum-exp / AM–GM divergence, softmax-variance
  Hessian, global strict supporting-hyperplane inequality, and pointwise exponential sandwich
  (built on `Renewal.Additive`).

### Manuscript Theorems (`Curvature.*`)
* `Curvature.MultiplicitySpectrum` — Lemma `lem:rank_response` & Theorem `thm:spectrum`.
* `Curvature.MultiplicityOrdering` — Theorem `thm:ordering` & Crossing-Spectra Corollary.
* `Curvature.ThresholdCurvature` — Proposition `prop:rhit` & canonical 6-contact reversal.
* `Curvature.TwoHopReachability` — Lemma `lem:first_exposure`, Theorem `thm:twohop`,
  Proposition `prop:factorization`, & 3-node counterexample.
* `Curvature.CertifiedBounds` — Theorem `thm:certified`.
* `Curvature.ObservationContraction` — Theorem `thm:obs_renorm`, heterogeneous Poisson
  counterexample, & cavity-survival variance bound.
* `Curvature.DomainExtensions` — Supplementary Part G (`supp:G1`, `supp:G3`, `supp:G4`, `supp:G5`).
-/
