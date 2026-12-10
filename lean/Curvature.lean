import Curvature.MultiplicitySpectrum
import Curvature.MultiplicityOrdering
import Curvature.ThresholdCurvature
import Curvature.TwoHopReachability
import Curvature.CertifiedBounds
import Curvature.ObservationContraction
import Curvature.DomainExtensions

/-!
# Curvature Principle for Temporal Networks — Complete Lean 4 Formalization

Umbrella import for the mechanically verified theorems, lemmas, propositions, and
corollaries accompanying:

> Aurélien Pélissier, *"A curvature principle governs spreading in temporal networks"* (2026).

Modules:
1. `Curvature.MultiplicitySpectrum` — Lemma `lem:rank_response` & Theorem `thm:spectrum`
   (finite and countably infinite Abel summation-by-parts + integrability scope & oscillatory counterexample)
2. `Curvature.MultiplicityOrdering` — Theorem `thm:ordering` & Crossing-Spectra Corollary
3. `Curvature.ThresholdCurvature` — Proposition `prop:rhit`, single-hit inflation bound, & 6-contact reversal
4. `Curvature.TwoHopReachability` — Lemma `lem:first_exposure`, Theorem `thm:twohop`,
   Proposition `prop:factorization`, & 3-node counterexample
5. `Curvature.CertifiedBounds` — Theorem `thm:certified` (Boole-monotone multi-hop sandwich & reversal)
6. `Curvature.ObservationContraction` — Theorem `thm:obs_renorm` (conditional contraction of log-hazard
   heterogeneity on general probability spaces + static Poisson counterexample + cavity-survival bound)
-/
