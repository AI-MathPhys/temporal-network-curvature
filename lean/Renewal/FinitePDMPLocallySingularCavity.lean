import Renewal.FinitePDMPLocallySingularIntensity
import Renewal.Cavity

/-! # Locally singular finite-cavity Feynman--Kac identification

The cavity path law in this file is not supplied abstractly: it is the exact
Ionescu--Tulcea law obtained after deleting the focal incident edges and using
the locally singular integrated-clock construction.  The focal killing
functional is evaluated on its measurable physical-time interpolation.
-/

open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory
open Finset Set Filter MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem measurable_cavityKillingRate_locallySingularRealTime
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (i : V) :
    Measurable (fun pair : (ℕ → ((V → ℝ) × ℝ)) × ℝ =>
      Renewal.cavityKillingRate H coefficient hazard
        (fun path s => locallySingularRealTimeAge path s) i pair.1 pair.2) := by
  unfold Renewal.cavityKillingRate Renewal.cavityIncidentFactor
    incidentFactor partnerProduct
  apply Measurable.mul
  · exact (hhazardMeasurable i).comp measurable_snd
  · apply Finset.measurable_fun_sum
    intro edge hedge
    apply Measurable.mul measurable_const
    apply Finset.measurable_fun_prod
    intro u hu
    exact (hhazardMeasurable u).comp (measurable_locallySingularRealTimeAge u)

theorem measurable_cumulativeCavityKilling_locallySingularRealTime
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (i : V) (t : ℝ) :
    Measurable (fun path : ℕ → ((V → ℝ) × ℝ) =>
      Renewal.cumulativeCavityKilling H coefficient hazard
        (fun path s => locallySingularRealTimeAge path s) i path t) := by
  unfold Renewal.cumulativeCavityKilling
  have hstrong : StronglyMeasurable
      (Function.uncurry
        (fun path : ℕ → ((V → ℝ) × ℝ) => fun s =>
          Renewal.cavityKillingRate H coefficient hazard
            (fun path r => locallySingularRealTimeAge path r) i path s)) :=
    (measurable_cavityKillingRate_locallySingularRealTime H coefficient hazard
      hhazardMeasurable i).stronglyMeasurable
  exact (hstrong.integral_prod_right
    (ν := volume.restrict (Set.uIoc 0 t))).measurable

omit [Fintype V] in
/-- Nonnegative coefficients and hazards make the focal cumulative killing
functional nonnegative on every interpolated cavity path. -/
theorem cumulativeCavityKilling_locallySingularRealTime_nonneg
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (i : V)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (path : ℕ → ((V → ℝ) × ℝ)) (t : ℝ) :
    0 ≤ Renewal.cumulativeCavityKilling H coefficient hazard
      (fun path s => locallySingularRealTimeAge path s) i path t := by
  unfold Renewal.cumulativeCavityKilling
  apply integral_nonneg_of_ae
  filter_upwards [] with s
  unfold Renewal.cavityKillingRate Renewal.cavityIncidentFactor
    incidentFactor partnerProduct
  apply mul_nonneg (hhazard i s)
  exact Finset.sum_nonneg fun edge _ =>
    mul_nonneg (hcoefficient edge)
      (Finset.prod_nonneg fun u _ =>
        hhazard u (locallySingularRealTimeAge path s u))

/-- End-to-end Feynman--Kac identification for a finite cavity process with
locally integrable, possibly unbounded hazards.  The two displayed
integrability hypotheses are exactly those needed for the target/fluctuation
factorization; the cavity path law itself is constructed here. -/
theorem locallySingular_cavity_feynmanKac_identification
    (H : Hypergraph V) (i : V)
    [MeasurableSpace (↑(cavityHypergraph H i))]
    [MeasurableSingletonClass (↑(cavityHypergraph H i))]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↑(cavityHypergraph H i))
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow
      (cavityHypergraph H i) coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity (cavityHypergraph H i)
        coefficient hazard age) atTop atTop)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hbound : UniformIntegratedIntensityBound (cavityHypergraph H i)
      coefficient hazard Λ)
    (initial : V → ℝ) (t : ℝ)
    (hTarget : Integrable (hazard i) (volume.restrict (Set.uIoc 0 t)))
    (hFluctuation : ∀ path : ℕ → ((V → ℝ) × ℝ), Integrable
      (fun s => hazard i s *
        (Renewal.cavityIncidentFactor H coefficient hazard
          (fun path r => locallySingularRealTimeAge path r) i path s - 1))
      (volume.restrict (Set.uIoc 0 t))) :
    let μ := locallySingularTrajectoryMeasure (cavityHypergraph H i)
      coefficient hazard fallback hhazardMeasurable hcoefficient hhazard
      hlocal hdiverges initial
    let partnerAge := fun path s => locallySingularRealTimeAge path s
    (μ.prod (expMeasure 1)).real
        (Renewal.cavityNoFocalEvent H coefficient hazard partnerAge i t) =
      ∫ path, Real.exp (-Renewal.cumulativeCavityKilling H coefficient hazard
        partnerAge i path t) ∂μ ∧
    (μ.prod (expMeasure 1)).real
        (Renewal.cavityNoFocalEvent H coefficient hazard partnerAge i t) =
      Renewal.targetHazardSurvival hazard i t *
        ∫ path, Real.exp (-Renewal.cumulativeCavityFluctuation H coefficient
          hazard partnerAge i path t) ∂μ := by
  dsimp only
  let μ := locallySingularTrajectoryMeasure (cavityHypergraph H i)
    coefficient hazard fallback hhazardMeasurable hcoefficient hhazard
    hlocal hdiverges initial
  letI : IsProbabilityMeasure μ :=
    (locally_singular_finite_pdmp_semantics (cavityHypergraph H i)
      coefficient hazard fallback hhazardMeasurable hcoefficient hhazard
      hlocal hdiverges Λ hΛ hbound initial).probability
  exact Renewal.exact_cavity_survival_product μ H coefficient hazard
    (fun path s => locallySingularRealTimeAge path s) i t
    (measurable_cumulativeCavityKilling_locallySingularRealTime H coefficient
      hazard hhazardMeasurable i t)
    (fun path => cumulativeCavityKilling_locallySingularRealTime_nonneg
      H coefficient hazard i hcoefficient hhazard path t)
    hTarget hFluctuation

end Renewal.FinitePDMP
