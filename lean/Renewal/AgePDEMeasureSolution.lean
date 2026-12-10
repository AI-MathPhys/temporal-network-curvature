import Renewal.AgePDEWeak

/-!
# Measure-valued form of nonlinear age solutions

This module turns the probability-density slices constructed by the
characteristic theory into honest `ProbabilityMeasure` objects.  It also
identifies integration against those measures with the corresponding
Lebesgue density integral, which is the bridge needed for comparison with
the finite-PDMP marginals.
-/

open Set MeasureTheory

namespace Renewal.AgePDE

noncomputable section

/-- Measure carried by the nonnegative half-line with a supplied age
density at physical time `t`. -/
noncomputable def ageDensitySliceMeasure
    (density : ℝ → ℝ → ℝ) (t : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ici (0 : ℝ))).withDensity
    (fun a => ENNReal.ofReal (density a t))

/-- Every density-slice measure is supported on the physical age half-line,
independently of normalization or the values of the supplied density. -/
theorem ae_ageDensitySliceMeasure_nonneg
    (density : ℝ → ℝ → ℝ) (t : ℝ) :
    ∀ᵐ age ∂ageDensitySliceMeasure density t, 0 ≤ age := by
  unfold ageDensitySliceMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_Ici)

/-- A probability-density slice induces a probability measure without any
additional normalization hypothesis. -/
theorem ageDensitySliceMeasure_isProbability
    (density : ℝ → ℝ → ℝ) (t : ℝ)
    (hslice : IsProbabilityDensitySlice density t) :
    IsProbabilityMeasure (ageDensitySliceMeasure density t) := by
  rcases hslice with ⟨hintegrable, hnonneg, hmass⟩
  have hnonnegAE : 0 ≤ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
      fun a => density a t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
    exact hnonneg a ha
  refine ⟨?_⟩
  unfold ageDensitySliceMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ]
  rw [setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hintegrable hnonnegAE]
  rw [hmass]
  norm_num

/-- The density slice bundled in the probability-measure type. -/
noncomputable def ageDensitySliceProbabilityMeasure
    (density : ℝ → ℝ → ℝ) (t : ℝ)
    (hslice : IsProbabilityDensitySlice density t) : ProbabilityMeasure ℝ :=
  ⟨ageDensitySliceMeasure density t,
    ageDensitySliceMeasure_isProbability density t hslice⟩

@[simp] theorem ageDensitySliceProbabilityMeasure_toMeasure
    (density : ℝ → ℝ → ℝ) (t : ℝ)
    (hslice : IsProbabilityDensitySlice density t) :
    (ageDensitySliceProbabilityMeasure density t hslice : Measure ℝ) =
      ageDensitySliceMeasure density t := rfl

/-- Integration against a nonnegative density-slice measure is exactly the
usual restricted Lebesgue integral against that density. -/
theorem integral_ageDensitySliceMeasure
    (density : ℝ → ℝ → ℝ) (t : ℝ)
    (hdensity : AEMeasurable (fun a => density a t)
      (volume.restrict (Set.Ici (0 : ℝ))))
    (hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
      fun a => density a t)
    (test : ℝ → ℝ) :
    (∫ a, test a ∂ageDensitySliceMeasure density t) =
      ∫ a in Set.Ici (0 : ℝ), test a * density a t := by
  unfold ageDensitySliceMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hdensity.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hnonneg] with a ha
  rw [ENNReal.toReal_ofReal ha]
  simp [mul_comm]

/-- The measure associated with a produced nonlinear mild solution is a
probability measure at every physical time in its construction horizon. -/
theorem finiteHorizonMildSolution_ageMeasure_isProbability
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard) (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
      hinitialCompact hhazard B rho m density)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsProbabilityMeasure (ageDensitySliceMeasure density t) := by
  exact ageDensitySliceMeasure_isProbability density t
    (finiteHorizonNonlinearMildSolution_isProbabilityDensitySlice hT initial
      hazard hinitial hinitialCompact hinitialNonneg hinitialNegative
      hinitialMass hhazard B rho H m hrho hhazardBound density hsolution ht)

/-- Measure-valued smooth compact-test weak equation.  This is exactly the
density weak formulation, rewritten as an evolution of probability measures
with the transport derivative and reset generator acting on the test
function. -/
theorem finiteHorizonNonlinearMildSolution_measure_weak_generator_identity
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard) (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
      hinitialCompact hhazard B rho m density)
    (test test' : ℝ → ℝ) (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test')
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ age, test age ∂ageDensitySliceMeasure density t) =
      (∫ age, test age
        ∂ageDensitySliceMeasure (fun a _time => initial a) 0) +
        ∫ time in (0 : ℝ)..t,
          ∫ age,
            (test' age + feedback hazard density rho m time * hazard age *
              (test 0 - test age))
            ∂ageDensitySliceMeasure density time := by
  have hslice (time : ℝ) (htime : time ∈ Set.Icc (0 : ℝ) T) :
      IsProbabilityDensitySlice density time :=
    finiteHorizonNonlinearMildSolution_isProbabilityDensitySlice hT initial
      hazard hinitial hinitialCompact hinitialNonneg hinitialNegative
      hinitialMass hhazard B rho H m hrho hhazardBound density hsolution htime
  have hinitialIntegrable : Integrable initial :=
    hinitial.integrable_of_hasCompactSupport hinitialCompact
  have hinitialSlice : IsProbabilityDensitySlice
      (fun a _time => initial a) 0 := by
    refine ⟨hinitialIntegrable.integrableOn, ?_, ?_⟩
    · intro a _ha
      exact hinitialNonneg a
    · calc
        (∫ a in Set.Ici (0 : ℝ), initial a) = ∫ a : ℝ, initial a := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro a ha
          exact hinitialNegative a (lt_of_not_ge fun ha0 => ha ha0)
        _ = 1 := hinitialMass
  rw [integral_ageDensitySliceMeasure density t
    (hslice t ht).1.aemeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
      exact (hslice t ht).2.1 a ha) test]
  rw [integral_ageDensitySliceMeasure (fun a _time => initial a) 0
    hinitialSlice.1.aemeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
      exact hinitialNonneg a) test]
  have hweak := finiteHorizonNonlinearMildSolution_weak_generator_identity
    hT initial hazard hinitial hinitialCompact hinitialNegative hhazard B rho H
      m hhazardBound density hsolution test test' htest htestCompact
      htest'Continuous htest'Compact ht
  rw [hweak]
  congr 1
  apply intervalIntegral.integral_congr
  intro time htime
  rw [Set.uIcc_of_le ht.1] at htime
  have htimeT : time ∈ Set.Icc (0 : ℝ) T :=
    ⟨htime.1, htime.2.trans ht.2⟩
  change
    (∫ age in Set.Ici (0 : ℝ),
      (test' age + feedback hazard density rho m time * hazard age *
        (test 0 - test age)) * density age time) =
      ∫ age,
        (test' age + feedback hazard density rho m time * hazard age *
          (test 0 - test age))
        ∂ageDensitySliceMeasure density time
  symm
  exact integral_ageDensitySliceMeasure density time
    (hslice time htimeT).1.aemeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
      exact (hslice time htimeT).2.1 a ha) _

end

end Renewal.AgePDE
