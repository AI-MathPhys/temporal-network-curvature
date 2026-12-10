import Renewal.AgePDEWeak
import Renewal.StationaryAge

/-!
# The stationary renewal law solves the nonlinear age equation

This module connects the renewal-law calculation to the nonlinear age PDE.
At the balanced multiplier `1`, the normalized survival density has bare mean
`rho`, hence feedback `1` and boundary flux `rho`.  The survival ODE then gives
the full characteristic transport equation.
-/

open MeasureTheory Filter Set

namespace Renewal.AgePDE

/-- The balanced stationary age density, constant in physical time. -/
noncomputable def stationaryRenewalDensity
    (cumulativeHazard : ℝ → ℝ) (rho : ℝ) (a _t : ℝ) : ℝ :=
  rho * StationaryAge.scaledSurvival cumulativeHazard 1 a

/-- Zero extension of the stationary density, used as initial data in the
integrable characteristic theory. -/
noncomputable def stationaryRenewalInitial
    (cumulativeHazard : ℝ → ℝ) (rho : ℝ) (a : ℝ) : ℝ :=
  if 0 ≤ a then rho * StationaryAge.scaledSurvival cumulativeHazard 1 a else 0

theorem stationaryRenewalInitial_eq
    (cumulativeHazard : ℝ → ℝ) (rho a : ℝ) (ha : 0 ≤ a) :
    stationaryRenewalInitial cumulativeHazard rho a =
      stationaryRenewalDensity cumulativeHazard rho a 0 := by
  simp [stationaryRenewalInitial, stationaryRenewalDensity, ha]

theorem stationaryRenewalInitial_negative
    (cumulativeHazard : ℝ → ℝ) (rho a : ℝ) (ha : a < 0) :
    stationaryRenewalInitial cumulativeHazard rho a = 0 := by
  simp [stationaryRenewalInitial, not_le.mpr ha]

theorem stationaryRenewalInitial_nonneg
    (cumulativeHazard : ℝ → ℝ) (rho : ℝ) (hrho : 0 ≤ rho) (a : ℝ) :
    0 ≤ stationaryRenewalInitial cumulativeHazard rho a := by
  by_cases ha : 0 ≤ a
  · rw [stationaryRenewalInitial, if_pos ha]
    exact mul_nonneg hrho (Real.exp_pos _).le
  · simp [stationaryRenewalInitial, ha]

theorem stationaryRenewalInitial_integrable
    (cumulativeHazard : ℝ → ℝ) (rho : ℝ)
    (hintegrable : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ))) :
    Integrable (stationaryRenewalInitial cumulativeHazard rho) := by
  have hphysical : IntegrableOn
      (fun a => rho * StationaryAge.scaledSurvival cumulativeHazard 1 a)
      (Set.Ici (0 : ℝ)) := hintegrable.const_mul rho
  have hindicator := hphysical.integrable_indicator measurableSet_Ici
  apply hindicator.congr
  filter_upwards with a
  by_cases ha : 0 ≤ a
  · simp [stationaryRenewalInitial, Set.indicator_of_mem, ha]
  · simp [stationaryRenewalInitial, Set.indicator_of_notMem, ha]

theorem integral_stationaryRenewalInitial
    (cumulativeHazard : ℝ → ℝ) (rho : ℝ)
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1) :
    (∫ a : ℝ, stationaryRenewalInitial cumulativeHazard rho a) = 1 := by
  calc
    (∫ a : ℝ, stationaryRenewalInitial cumulativeHazard rho a) =
        ∫ a in Set.Ici (0 : ℝ),
          rho * StationaryAge.scaledSurvival cumulativeHazard 1 a := by
      rw [← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards with a
      by_cases ha : 0 ≤ a
      · simp [stationaryRenewalInitial, Set.indicator_of_mem, ha]
      · simp [stationaryRenewalInitial, Set.indicator_of_notMem, ha]
    _ = rho * (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a) := by
      rw [integral_const_mul]
    _ = 1 := hnormalize

/-- Constant bare-mean path of the balanced stationary law. -/
noncomputable def stationaryMeanPath (T rho : ℝ) : FiniteHorizonMeanPath T :=
  ⟨fun _ => rho, continuous_const⟩

@[simp] theorem extend_stationaryMeanPath
    {T : ℝ} (hT : 0 ≤ T) (rho t : ℝ) :
    extendMeanPath hT (stationaryMeanPath T rho) t = rho := rfl

@[simp] theorem stationaryMeanPath_feedback
    {T : ℝ} (hT : 0 ≤ T) (rho : ℝ) (hrho : rho ≠ 0) (m : ℕ) (t : ℝ) :
    meanPathFeedback hT (stationaryMeanPath T rho) rho m t = 1 := by
  simp [meanPathFeedback, hrho]

@[simp] theorem stationaryMeanPath_flux
    {T : ℝ} (hT : 0 ≤ T) (rho : ℝ) (hrho : rho ≠ 0) (m : ℕ) (t : ℝ) :
    meanPathFlux hT (stationaryMeanPath T rho) rho m t = rho := by
  simp [meanPathFlux, hrho]

theorem stationaryMeanPath_bounded
    {T rho : ℝ} (hrho : 0 ≤ rho) :
    IsBoundedNonnegativeMeanPath (stationaryMeanPath T rho) rho := by
  intro t
  exact ⟨hrho, le_rfl⟩

theorem stationaryRenewalDensity_nonneg
    (cumulativeHazard : ℝ → ℝ) (rho : ℝ) (hrho : 0 ≤ rho)
    (a t : ℝ) :
    0 ≤ stationaryRenewalDensity cumulativeHazard rho a t := by
  exact mul_nonneg hrho (Real.exp_pos _).le

/-- The stationary density is normalized whenever `rho` is the reciprocal
of the survival integral. -/
theorem stationaryRenewalDensity_isProbabilityDensitySlice
    (cumulativeHazard : ℝ → ℝ) (rho t : ℝ) (hrho : 0 ≤ rho)
    (hintegrable : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1) :
    IsProbabilityDensitySlice
      (stationaryRenewalDensity cumulativeHazard rho) t := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [stationaryRenewalDensity] using hintegrable.const_mul rho
  · intro a _ha
    exact stationaryRenewalDensity_nonneg cumulativeHazard rho hrho a t
  · rw [show (fun a => stationaryRenewalDensity cumulativeHazard rho a t) =
        fun a => rho * StationaryAge.scaledSurvival cumulativeHazard 1 a by rfl,
      integral_const_mul]
    exact hnormalize

/-- The hazard mean of the balanced stationary renewal density is exactly
the target hazard `rho`. -/
theorem stationaryRenewalDensity_bareMean
    (cumulativeHazard hazard : ℝ → ℝ) (rho t : ℝ)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a ∈ Set.Ici (0 : ℝ),
      HasDerivAt cumulativeHazard (hazard a) a)
    (hhazard : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop) :
    bareMean hazard (stationaryRenewalDensity cumulativeHazard rho) t = rho := by
  unfold bareMean stationaryRenewalDensity
  rw [show (fun a => hazard a *
        (rho * StationaryAge.scaledSurvival cumulativeHazard 1 a)) =
      fun a => rho *
        (hazard a * StationaryAge.scaledSurvival cumulativeHazard 1 a) by
      funext a
      ring]
  rw [integral_const_mul, integral_Ici_eq_integral_Ioi]
  rw [StationaryAge.integral_hazard_mul_scaledSurvival
    cumulativeHazard hazard 1 one_pos hzero hderiv hhazard htop]
  ring

/-- Static balancing makes the stationary feedback multiplier exactly one. -/
theorem stationaryRenewalDensity_feedback
    (cumulativeHazard hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ) (t : ℝ)
    (hrho : rho ≠ 0)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a ∈ Set.Ici (0 : ℝ),
      HasDerivAt cumulativeHazard (hazard a) a)
    (hhazard : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop) :
    feedback hazard (stationaryRenewalDensity cumulativeHazard rho) rho m t = 1 := by
  unfold feedback
  rw [stationaryRenewalDensity_bareMean cumulativeHazard hazard rho t
    hzero hderiv hhazard htop, div_self hrho]
  exact one_pow _

/-- The nonlinear renewal boundary flux of the stationary density is `rho`. -/
theorem stationaryRenewalDensity_renewalFlux
    (cumulativeHazard hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ) (t : ℝ)
    (hrho : rho ≠ 0)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a ∈ Set.Ici (0 : ℝ),
      HasDerivAt cumulativeHazard (hazard a) a)
    (hhazard : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop) :
    renewalFlux hazard (stationaryRenewalDensity cumulativeHazard rho) rho m t = rho := by
  rw [renewalFlux_eq_feedback_mul_bareMean,
    stationaryRenewalDensity_feedback cumulativeHazard hazard rho m t hrho
      hzero hderiv hhazard htop,
    stationaryRenewalDensity_bareMean cumulativeHazard hazard rho t
      hzero hderiv hhazard htop,
    one_mul]

/-- The balanced stationary renewal law satisfies the closed nonlinear
transport equation along every characteristic. -/
theorem stationaryRenewalDensity_transport
    (cumulativeHazard hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (hrho : rho ≠ 0)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a, HasDerivAt cumulativeHazard (hazard a) a)
    (hhazard : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop) :
    SatisfiesCharacteristicTransport
      (stationaryRenewalDensity cumulativeHazard rho)
      (feedback hazard (stationaryRenewalDensity cumulativeHazard rho) rho m)
      hazard := by
  have hmeanDeriv : ∀ a ∈ Set.Ici (0 : ℝ),
      HasDerivAt cumulativeHazard (hazard a) a := fun a _ => hderiv a
  have hfeedback : ∀ t,
      feedback hazard (stationaryRenewalDensity cumulativeHazard rho) rho m t = 1 :=
    fun t => stationaryRenewalDensity_feedback cumulativeHazard hazard rho m t hrho
      hzero hmeanDeriv hhazard htop
  constructor
  · intro x t hx
    have hs := StationaryAge.scaledSurvival_hasDerivAt
      cumulativeHazard hazard 1 (x + t) (hderiv (x + t))
    have hcomp := hs.comp t ((hasDerivAt_const t x).add (hasDerivAt_id t))
    have hmul := hcomp.const_mul rho
    convert hmul using 1
    all_goals
      simp only [stationaryRenewalDensity, hfeedback]
      ring
  · intro birth age hbirth
    have hs := StationaryAge.scaledSurvival_hasDerivAt
      cumulativeHazard hazard 1 age (hderiv age)
    have hmul := hs.const_mul rho
    convert hmul using 1
    all_goals
      simp only [stationaryRenewalDensity, hfeedback]
      ring

/-- The balanced stationary density is exactly the characteristic density
generated by the constant mean path. -/
theorem stationaryRenewalDensity_eq_densityFromMeanPath
    {T : ℝ} (hT : 0 ≤ T)
    (cumulativeHazard hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a, HasDerivAt cumulativeHazard (hazard a) a)
    (hhazardContinuous : Continuous hazard)
    (hhazard : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop)
    (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    stationaryRenewalDensity cumulativeHazard rho a t =
      densityFromMeanPath hT
        (stationaryRenewalInitial cumulativeHazard rho) hazard
        (stationaryMeanPath T rho) rho m a t := by
  have htransport :
      SatisfiesCharacteristicTransport
        (stationaryRenewalDensity cumulativeHazard rho)
        (meanPathFeedback hT (stationaryMeanPath T rho) rho m) hazard := by
    have hbase := stationaryRenewalDensity_transport cumulativeHazard hazard
      rho m hrho.ne' hzero hderiv hhazard htop
    have hfeedbackEq :
        feedback hazard (stationaryRenewalDensity cumulativeHazard rho) rho m =
          meanPathFeedback hT (stationaryMeanPath T rho) rho m := by
      funext time
      rw [stationaryRenewalDensity_feedback cumulativeHazard hazard rho m time
        hrho.ne' hzero (fun a _ => hderiv a) hhazard htop,
        stationaryMeanPath_feedback hT rho hrho.ne' m time]
    rw [← hfeedbackEq]
    exact hbase
  have hinitial : ∀ x, 0 ≤ x →
      stationaryRenewalDensity cumulativeHazard rho x 0 =
        stationaryRenewalInitial cumulativeHazard rho x := by
    intro x hx
    exact (stationaryRenewalInitial_eq cumulativeHazard rho x hx).symm
  have hboundary : ∀ birth, 0 < birth →
      stationaryRenewalDensity cumulativeHazard rho 0 birth =
        meanPathFlux hT (stationaryMeanPath T rho) rho m birth := by
    intro birth _hbirth
    rw [stationaryMeanPath_flux hT rho hrho.ne' m]
    simp [stationaryRenewalDensity, StationaryAge.scaledSurvival, hzero]
  have heq := characteristicTransport_eq_characteristicDensity
    (stationaryRenewalDensity cumulativeHazard rho)
    (stationaryRenewalInitial cumulativeHazard rho)
    (meanPathFlux hT (stationaryMeanPath T rho) rho m)
    (meanPathFeedback hT (stationaryMeanPath T rho) rho m)
    hazard htransport hinitial hboundary
    (continuous_meanPathFeedback hT (stationaryMeanPath T rho) rho m)
    hhazardContinuous
    a t ha ht
  simpa [densityFromMeanPath] using heq

/-- The constant stationary mean path satisfies the integrable Volterra
equation on every finite horizon. -/
theorem stationaryMeanPath_meanCharacteristicEquation
    {T : ℝ} (hT : 0 ≤ T)
    (cumulativeHazard hazard : ℝ → ℝ) (rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a, HasDerivAt cumulativeHazard (hazard a) a)
    (hhazardContinuous : Continuous hazard)
    (hhazardPositive : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop)
    (hintegrable : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H) :
    IsMeanCharacteristicEquation hT
      (stationaryRenewalInitial cumulativeHazard rho) hazard rho m
      (stationaryMeanPath T rho) := by
  let initial := stationaryRenewalInitial cumulativeHazard rho
  have hinitial : Integrable initial :=
    stationaryRenewalInitial_integrable cumulativeHazard rho hintegrable
  have hinitialNonneg : ∀ x, 0 ≤ initial x :=
    stationaryRenewalInitial_nonneg cumulativeHazard rho hrho.le
  have hinitialNegative : ∀ x, x < 0 → initial x = 0 :=
    stationaryRenewalInitial_negative cumulativeHazard rho
  have hinitialMass : (∫ x : ℝ, initial x) = 1 :=
    integral_stationaryRenewalInitial cumulativeHazard rho hnormalize
  have hM : IsBoundedNonnegativeMeanPath
      (stationaryMeanPath T rho) rho :=
    stationaryMeanPath_bounded hrho.le
  intro time
  change meanCharacteristicUpdate hT initial hazard
      (stationaryMeanPath T rho) rho m time.1 = rho
  rw [← bareMean_densityFromMeanPath_eq_update_of_integrable hT initial hazard
    hinitial hinitialNonneg hinitialNegative hhazardContinuous
    (stationaryMeanPath T rho) rho rho H m hrho hM hhazardBound time.2]
  calc
    bareMean hazard
        (densityFromMeanPath hT initial hazard
          (stationaryMeanPath T rho) rho m) time.1 =
      bareMean hazard (stationaryRenewalDensity cumulativeHazard rho)
        time.1 := by
      unfold bareMean
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
      rw [stationaryRenewalDensity_eq_densityFromMeanPath hT cumulativeHazard
        hazard rho m hrho hzero hderiv hhazardContinuous hhazardPositive htop
        age time.1 hage time.2.1]
    _ = rho := stationaryRenewalDensity_bareMean cumulativeHazard hazard rho
      time.1 hzero (fun a _ => hderiv a) hhazardPositive htop

/-- Complete stationary nonlinear age-PDE semantics: probability
normalization, characteristic transport, initial trace, and renewal boundary. -/
theorem stationaryRenewalDensity_nonlinearSolution
    (cumulativeHazard hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a, HasDerivAt cumulativeHazard (hazard a) a)
    (hhazard : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop)
    (hintegrable : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1) :
    (∀ t, IsProbabilityDensitySlice
      (stationaryRenewalDensity cumulativeHazard rho) t) ∧
    SatisfiesCharacteristicTransport
      (stationaryRenewalDensity cumulativeHazard rho)
      (feedback hazard (stationaryRenewalDensity cumulativeHazard rho) rho m)
      hazard ∧
    (∀ a, 0 ≤ a → stationaryRenewalDensity cumulativeHazard rho a 0 =
      stationaryRenewalDensity cumulativeHazard rho a 0) ∧
    (∀ t, 0 < t → stationaryRenewalDensity cumulativeHazard rho 0 t =
      renewalFlux hazard (stationaryRenewalDensity cumulativeHazard rho) rho m t) := by
  have hmeanDeriv : ∀ a ∈ Set.Ici (0 : ℝ),
      HasDerivAt cumulativeHazard (hazard a) a := fun a _ => hderiv a
  refine ⟨fun t => stationaryRenewalDensity_isProbabilityDensitySlice
      cumulativeHazard rho t hrho.le hintegrable hnormalize,
    stationaryRenewalDensity_transport cumulativeHazard hazard rho m hrho.ne'
      hzero hderiv hhazard htop, fun _ _ => rfl, ?_⟩
  intro t ht
  rw [stationaryRenewalDensity_renewalFlux cumulativeHazard hazard rho m t
    hrho.ne' hzero hmeanDeriv hhazard htop]
  simp [stationaryRenewalDensity, StationaryAge.scaledSurvival, hzero]

end Renewal.AgePDE
