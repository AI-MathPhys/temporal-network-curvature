import Renewal.AgePDEBackwardDominating
import Renewal.AgePDEGlobalAttraction

/-!
# Stationary real-time renewal process

This module realizes the balanced stationary renewal density as the
fixed-time marginal of the bounded scalar real-time PDMP constructed in
`Renewal.AgePDEProcess`.
-/

open Set MeasureTheory Filter

namespace Renewal.AgePDE

noncomputable section

/-- Real-time scalar age-trajectory law started from the balanced renewal
law and driven by its constant feedback multiplier. -/
noncomputable def stationaryRenewalRealTimeTrajectoryMeasure
    (cumulativeHazard hazard : ℝ → ℝ) (rho H : ℝ)
    (hH : 0 ≤ H)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hhazardMeasurable : Measurable hazard) : Measure (ℝ → ℝ) :=
  scalarAgeRealTimeTrajectoryMeasureFrom
    (fun _ => 1) hazard 1 H zero_le_one hH
    (fun _ => ⟨zero_le_one, le_rfl⟩) hhazardBound measurable_const
    hhazardMeasurable (stationaryRenewalMeasure cumulativeHazard rho)

theorem stationaryRenewalRealTimeTrajectoryMeasure_isProbability
    (cumulativeHazard hazard : ℝ → ℝ) (rho H : ℝ)
    (hrho : 0 < rho)
    (hintegrable : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1)
    (hH : 0 ≤ H)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hhazardMeasurable : Measurable hazard) :
    IsProbabilityMeasure
      (stationaryRenewalRealTimeTrajectoryMeasure cumulativeHazard hazard
        rho H hH hhazardBound hhazardMeasurable) := by
  letI : IsProbabilityMeasure
      (stationaryRenewalMeasure cumulativeHazard rho) :=
    stationaryRenewalMeasure_isProbability cumulativeHazard rho hrho
      hintegrable hnormalize
  unfold stationaryRenewalRealTimeTrajectoryMeasure
  exact scalarAgeRealTimeTrajectoryMeasureFrom_isProbability
    (fun _ => 1) hazard 1 H zero_le_one hH
    (fun _ => ⟨zero_le_one, le_rfl⟩) hhazardBound measurable_const
    hhazardMeasurable (stationaryRenewalMeasure cumulativeHazard rho)

set_option maxHeartbeats 3200000 in
/-- The balanced real-time renewal PDMP is stationary: every nonnegative
physical-time marginal is the renewal-law measure. -/
theorem stationaryRenewalRealTimeMarginal
    (cumulativeHazard hazard : ℝ → ℝ) (rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a, HasDerivAt cumulativeHazard (hazard a) a)
    (hhazard : Continuous hazard)
    (hhazardPositive : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop)
    (hintegrable : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1)
    (hH : 0 ≤ H)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (T : ℝ) (hT : 0 ≤ T) :
    scalarAgeRealTimeMarginal
        (stationaryRenewalRealTimeTrajectoryMeasure cumulativeHazard hazard
          rho H hH hhazardBound hhazard.measurable) T =
      stationaryRenewalMeasure cumulativeHazard rho := by
  let initial := stationaryRenewalInitial cumulativeHazard rho
  let M := stationaryMeanPath T rho
  have hinitial : Integrable initial := by
    simpa [initial] using
      stationaryRenewalInitial_integrable cumulativeHazard rho hintegrable
  have hinitialNonneg : ∀ x, 0 ≤ initial x := by
    intro x
    exact stationaryRenewalInitial_nonneg cumulativeHazard rho hrho.le x
  have hinitialNegative : ∀ x, x < 0 → initial x = 0 := by
    intro x hx
    exact stationaryRenewalInitial_negative cumulativeHazard rho x hx
  have hinitialMass : (∫ x : ℝ, initial x) = 1 := by
    simpa [initial] using
      integral_stationaryRenewalInitial cumulativeHazard rho hnormalize
  have hM : IsBoundedNonnegativeMeanPath M rho := by
    simpa [M] using stationaryMeanPath_bounded (T := T) hrho.le
  have hfeedbackEq :
      meanPathFeedback hT M rho m = fun _ => 1 := by
    funext t
    simpa [M] using stationaryMeanPath_feedback hT rho hrho.ne' m t
  have hmultiplierBound : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    rw [hfeedbackEq]
    exact ⟨zero_le_one, le_rfl⟩
  have hfixed :
      IsMeanCharacteristicEquation hT initial hazard rho m M := by
    simpa [initial, M] using
      stationaryMeanPath_meanCharacteristicEquation hT cumulativeHazard
        hazard rho H m hrho hzero hderiv hhazard hhazardPositive htop
        hintegrable hnormalize (fun age _hage => hhazardBound age)
  have hinitialMeasure :
      ageDensitySliceMeasure (fun a _time => initial a) 0 =
        stationaryRenewalMeasure cumulativeHazard rho := by
    calc
      ageDensitySliceMeasure (fun a _time => initial a) 0 =
          ageDensitySliceMeasure
            (stationaryRenewalDensity cumulativeHazard rho) 0 := by
        apply ageDensitySliceMeasure_congr_of_eqOn_Ici
        intro age hage
        exact stationaryRenewalInitial_eq cumulativeHazard rho age hage
      _ = stationaryRenewalMeasure cumulativeHazard rho :=
        ageDensitySliceMeasure_stationaryRenewalDensity cumulativeHazard rho 0
          hrho
  have hpde :=
    scalarAgeRealTimeMarginal_eq_densityFromMeanPath_of_integrable_dominatingBound
      hT initial hazard hinitial hinitialNonneg hinitialNegative hinitialMass
      hhazard M rho rho 1 H m hrho hM zero_le_one hmultiplierBound
      hhazardBound hfixed
  have hdensity :
      ageDensitySliceMeasure
          (densityFromMeanPath hT initial hazard M rho m) T =
        stationaryRenewalMeasure cumulativeHazard rho := by
    calc
      ageDensitySliceMeasure
          (densityFromMeanPath hT initial hazard M rho m) T =
          ageDensitySliceMeasure
            (stationaryRenewalDensity cumulativeHazard rho) T := by
        apply ageDensitySliceMeasure_congr_of_eqOn_Ici
        intro age hage
        symm
        simpa [initial, M] using
          (stationaryRenewalDensity_eq_densityFromMeanPath hT
            cumulativeHazard hazard rho m hrho hzero hderiv hhazard
            hhazardPositive htop age T hage hT)
      _ = stationaryRenewalMeasure cumulativeHazard rho :=
        ageDensitySliceMeasure_stationaryRenewalDensity cumulativeHazard rho T
          hrho
  have hpdeConstant :
      scalarAgeRealTimeMarginal
          (scalarAgeRealTimeTrajectoryMeasureFrom
            (fun _ => 1) hazard 1 H zero_le_one hH
            (fun _ => ⟨zero_le_one, le_rfl⟩) hhazardBound measurable_const
            hhazard.measurable
            (ageDensitySliceMeasure (fun a _time => initial a) 0)) T =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initial hazard M rho m) T := by
    simpa only [hfeedbackEq] using hpde
  have hpdeStationary :
      scalarAgeRealTimeMarginal
          (scalarAgeRealTimeTrajectoryMeasureFrom
            (fun _ => 1) hazard 1 H zero_le_one hH
            (fun _ => ⟨zero_le_one, le_rfl⟩) hhazardBound measurable_const
            hhazard.measurable
            (stationaryRenewalMeasure cumulativeHazard rho)) T =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initial hazard M rho m) T := by
    simpa only [hinitialMeasure] using hpdeConstant
  exact hpdeStationary.trans hdensity

end

end Renewal.AgePDE
