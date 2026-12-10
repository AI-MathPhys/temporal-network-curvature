import Renewal.AgePDEMarginalDynkin
import Renewal.AgePDEProcessSolution

/-!
# Weak equation for the nonlinear renewal PDMP marginals

The deterministic nonlinear mild solution supplies the time-dependent rate
used to construct the scalar renewal PDMP.  Here we specialize the generic
marginal Dynkin theorem to that rate and prove that its marginals satisfy the
same nonlinear weak generator equation as the analytic density slices.
-/

open Set MeasureTheory

namespace Renewal.AgePDE

noncomputable section

set_option maxHeartbeats 2400000 in
/-- The explicitly constructed scalar PDMP driven by a nonlinear mild
solution satisfies the manuscript's nonlinear age-equation weak generator
identity on the construction horizon. -/
theorem finiteHorizonMildSolutionRealTimeMarginal_weak_generator_identity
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
    (test test' : ℝ → ℝ) (R D : ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test')
    (htestBound : ∀ age, ‖test age‖ ≤ R)
    (htest'Bound : ∀ age, ‖test' age‖ ≤ D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ age, test age
        ∂scalarAgeRealTimeMarginal
          (finiteHorizonMildSolutionRealTimeTrajectoryMeasure hT initial hazard
            hinitial hinitialCompact hhazard B rho H m hrho hhazardBound density
            hsolution) t) =
      (∫ age, test age
        ∂ageDensitySliceMeasure (fun a _time => initial a) 0) +
        ∫ time in (0 : ℝ)..t,
          ∫ age,
            (test' age + feedback hazard density rho m time * hazard age *
              (test 0 - test age))
            ∂scalarAgeRealTimeMarginal
              (finiteHorizonMildSolutionRealTimeTrajectoryMeasure hT initial hazard
                hinitial hinitialCompact hhazard B rho H m hrho hhazardBound density
                hsolution) time := by
  let M := hsolution.choose
  have hM : IsBoundedNonnegativeMeanPath M B := hsolution.choose_spec.1
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  let C := (B / rho) ^ (m - 1)
  let Γ := ageDensitySliceMeasure (fun a _time => initial a) 0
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
  letI : IsProbabilityMeasure Γ :=
    ageDensitySliceMeasure_isProbability _ _ hinitialSlice
  have hraw := scalarAgeRealTimeMarginal_weak_generator_identity
    (meanPathFeedback hT M rho m) (clampedAgeHazard hazard) test test' C H R D t
    (pow_nonneg (div_nonneg hB hrho.le) _) hH ht.1
    (fun time => ⟨meanPathFeedback_nonneg hT m hrho hM time,
      meanPathFeedback_le hT m hrho hM time⟩)
    (clampedAgeHazard_bounds hazard H hhazardBound)
    (continuous_meanPathFeedback hT M rho m).measurable
    (continuous_clampedAgeHazard hazard hhazard).measurable
    htest htest' htestBound htest'Bound Γ
  change (∫ age, test age
      ∂scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) (clampedAgeHazard hazard) C H
          (pow_nonneg (div_nonneg hB hrho.le) _) hH
          (fun time => ⟨meanPathFeedback_nonneg hT m hrho hM time,
            meanPathFeedback_le hT m hrho hM time⟩)
          (clampedAgeHazard_bounds hazard H hhazardBound)
          (continuous_meanPathFeedback hT M rho m).measurable
          (continuous_clampedAgeHazard hazard hhazard).measurable Γ) t) = _
  rw [hraw]
  congr 1
  apply intervalIntegral.integral_congr
  intro time htime
  rw [Set.uIcc_of_le ht.1] at htime
  have htimeT : time ∈ Set.Icc (0 : ℝ) T :=
    ⟨htime.1, htime.2.trans ht.2⟩
  have hmean := hsolution.choose_spec.2.2.2 time htimeT
  have hfeedback :
      feedback hazard density rho m time = meanPathFeedback hT M rho m time := by
    unfold feedback meanPathFeedback
    rw [hmean]
  let Q := scalarAgeRealTimeTrajectoryMeasureFrom
    (meanPathFeedback hT M rho m) (clampedAgeHazard hazard) C H
    (pow_nonneg (div_nonneg hB hrho.le) _) hH
    (fun time => ⟨meanPathFeedback_nonneg hT m hrho hM time,
      meanPathFeedback_le hT m hrho hM time⟩)
    (clampedAgeHazard_bounds hazard H hhazardBound)
    (continuous_meanPathFeedback hT M rho m).measurable
    (continuous_clampedAgeHazard hazard hhazard).measurable Γ
  have hnonneg : ∀ᵐ age ∂scalarAgeRealTimeMarginal Q time, 0 ≤ age := by
    exact ae_scalarAgeRealTimeMarginal_nonneg
      (meanPathFeedback hT M rho m) (clampedAgeHazard hazard) C H
      (pow_nonneg (div_nonneg hB hrho.le) _) hH
      (fun s => ⟨meanPathFeedback_nonneg hT m hrho hM s,
        meanPathFeedback_le hT m hrho hM s⟩)
      (clampedAgeHazard_bounds hazard H hhazardBound)
      (continuous_meanPathFeedback hT M rho m).measurable
      (continuous_clampedAgeHazard hazard hhazard).measurable Γ
      (ae_ageDensitySliceMeasure_nonneg (fun a _time => initial a) 0) time
  apply integral_congr_ae
  filter_upwards [hnonneg] with age hage
  simp [scalarAgeJumpGenerator, clampedAgeHazard, max_eq_left hage, hfeedback,
    mul_assoc]

end

end Renewal.AgePDE
