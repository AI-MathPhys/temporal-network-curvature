import Renewal.AgePDEProcess
import Renewal.AgePDEMeasureSolution

/-!
# The bounded scalar PDMP associated with a nonlinear age solution

The analytic solution determines a deterministic feedback multiplier.  This
module uses it to construct the corresponding real-time scalar renewal PDMP,
initialized from the full initial age density rather than a deterministic
age.  Identifying all later PDMP marginals with the analytic density is the
remaining martingale-problem uniqueness step.
-/

open Set MeasureTheory

namespace Renewal.AgePDE

open GeneralFinitePDMP

noncomputable section

/-- Real-time scalar renewal process driven by the feedback of a constructed
finite-horizon nonlinear mild solution and initialized from its initial
probability density. -/
noncomputable def finiteHorizonMildSolutionRealTimeTrajectoryMeasure
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
      hinitialCompact hhazard B rho m density) : Measure (ℝ → ℝ) := by
  let M := hsolution.choose
  have hM : IsBoundedNonnegativeMeanPath M B := hsolution.choose_spec.1
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  let C := (B / rho) ^ (m - 1)
  exact scalarAgeRealTimeTrajectoryMeasureFrom
    (meanPathFeedback hT M rho m) (clampedAgeHazard hazard) C H
    (pow_nonneg (div_nonneg hB hrho.le) _) hH
    (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
      meanPathFeedback_le hT m hrho hM t⟩)
    (clampedAgeHazard_bounds hazard H hhazardBound)
    (continuous_meanPathFeedback hT M rho m).measurable
    (continuous_clampedAgeHazard hazard hhazard).measurable
    (ageDensitySliceMeasure (fun a _time => initial a) 0)

theorem finiteHorizonMildSolutionRealTimeTrajectoryMeasure_isProbability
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
      hinitialCompact hhazard B rho m density) :
    IsProbabilityMeasure
      (finiteHorizonMildSolutionRealTimeTrajectoryMeasure hT initial hazard
        hinitial hinitialCompact hhazard B rho H m hrho hhazardBound density
        hsolution) := by
  let M := hsolution.choose
  have hM : IsBoundedNonnegativeMeanPath M B := hsolution.choose_spec.1
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  let C := (B / rho) ^ (m - 1)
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
  letI : IsProbabilityMeasure
      (ageDensitySliceMeasure (fun a _time => initial a) 0) :=
    ageDensitySliceMeasure_isProbability _ _ hinitialSlice
  unfold finiteHorizonMildSolutionRealTimeTrajectoryMeasure
  exact scalarAgeRealTimeTrajectoryMeasureFrom_isProbability
    (meanPathFeedback hT M rho m) (clampedAgeHazard hazard) C H
    (pow_nonneg (div_nonneg hB hrho.le) _) hH
    (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
      meanPathFeedback_le hT m hrho hM t⟩)
    (clampedAgeHazard_bounds hazard H hhazardBound)
    (continuous_meanPathFeedback hT M rho m).measurable
    (continuous_clampedAgeHazard hazard hhazard).measurable
    (ageDensitySliceMeasure (fun a _time => initial a) 0)

/-- Every fixed-time marginal of the scalar PDMP associated with a nonlinear
mild solution is supported on the physical age half-line. -/
theorem finiteHorizonMildSolutionRealTimeMarginal_nonneg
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
      hinitialCompact hhazard B rho m density) (t : ℝ) :
    ∀ᵐ age ∂scalarAgeRealTimeMarginal
      (finiteHorizonMildSolutionRealTimeTrajectoryMeasure hT initial hazard
        hinitial hinitialCompact hhazard B rho H m hrho hhazardBound density
        hsolution) t,
      0 ≤ age := by
  let M := hsolution.choose
  have hM : IsBoundedNonnegativeMeanPath M B := hsolution.choose_spec.1
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  let C := (B / rho) ^ (m - 1)
  have hinitialIntegrable : Integrable initial :=
    hinitial.integrable_of_hasCompactSupport hinitialCompact
  have hinitialSlice : IsProbabilityDensitySlice
      (fun a _time ↦ initial a) 0 := by
    refine ⟨hinitialIntegrable.integrableOn, ?_, ?_⟩
    · intro a _ha
      exact hinitialNonneg a
    · calc
        (∫ a in Set.Ici (0 : ℝ), initial a) = ∫ a : ℝ, initial a := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro a ha
          exact hinitialNegative a (lt_of_not_ge fun ha0 ↦ ha ha0)
        _ = 1 := hinitialMass
  let Γ := ageDensitySliceMeasure (fun a _time ↦ initial a) 0
  letI : IsProbabilityMeasure Γ :=
    ageDensitySliceMeasure_isProbability _ _ hinitialSlice
  unfold finiteHorizonMildSolutionRealTimeTrajectoryMeasure
  exact ae_scalarAgeRealTimeMarginal_nonneg
    (meanPathFeedback hT M rho m) (clampedAgeHazard hazard) C H
    (pow_nonneg (div_nonneg hB hrho.le) _) hH
    (fun time ↦ ⟨meanPathFeedback_nonneg hT m hrho hM time,
      meanPathFeedback_le hT m hrho hM time⟩)
    (clampedAgeHazard_bounds hazard H hhazardBound)
    (continuous_meanPathFeedback hT M rho m).measurable
    (continuous_clampedAgeHazard hazard hhazard).measurable Γ
    (ae_ageDensitySliceMeasure_nonneg (fun a _time ↦ initial a) 0) t

/-- The scalar PDMP associated with a nonlinear mild solution has exactly the
analytic initial density as its physical-time-zero marginal. -/
theorem finiteHorizonMildSolutionRealTimeMarginal_zero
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
      hinitialCompact hhazard B rho m density) :
    scalarAgeRealTimeMarginal
      (finiteHorizonMildSolutionRealTimeTrajectoryMeasure hT initial hazard
        hinitial hinitialCompact hhazard B rho H m hrho hhazardBound density
        hsolution) 0 =
      ageDensitySliceMeasure (fun a _time => initial a) 0 := by
  let M := hsolution.choose
  have hM : IsBoundedNonnegativeMeanPath M B := hsolution.choose_spec.1
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  let C := (B / rho) ^ (m - 1)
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
  let Γ := ageDensitySliceMeasure (fun a _time => initial a) 0
  letI : IsProbabilityMeasure Γ :=
    ageDensitySliceMeasure_isProbability _ _ hinitialSlice
  unfold finiteHorizonMildSolutionRealTimeTrajectoryMeasure
  exact scalarAgeRealTimeMarginal_zero
    (meanPathFeedback hT M rho m) (clampedAgeHazard hazard) C H
    (pow_nonneg (div_nonneg hB hrho.le) _) hH
    (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
      meanPathFeedback_le hT m hrho hM t⟩)
    (clampedAgeHazard_bounds hazard H hhazardBound)
    (continuous_meanPathFeedback hT M rho m).measurable
    (continuous_clampedAgeHazard hazard hhazard).measurable Γ

end

end Renewal.AgePDE
