import Renewal.GeneralFinitePDMP
import Renewal.AgePDEWellPosed
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Stopping

/-!
# A bounded real-time renewal-age process

This file instantiates the general finite-mark uniformization construction
with the scalar dynamics underlying the nonlinear age equation.  Between
events the age increases at speed one; an accepted event resets the age to
zero; at physical time `t` and age `a` its rate is `multiplier t * hazard a`.

The construction is completely explicit for bounded nonnegative measurable
data.  In particular, the resulting infinite candidate trajectory is a
probability measure, rather than a supplied process law.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.AgePDE

open GeneralFinitePDMP

noncomputable section

/-- The sole accepted event type of a scalar renewal-age process. -/
abbrev AgeEventMark := Unit

local instance : MeasurableSpace (Option AgeEventMark) := ⊤

/-- Physical aging between candidate times. -/
def scalarAgeFlow (age gap : ℝ) : ℝ := age + gap

/-- Every accepted event resets the age to zero. -/
def scalarAgeReset (_mark : AgeEventMark) (_age : ℝ) : ℝ := 0

/-- Real-time event rate of the scalar renewal-age process.  The first state
coordinate is age and the second is elapsed physical time. -/
def scalarAgeEventRate (multiplier hazard : ℝ → ℝ)
    (state : TimedState ℝ) (_mark : AgeEventMark) : ℝ :=
  multiplier state.2 * hazard state.1

/-- A convenient strict dominating rate for bounds `multiplier ≤ C` and
`hazard ≤ H`. -/
def scalarAgeDominatingRate (C H : ℝ) : ℝ := C * H + 1

theorem scalarAgeDominatingRate_pos (C H : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    0 < scalarAgeDominatingRate C H := by
  unfold scalarAgeDominatingRate
  positivity

theorem scalarAgeEventRate_nonneg
    (multiplier hazard : ℝ → ℝ)
    (hmultiplier : ∀ t, 0 ≤ multiplier t)
    (hhazard : ∀ a, 0 ≤ hazard a) :
    ∀ state mark, 0 ≤ scalarAgeEventRate multiplier hazard state mark := by
  intro state mark
  exact mul_nonneg (hmultiplier state.2) (hhazard state.1)

theorem scalarAgeEventRate_total_le
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (_hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H) :
    ∀ state, totalMarkRate (scalarAgeEventRate multiplier hazard) state ≤
      scalarAgeDominatingRate C H := by
  intro state
  have hprod : multiplier state.2 * hazard state.1 ≤ C * H :=
    mul_le_mul (hmultiplier state.2).2 (hhazard state.1).2
      (hhazard state.1).1 hC
  simpa [totalMarkRate, scalarAgeEventRate, scalarAgeDominatingRate] using
    hprod.trans (le_add_of_nonneg_right zero_le_one)

theorem measurable_scalarAgeEventRate
    (multiplier hazard : ℝ → ℝ)
    (hmultiplier : Measurable multiplier) (hhazard : Measurable hazard) :
    ∀ mark, Measurable
      (fun state : TimedState ℝ => scalarAgeEventRate multiplier hazard state mark) := by
  intro mark
  exact (hmultiplier.comp measurable_snd).mul (hhazard.comp measurable_fst)

theorem measurable_scalarAgeFlow :
    Measurable (fun pair : ℝ × ℝ => scalarAgeFlow pair.1 pair.2) :=
  measurable_fst.add measurable_snd

theorem measurable_scalarAgeApplyMark :
    Measurable (fun pair : ℝ × Option AgeEventMark =>
      applyMark scalarAgeReset pair.2 pair.1) := by
  have hs : MeasurableSet {pair : ℝ × Option AgeEventMark | pair.2 = none} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hfun : (fun pair : ℝ × Option AgeEventMark =>
      applyMark scalarAgeReset pair.2 pair.1) =
      fun pair => if pair.2 = none then pair.1 else 0 := by
    funext pair
    cases pair.2 <;> simp [applyMark, scalarAgeReset]
  rw [hfun]
  exact Measurable.piecewise hs measurable_fst measurable_const

/-- Candidate kernel of the bounded scalar renewal-age process. -/
noncomputable def scalarAgeCandidateKernel
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard) :
    Kernel (TimedState ℝ) (TimedState ℝ) :=
  timedCandidateKernel (scalarAgeEventRate multiplier hazard) scalarAgeReset
    scalarAgeFlow (scalarAgeDominatingRate C H)
    (scalarAgeDominatingRate_pos C H hC hH)
    (scalarAgeEventRate_nonneg multiplier hazard
      (fun t => (hmultiplier t).1) (fun a => (hhazard a).1))
    (scalarAgeEventRate_total_le multiplier hazard C H hC hH
      hmultiplier hhazard)
    (measurable_scalarAgeEventRate multiplier hazard
      hmultiplierMeasurable hhazardMeasurable)
    measurable_scalarAgeApplyMark measurable_scalarAgeFlow

theorem scalarAgeCandidateKernel_isMarkov
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard) :
    IsMarkovKernel
      (scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
        hhazard hmultiplierMeasurable hhazardMeasurable) := by
  unfold scalarAgeCandidateKernel
  exact timedCandidateKernel_isMarkov
    (scalarAgeEventRate multiplier hazard) scalarAgeReset scalarAgeFlow
    (scalarAgeDominatingRate C H) (scalarAgeDominatingRate_pos C H hC hH)
    (scalarAgeEventRate_nonneg multiplier hazard
      (fun t => (hmultiplier t).1) (fun a => (hhazard a).1))
    (scalarAgeEventRate_total_le multiplier hazard C H hC hH
      hmultiplier hhazard)
    (measurable_scalarAgeEventRate multiplier hazard
      hmultiplierMeasurable hhazardMeasurable)
    measurable_scalarAgeApplyMark measurable_scalarAgeFlow

set_option maxHeartbeats 4000000 in
/-- Starting from a nonnegative age, one complete scalar candidate step has
a nonnegative post-candidate age almost surely.  The exponential flow adds a
positive gap, while an accepted mark resets to zero and a rejected mark keeps
the flowed age. -/
theorem ae_scalarAgeCandidateKernel_age_nonneg
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (state : TimedState ℝ) (hstate : 0 ≤ state.1) :
    ∀ᵐ next ∂scalarAgeCandidateKernel multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable state,
      0 ≤ next.1 := by
  let Λ := scalarAgeDominatingRate C H
  have hΛ : 0 < Λ := scalarAgeDominatingRate_pos C H hC hH
  let rate := scalarAgeEventRate multiplier hazard
  have hrate : ∀ timed mark, 0 ≤ rate timed mark :=
    scalarAgeEventRate_nonneg multiplier hazard
      (fun t ↦ (hmultiplier t).1) (fun a ↦ (hhazard a).1)
  have hbound : ∀ timed, totalMarkRate rate timed ≤ Λ :=
    scalarAgeEventRate_total_le multiplier hazard C H hC hH
      hmultiplier hhazard
  have hrateMeasurable : ∀ mark, Measurable (fun timed ↦ rate timed mark) :=
    measurable_scalarAgeEventRate multiplier hazard
      hmultiplierMeasurable hhazardMeasurable
  have happly : Measurable (fun pair : TimedState ℝ × Option AgeEventMark ↦
      applyMark (timedReset scalarAgeReset) pair.2 pair.1) :=
    measurable_timedApplyMark scalarAgeReset measurable_scalarAgeApplyMark
  have hflow : Measurable (fun pair : TimedState ℝ × ℝ ↦
      timedFlow scalarAgeFlow pair.1 pair.2) :=
    measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow
  change ∀ᵐ next ∂timedCandidateKernel rate scalarAgeReset scalarAgeFlow Λ
      hΛ hrate hbound hrateMeasurable measurable_scalarAgeApplyMark
        measurable_scalarAgeFlow state,
    0 ≤ next.1
  unfold timedCandidateKernel candidateKernel
  apply Kernel.ae_comp_of_ae_ae
    (measurableSet_le measurable_const measurable_fst)
  have hflowed :
      ∀ᵐ flowed ∂exponentialFlowKernel (timedFlow scalarAgeFlow) Λ hflow state,
        0 ≤ flowed.1 := by
    rw [exponentialFlowKernel_apply_eq_map (timedFlow scalarAgeFlow) Λ hΛ
      hflow state]
    have hpartialFlow : Measurable (timedFlow scalarAgeFlow state) :=
      hflow.comp (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hpartialFlow.aemeasurable
      (measurableSet_le measurable_const measurable_fst)]
    filter_upwards [FinitePDMP.ae_expMeasure_pos Λ hΛ] with gap hgap
    dsimp [timedFlow, scalarAgeFlow]
    linarith
  filter_upwards [hflowed] with flowed hflowedAge
  rw [resetKernel_apply_eq_map_markPMF rate (timedReset scalarAgeReset) Λ hΛ
    hrate hbound hrateMeasurable happly flowed]
  have hmarkMeasurable : Measurable (fun mark : Option AgeEventMark ↦
      applyMark (timedReset scalarAgeReset) mark flowed) :=
    happly.comp (measurable_const.prodMk measurable_id)
  rw [ae_map_iff hmarkMeasurable.aemeasurable
    (measurableSet_le measurable_const measurable_fst)]
  apply Filter.Eventually.of_forall
  intro mark
  cases mark with
  | none => simpa [applyMark] using hflowedAge
  | some mark => simp [applyMark, timedReset, scalarAgeReset]

/-- The accepted-reset part of the scalar age generator. -/
def scalarAgeJumpGenerator (multiplier hazard reward : ℝ → ℝ)
    (state : TimedState ℝ) : ℝ :=
  multiplier state.2 * hazard state.1 * (reward 0 - reward state.1)

/-- Exact cancellation of idle Poisson candidates for the scalar age
process.  The surviving term is the manuscript's reset generator. -/
theorem scalarAge_markStepExpectation_generator
    (multiplier hazard reward : ℝ → ℝ) (Λ : ℝ)
    (state : TimedState ℝ) (hΛ : Λ ≠ 0) :
    Λ * (markStepExpectation (scalarAgeEventRate multiplier hazard)
        (timedReset scalarAgeReset) Λ state (fun timed => reward timed.1) -
          reward state.1) =
      scalarAgeJumpGenerator multiplier hazard reward state := by
  rw [markStepExpectation_generator]
  · simp [scalarAgeEventRate, scalarAgeReset, timedReset,
      scalarAgeJumpGenerator]
  · exact hΛ

/-- Measurable extension of a physical half-line hazard to all real ages. -/
def clampedAgeHazard (hazard : ℝ → ℝ) (age : ℝ) : ℝ :=
  hazard (max age 0)

theorem continuous_clampedAgeHazard (hazard : ℝ → ℝ)
    (hhazard : Continuous hazard) : Continuous (clampedAgeHazard hazard) := by
  exact hhazard.comp (continuous_id.max continuous_const)

theorem clampedAgeHazard_bounds (hazard : ℝ → ℝ) (H : ℝ)
    (hhazard : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H) :
    ∀ age, 0 ≤ clampedAgeHazard hazard age ∧ clampedAgeHazard hazard age ≤ H := by
  intro age
  exact hhazard (max age 0) (Set.mem_Ici.mpr (le_max_right age 0))

/-- Every finite-horizon nonlinear mild solution canonically determines a
bounded real-time candidate trajectory whose intensity multiplier is exactly
the solution's feedback path (extended by projection at the two endpoints). -/
noncomputable def finiteHorizonMildSolutionTrajectoryMeasure {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
      hinitialCompact hhazard B rho m density)
    (initialAge : ℝ) : Measure (ℕ → TimedState ℝ) := by
  let M := hsolution.choose
  have hM : IsBoundedNonnegativeMeanPath M B := hsolution.choose_spec.1
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  let C := (B / rho) ^ (m - 1)
  exact timedTrajectoryMeasure
    (scalarAgeEventRate (meanPathFeedback hT M rho m) (clampedAgeHazard hazard))
    scalarAgeReset scalarAgeFlow (scalarAgeDominatingRate C H)
    (scalarAgeDominatingRate_pos C H
      (pow_nonneg (div_nonneg hB hrho.le) _) hH)
    (scalarAgeEventRate_nonneg (meanPathFeedback hT M rho m)
      (clampedAgeHazard hazard)
      (fun t => meanPathFeedback_nonneg hT m hrho hM t)
      (fun a => (clampedAgeHazard_bounds hazard H hhazardBound a).1))
    (scalarAgeEventRate_total_le (meanPathFeedback hT M rho m)
      (clampedAgeHazard hazard) C H
      (pow_nonneg (div_nonneg hB hrho.le) _) hH
    (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
      meanPathFeedback_le hT m hrho hM t⟩)
      (clampedAgeHazard_bounds hazard H hhazardBound))
    (measurable_scalarAgeEventRate (meanPathFeedback hT M rho m)
      (clampedAgeHazard hazard)
    (continuous_meanPathFeedback hT M rho m).measurable
      (continuous_clampedAgeHazard hazard hhazard).measurable)
    measurable_scalarAgeApplyMark measurable_scalarAgeFlow (initialAge, 0)

theorem finiteHorizonMildSolutionTrajectoryMeasure_isProbability {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
      hinitialCompact hhazard B rho m density)
    (initialAge : ℝ) :
    IsProbabilityMeasure
      (finiteHorizonMildSolutionTrajectoryMeasure hT initial hazard hinitial
        hinitialCompact hhazard B rho H m hrho hhazardBound density hsolution
        initialAge) := by
  let M := hsolution.choose
  have hM : IsBoundedNonnegativeMeanPath M B := hsolution.choose_spec.1
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  let C := (B / rho) ^ (m - 1)
  unfold finiteHorizonMildSolutionTrajectoryMeasure
  exact timedTrajectoryMeasure_isProbability
    (scalarAgeEventRate (meanPathFeedback hT M rho m) (clampedAgeHazard hazard))
    scalarAgeReset scalarAgeFlow (scalarAgeDominatingRate C H)
    (scalarAgeDominatingRate_pos C H
      (pow_nonneg (div_nonneg hB hrho.le) _) hH)
    (scalarAgeEventRate_nonneg (meanPathFeedback hT M rho m)
      (clampedAgeHazard hazard)
      (fun t => meanPathFeedback_nonneg hT m hrho hM t)
      (fun a => (clampedAgeHazard_bounds hazard H hhazardBound a).1))
    (scalarAgeEventRate_total_le (meanPathFeedback hT M rho m)
      (clampedAgeHazard hazard) C H
      (pow_nonneg (div_nonneg hB hrho.le) _) hH
    (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
      meanPathFeedback_le hT m hrho hM t⟩)
      (clampedAgeHazard_bounds hazard H hhazardBound))
    (measurable_scalarAgeEventRate (meanPathFeedback hT M rho m)
      (clampedAgeHazard hazard)
    (continuous_meanPathFeedback hT M rho m).measurable
      (continuous_clampedAgeHazard hazard hhazard).measurable)
    measurable_scalarAgeApplyMark measurable_scalarAgeFlow (initialAge, 0)

/-- Complete infinite timed candidate-chain law of the scalar age process. -/
noncomputable def scalarAgeTrajectoryMeasure
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (initialAge : ℝ) : Measure (ℕ → TimedState ℝ) :=
  timedTrajectoryMeasure (scalarAgeEventRate multiplier hazard) scalarAgeReset
    scalarAgeFlow (scalarAgeDominatingRate C H)
    (scalarAgeDominatingRate_pos C H hC hH)
    (scalarAgeEventRate_nonneg multiplier hazard
      (fun t => (hmultiplier t).1) (fun a => (hhazard a).1))
    (scalarAgeEventRate_total_le multiplier hazard C H hC hH
      hmultiplier hhazard)
    (measurable_scalarAgeEventRate multiplier hazard
      hmultiplierMeasurable hhazardMeasurable)
    measurable_scalarAgeApplyMark measurable_scalarAgeFlow (initialAge, 0)

theorem scalarAgeTrajectoryMeasure_isProbability
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (initialAge : ℝ) :
    IsProbabilityMeasure
      (scalarAgeTrajectoryMeasure multiplier hazard C H hC hH hmultiplier
        hhazard hmultiplierMeasurable hhazardMeasurable initialAge) := by
  unfold scalarAgeTrajectoryMeasure
  exact timedTrajectoryMeasure_isProbability
    (scalarAgeEventRate multiplier hazard) scalarAgeReset scalarAgeFlow
    (scalarAgeDominatingRate C H) (scalarAgeDominatingRate_pos C H hC hH)
    (scalarAgeEventRate_nonneg multiplier hazard
      (fun t => (hmultiplier t).1) (fun a => (hhazard a).1))
    (scalarAgeEventRate_total_le multiplier hazard C H hC hH
      hmultiplier hhazard)
    (measurable_scalarAgeEventRate multiplier hazard
      hmultiplierMeasurable hhazardMeasurable)
    measurable_scalarAgeApplyMark measurable_scalarAgeFlow (initialAge, 0)

/-- Complete scalar candidate-chain law from an arbitrary initial age law. -/
noncomputable def scalarAgeTrajectoryMeasureFrom
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) : Measure (ℕ → TimedState ℝ) := by
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  letI (n : ℕ) : IsMarkovKernel (FinitePDMP.homogeneousHistoryKernel K n) :=
    FinitePDMP.homogeneousHistoryKernel_isMarkov K n
  let initialTimed : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  exact FinitePDMP.homogeneousTrajectoryMeasureFrom K initialTimed

theorem scalarAgeTrajectoryMeasureFrom_isProbability
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    IsProbabilityMeasure
      (scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) := by
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  letI (n : ℕ) : IsMarkovKernel (FinitePDMP.homogeneousHistoryKernel K n) :=
    FinitePDMP.homogeneousHistoryKernel_isMarkov K n
  let initialTimed : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  haveI : IsProbabilityMeasure initialTimed :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  unfold scalarAgeTrajectoryMeasureFrom
  exact FinitePDMP.homogeneousTrajectoryMeasureFrom_isProbability K initialTimed

noncomputable instance instIsProbabilityMeasureScalarAgeTrajectoryFrom
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    IsProbabilityMeasure
      (scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) :=
  scalarAgeTrajectoryMeasureFrom_isProbability multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ

/-- The initial age coordinate of the scalar trajectory has exactly the
supplied initial law. -/
theorem scalarAgeTrajectoryMeasureFrom_map_zero_age
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) :
    (scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
      hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ).map
        (fun path => (path 0).1) = Γ := by
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  let initialTimed : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  have hzero :
      (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialTimed).map
        (fun path => path 0) = initialTimed :=
    FinitePDMP.homogeneousTrajectoryMeasureFrom_map_zero K initialTimed
  unfold scalarAgeTrajectoryMeasureFrom
  change (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialTimed).map
      (fun path => (path 0).1) = Γ
  calc
    (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialTimed).map
        (fun path => (path 0).1) =
      ((FinitePDMP.homogeneousTrajectoryMeasureFrom K initialTimed).map
        (fun path => path 0)).map Prod.fst := by
          rw [Measure.map_map]
          · rfl
          · exact measurable_fst
          · exact measurable_pi_apply 0
    _ = initialTimed.map Prod.fst := by rw [hzero]
    _ = Γ := by
      dsimp [initialTimed]
      rw [Measure.map_map measurable_fst (by fun_prop)]
      change Γ.map id = Γ
      exact Measure.map_id

/-- Candidate timestamps remain strictly increasing when the scalar process
starts from an arbitrary probability law. -/
theorem ae_scalarAgeTrajectoryMeasureFrom_time_strictMono
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    ∀ᵐ path ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ,
      StrictMono (fun n => (path n).2) := by
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  let initialTimed : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  letI : IsProbabilityMeasure initialTimed :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hstrict := FinitePDMP.ae_homogeneousTrajectoryMeasureFrom_time_strictMono
    K initialTimed (ae_timedCandidateKernel_time_gt
      (scalarAgeEventRate multiplier hazard) scalarAgeReset scalarAgeFlow
      (scalarAgeDominatingRate C H) (scalarAgeDominatingRate_pos C H hC hH)
      (scalarAgeEventRate_nonneg multiplier hazard
        (fun t => (hmultiplier t).1) (fun a => (hhazard a).1))
      (scalarAgeEventRate_total_le multiplier hazard C H hC hH
        hmultiplier hhazard)
      (measurable_scalarAgeEventRate multiplier hazard
        hmultiplierMeasurable hhazardMeasurable)
      measurable_scalarAgeApplyMark measurable_scalarAgeFlow)
  simpa [scalarAgeTrajectoryMeasureFrom, scalarAgeCandidateKernel, K,
    initialTimed] using hstrict

/-- Natural-filtration Markov semantics of the scalar candidate skeleton
from an arbitrary initial probability law. -/
theorem condDistrib_scalarAgeTrajectoryMeasureFrom
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] (n : ℕ) :
    condDistrib (fun path : ℕ → TimedState ℝ => path (n + 1))
        (Preorder.frestrictLe n)
        (scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) =ᵐ[
      (scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ).map
          (Preorder.frestrictLe n)]
      FinitePDMP.homogeneousHistoryKernel
        (scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
          hhazard hmultiplierMeasurable hhazardMeasurable) n := by
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  let initialTimed : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  haveI : IsProbabilityMeasure initialTimed :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  unfold scalarAgeTrajectoryMeasureFrom
  exact FinitePDMP.condDistrib_homogeneousTrajectoryMeasureFrom K initialTimed n

set_option maxHeartbeats 1600000 in
/-- If the initial law is supported on nonnegative ages, every state of the
complete scalar candidate skeleton has nonnegative age almost surely. -/
theorem ae_scalarAgeTrajectoryMeasureFrom_age_nonneg
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ]
    (hΓ : ∀ᵐ age ∂Γ, 0 ≤ age) :
    ∀ᵐ path ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ,
      ∀ n, 0 ≤ (path n).1 := by
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  let initialTimed : Measure (TimedState ℝ) := Γ.map (fun age ↦ (age, 0))
  letI : IsProbabilityMeasure initialTimed :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  let P := FinitePDMP.homogeneousTrajectoryMeasureFrom K initialTimed
  have hzeroMap : P.map (fun path ↦ (path 0).1) = Γ := by
    simpa [P, K, initialTimed, scalarAgeTrajectoryMeasureFrom] using
      scalarAgeTrajectoryMeasureFrom_map_zero_age multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  have hzero : ∀ᵐ path ∂P, 0 ≤ (path 0).1 := by
    apply (ae_map_iff
      ((measurable_fst.comp (measurable_pi_apply 0)).aemeasurable)
      (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))).1
    change ∀ᵐ age ∂P.map (fun path ↦ (path 0).1), 0 ≤ age
    rw [hzeroMap]
    exact hΓ
  let R : TimedState ℝ → TimedState ℝ → Prop :=
    fun state next ↦ 0 ≤ state.1 → 0 ≤ next.1
  have hR : MeasurableSet {pair : TimedState ℝ × TimedState ℝ |
      R pair.1 pair.2} := by
    exact (measurableSet_le measurable_const
      (measurable_fst.comp measurable_fst)).imp
        (measurableSet_le measurable_const
          (measurable_fst.comp measurable_snd))
  have hstep : ∀ state, ∀ᵐ next ∂K state, R state next := by
    intro state
    by_cases hstate : 0 ≤ state.1
    · filter_upwards [ae_scalarAgeCandidateKernel_age_nonneg multiplier hazard
        C H hC hH hmultiplier hhazard hmultiplierMeasurable
          hhazardMeasurable state hstate] with next hnext
      exact fun _ ↦ hnext
    · exact Filter.Eventually.of_forall fun _next hnonneg ↦
        False.elim (hstate hnonneg)
  have hadj : ∀ n, ∀ᵐ path ∂P, R (path n) (path (n + 1)) := by
    intro n
    exact FinitePDMP.ae_homogeneousTrajectoryMeasureFrom_step K initialTimed
      R hR hstep n
  have hn : ∀ n, ∀ᵐ path ∂P, 0 ≤ (path n).1 := by
    intro n
    induction n with
    | zero => exact hzero
    | succ n ih =>
        filter_upwards [ih, hadj n] with path hn hnext
        exact hnext hn
  have hall : ∀ᵐ path ∂P, ∀ n, 0 ≤ (path n).1 :=
    ae_all_iff.2 hn
  simpa [P, K, initialTimed, scalarAgeTrajectoryMeasureFrom] using hall

/-- The complete bounded scalar renewal-age candidate process is
non-explosive on every finite physical-time interval. -/
theorem ae_scalarAgeTrajectoryMeasure_nonexplosive
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (initialAge : ℝ) :
    ∀ᵐ path ∂scalarAgeTrajectoryMeasure multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable initialAge,
      ∀ T : ℝ, (GeneralFinitePDMP.timedCandidateIndicesUpTo path T).Finite := by
  unfold scalarAgeTrajectoryMeasure
  exact ae_timedTrajectoryMeasure_nonexplosive
    (scalarAgeEventRate multiplier hazard) scalarAgeReset scalarAgeFlow
    (scalarAgeDominatingRate C H) (scalarAgeDominatingRate_pos C H hC hH)
    (scalarAgeEventRate_nonneg multiplier hazard
      (fun t => (hmultiplier t).1) (fun a => (hhazard a).1))
    (scalarAgeEventRate_total_le multiplier hazard C H hC hH
      hmultiplier hhazard)
    (measurable_scalarAgeEventRate multiplier hazard
      hmultiplierMeasurable hhazardMeasurable)
    measurable_scalarAgeApplyMark measurable_scalarAgeFlow (initialAge, 0)

/-- The bounded scalar renewal-age process remains non-explosive when its
initial age is sampled from an arbitrary probability law. -/
theorem ae_scalarAgeTrajectoryMeasureFrom_nonexplosive
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    ∀ᵐ path ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ,
      ∀ T : ℝ, (GeneralFinitePDMP.timedCandidateIndicesUpTo path T).Finite := by
  let initialTimed : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  letI : IsProbabilityMeasure initialTimed :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  unfold scalarAgeTrajectoryMeasureFrom
  exact ae_timedTrajectoryMeasureFrom_nonexplosive
    (scalarAgeEventRate multiplier hazard) scalarAgeReset scalarAgeFlow
    (scalarAgeDominatingRate C H) (scalarAgeDominatingRate_pos C H hC hH)
    (scalarAgeEventRate_nonneg multiplier hazard
      (fun t => (hmultiplier t).1) (fun a => (hhazard a).1))
    (scalarAgeEventRate_total_le multiplier hazard C H hC hH
      hmultiplier hhazard)
    (measurable_scalarAgeEventRate multiplier hazard
      hmultiplierMeasurable hhazardMeasurable)
    measurable_scalarAgeApplyMark measurable_scalarAgeFlow initialTimed

/-! ## Real-time scalar interpolation -/

/-- Real-time interpolation of the scalar post-candidate skeleton. -/
noncomputable def scalarAgeRealTime
    (path : ℕ → TimedState ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ,
    if (path n).2 ≤ t ∧ t < (path (n + 1)).2 then
      scalarAgeFlow (path n).1 (t - (path n).2)
    else 0

/-- Real-time interpolation preserves nonnegative ages whenever all
post-candidate ages are nonnegative. -/
theorem scalarAgeRealTime_nonneg_of_states_nonneg
    (path : ℕ → TimedState ℝ) (hpath : ∀ n, 0 ≤ (path n).1)
    (t : ℝ) : 0 ≤ scalarAgeRealTime path t := by
  unfold scalarAgeRealTime
  apply tsum_nonneg
  intro n
  by_cases hbetween : (path n).2 ≤ t ∧ t < (path (n + 1)).2
  · rw [if_pos hbetween]
    exact add_nonneg (hpath n) (sub_nonneg.mpr hbetween.1)
  · simp [hbetween]

theorem measurable_scalarAgeRealTime :
    Measurable (fun pair : (ℕ → TimedState ℝ) × ℝ =>
      scalarAgeRealTime pair.1 pair.2) := by
  unfold scalarAgeRealTime
  apply Measurable.tsum
  intro n
  have hn : Measurable
      (fun pair : (ℕ → TimedState ℝ) × ℝ => pair.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  have hnext : Measurable
      (fun pair : (ℕ → TimedState ℝ) × ℝ => pair.1 (n + 1)) :=
    (measurable_pi_apply (n + 1)).comp measurable_fst
  have hset : MeasurableSet
      {pair : (ℕ → TimedState ℝ) × ℝ |
        (pair.1 n).2 ≤ pair.2 ∧ pair.2 < (pair.1 (n + 1)).2} :=
    (measurableSet_le hn.snd measurable_snd).inter
      (measurableSet_lt measurable_snd hnext.snd)
  apply Measurable.ite hset
  · unfold scalarAgeFlow
    exact hn.fst.add (measurable_snd.sub hn.snd)
  · exact measurable_const

theorem measurable_scalarAgeRealTime_fixed (t : ℝ) :
    Measurable (fun path : ℕ → TimedState ℝ => scalarAgeRealTime path t) :=
  measurable_scalarAgeRealTime.comp (measurable_id.prodMk measurable_const)

/-! ## Canonical real-time filtration -/

/-- Coordinate process on the measurable real-path space. -/
def scalarAgeCoordinateProcess (t : ℝ) (path : ℝ → ℝ) : ℝ := path t

theorem stronglyMeasurable_scalarAgeCoordinateProcess (t : ℝ) :
    StronglyMeasurable (scalarAgeCoordinateProcess t) := by
  exact (measurable_pi_apply t).stronglyMeasurable

/-- Natural filtration generated by the complete scalar real-time path. -/
noncomputable def scalarAgeNaturalFiltration :
    Filtration ℝ (inferInstance : MeasurableSpace (ℝ → ℝ)) :=
  Filtration.natural scalarAgeCoordinateProcess
    stronglyMeasurable_scalarAgeCoordinateProcess

/-- The canonical coordinate process is adapted to its natural filtration. -/
theorem scalarAgeCoordinateProcess_stronglyAdapted :
    StronglyAdapted scalarAgeNaturalFiltration scalarAgeCoordinateProcess := by
  exact Filtration.stronglyAdapted_natural
    stronglyMeasurable_scalarAgeCoordinateProcess

/-- The right-continuous augmentation used for arbitrary real stopping
times.  Mathlib supplies right continuity of this filtration by construction. -/
noncomputable def scalarAgeRightContinuousFiltration :
    Filtration ℝ (inferInstance : MeasurableSpace (ℝ → ℝ)) :=
  scalarAgeNaturalFiltration.rightCont

instance : scalarAgeRightContinuousFiltration.IsRightContinuous :=
  by
    unfold scalarAgeRightContinuousFiltration
    infer_instance

/-- The coordinate process remains strongly adapted after right-continuous
augmentation. -/
theorem scalarAgeCoordinateProcess_rightContinuous_stronglyAdapted :
    StronglyAdapted scalarAgeRightContinuousFiltration
      scalarAgeCoordinateProcess := by
  intro t
  exact (scalarAgeCoordinateProcess_stronglyAdapted t).mono
    (scalarAgeNaturalFiltration.le_rightCont t)

/-- Every deterministic physical time is a stopping time for the canonical
right-continuous filtration. -/
theorem scalarAge_isStoppingTime_const (t : ℝ) :
    IsStoppingTime scalarAgeRightContinuousFiltration (fun _ => (t : WithTop ℝ)) :=
  isStoppingTime_const scalarAgeRightContinuousFiltration t

theorem scalarAgeRealTime_eq_between
    (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (t : ℝ) (hlower : (path n).2 ≤ t)
    (hupper : t < (path (n + 1)).2) :
    scalarAgeRealTime path t =
      scalarAgeFlow (path n).1 (t - (path n).2) := by
  unfold scalarAgeRealTime
  rw [tsum_eq_single n]
  · simp [hlower, hupper]
  · intro j hjn
    by_cases hj : j < n
    · have htime : (path (j + 1)).2 ≤ (path n).2 :=
        hstrict.monotone (Nat.succ_le_iff.mpr hj)
      simp [not_lt_of_ge (htime.trans hlower)]
    · have hnj : n < j := lt_of_le_of_ne (Nat.le_of_not_gt hj) (Ne.symm hjn)
      have htime : (path (n + 1)).2 ≤ (path j).2 :=
        hstrict.monotone (Nat.succ_le_iff.mpr hnj)
      simp [not_le_of_gt (hupper.trans_le htime)]

/-- Scalar real-time trajectory as a random element of the product
measurable space. -/
noncomputable def scalarAgeRealTimeTrajectory
    (path : ℕ → TimedState ℝ) : ℝ → ℝ :=
  fun t => scalarAgeRealTime path t

theorem measurable_scalarAgeRealTimeTrajectory :
    Measurable scalarAgeRealTimeTrajectory := by
  apply measurable_pi_iff.2
  intro t
  exact measurable_scalarAgeRealTime_fixed t

/-- Law of the complete real-time scalar age trajectory. -/
noncomputable def scalarAgeRealTimeTrajectoryMeasure
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (initialAge : ℝ) : Measure (ℝ → ℝ) :=
  (scalarAgeTrajectoryMeasure multiplier hazard C H hC hH hmultiplier
    hhazard hmultiplierMeasurable hhazardMeasurable initialAge).map
      scalarAgeRealTimeTrajectory

/-- Law of the complete scalar real-time path from an arbitrary initial age
distribution. -/
noncomputable def scalarAgeRealTimeTrajectoryMeasureFrom
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) : Measure (ℝ → ℝ) :=
  (scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH hmultiplier
    hhazard hmultiplierMeasurable hhazardMeasurable Γ).map
      scalarAgeRealTimeTrajectory

theorem scalarAgeRealTimeTrajectoryMeasureFrom_isProbability
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    IsProbabilityMeasure
      (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) := by
  unfold scalarAgeRealTimeTrajectoryMeasureFrom
  letI := scalarAgeTrajectoryMeasureFrom_isProbability multiplier hazard C H
    hC hH hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  exact Measure.isProbabilityMeasure_map
    measurable_scalarAgeRealTimeTrajectory.aemeasurable

theorem scalarAgeRealTimeTrajectoryMeasure_isProbability
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (initialAge : ℝ) :
    IsProbabilityMeasure
      (scalarAgeRealTimeTrajectoryMeasure multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable initialAge) := by
  unfold scalarAgeRealTimeTrajectoryMeasure
  letI := scalarAgeTrajectoryMeasure_isProbability multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable initialAge
  exact Measure.isProbabilityMeasure_map
    measurable_scalarAgeRealTimeTrajectory.aemeasurable

/-- Fixed-time marginal of the scalar real-time trajectory law. -/
noncomputable def scalarAgeRealTimeMarginal
    (P : Measure (ℝ → ℝ)) (t : ℝ) : Measure ℝ :=
  P.map (fun path => path t)

theorem scalarAgeRealTimeMarginal_isProbability
    (P : Measure (ℝ → ℝ)) [IsProbabilityMeasure P] (t : ℝ) :
    IsProbabilityMeasure (scalarAgeRealTimeMarginal P t) := by
  unfold scalarAgeRealTimeMarginal
  exact Measure.isProbabilityMeasure_map (measurable_pi_apply t).aemeasurable

/-- Every fixed-time real-path coordinate is nonnegative almost surely when
the initial age law is supported on the physical half-line. -/
theorem ae_scalarAgeRealTimeTrajectoryMeasureFrom_fixed_nonneg
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ]
    (hΓ : ∀ᵐ age ∂Γ, 0 ≤ age) (t : ℝ) :
    ∀ᵐ path ∂scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard
        C H hC hH hmultiplier hhazard hmultiplierMeasurable
          hhazardMeasurable Γ,
      0 ≤ path t := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  have hskeleton : ∀ᵐ path ∂P, ∀ n, 0 ≤ (path n).1 := by
    simpa [P] using ae_scalarAgeTrajectoryMeasureFrom_age_nonneg multiplier
      hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
        hhazardMeasurable Γ hΓ
  unfold scalarAgeRealTimeTrajectoryMeasureFrom
  apply (ae_map_iff measurable_scalarAgeRealTimeTrajectory.aemeasurable
    (measurableSet_le measurable_const (measurable_pi_apply t))).2
  change ∀ᵐ path ∂P, 0 ≤ scalarAgeRealTime path t
  filter_upwards [hskeleton] with path hpath
  exact scalarAgeRealTime_nonneg_of_states_nonneg path hpath t

/-- Every fixed-time marginal of the constructed scalar renewal process is
supported on nonnegative ages. -/
theorem ae_scalarAgeRealTimeMarginal_nonneg
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ]
    (hΓ : ∀ᵐ age ∂Γ, 0 ≤ age) (t : ℝ) :
    ∀ᵐ age ∂scalarAgeRealTimeMarginal
      (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) t,
      0 ≤ age := by
  unfold scalarAgeRealTimeMarginal
  change ∀ᵐ age ∂Measure.map (fun path : ℝ → ℝ ↦ path t)
    (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
      hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ),
    age ∈ Set.Ici (0 : ℝ)
  apply (ae_map_iff
    (f := fun path : ℝ → ℝ ↦ path t)
    (p := fun age : ℝ ↦ 0 ≤ age)
    (measurable_pi_apply t).aemeasurable
    (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))).2
  exact ae_scalarAgeRealTimeTrajectoryMeasureFrom_fixed_nonneg multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable Γ hΓ t

set_option maxHeartbeats 800000 in
/-- The real-time scalar process starts from exactly the supplied age law. -/
theorem scalarAgeRealTimeMarginal_zero
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    scalarAgeRealTimeMarginal
      (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) 0 = Γ := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  let initialTimed : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  have hzeroMap : P.map (fun path => path 0) = initialTimed := by
    have htimed := FinitePDMP.homogeneousTrajectoryMeasureFrom_map_zero
      K initialTimed
    simpa [P, scalarAgeTrajectoryMeasureFrom, K, initialTimed] using htimed
  have hstrict : ∀ᵐ path ∂P, StrictMono (fun n => (path n).2) := by
    simpa [P] using ae_scalarAgeTrajectoryMeasureFrom_time_strictMono
      multiplier hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable Γ
  have htimeSet : MeasurableSet {state : TimedState ℝ | state.2 = 0} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hzero : ∀ᵐ path ∂P, (path 0).2 = 0 := by
    change ∀ᵐ path ∂P, path 0 ∈ {state : TimedState ℝ | state.2 = 0}
    apply (ae_map_iff (μ := P)
      ((measurable_pi_apply 0 : Measurable
        (fun path : ℕ → TimedState ℝ => path 0)).aemeasurable) htimeSet).1
    rw [hzeroMap]
    apply (ae_map_iff (by fun_prop) htimeSet).2
    exact Filter.Eventually.of_forall fun _age => rfl
  have heq : ∀ᵐ path ∂P, scalarAgeRealTime path 0 = (path 0).1 := by
    filter_upwards [hstrict, hzero] with path hpath hz
    have hnext : 0 < (path 1).2 := by
      rw [← hz]
      exact hpath (Nat.zero_lt_one)
    have hbetween := scalarAgeRealTime_eq_between path hpath 0 0
      (by simp [hz]) hnext
    simpa [scalarAgeFlow, hz] using hbetween
  change (P.map scalarAgeRealTimeTrajectory).map (fun path => path 0) = Γ
  rw [Measure.map_map (measurable_pi_apply 0) measurable_scalarAgeRealTimeTrajectory]
  change P.map (fun path => scalarAgeRealTime path 0) = Γ
  rw [Measure.map_congr heq]
  calc
    P.map (fun path => (path 0).1) =
        (P.map (fun path => path 0)).map Prod.fst := by
      exact (Measure.map_map measurable_fst (measurable_pi_apply 0)).symm
    _ = initialTimed.map Prod.fst := by rw [hzeroMap]
    _ = Γ := by
      calc
        initialTimed.map Prod.fst = Γ.map (Prod.fst ∘ fun age => (age, 0)) := by
          dsimp [initialTimed]
          exact Measure.map_map measurable_fst (by fun_prop)
        _ = Γ.map id := by rfl
        _ = Γ := Measure.map_id

end

end Renewal.AgePDE
