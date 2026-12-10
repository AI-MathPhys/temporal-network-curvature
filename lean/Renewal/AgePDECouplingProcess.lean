import Renewal.AgePDETransport
import Renewal.GeneralFinitePDMP

/-!
# Common/excess coupling process for the nonlinear age equation

This module realizes the reset generator used by the global contraction
argument as a finite-mark, real-time PDMP.  The three marks reset both ages,
only the first age, or only the second age.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Renewal.AgePDE

open GeneralFinitePDMP

noncomputable section

abbrev AgeCouplingMark := Fin 3

local instance : MeasurableSpace (Option AgeCouplingMark) := ⊤

def ageCouplingReset (mark : AgeCouplingMark) (ages : ℝ × ℝ) : ℝ × ℝ :=
  if mark.1 = 0 then (0, 0)
  else if mark.1 = 1 then (0, ages.2)
  else (ages.1, 0)

def ageCouplingFlow (ages : ℝ × ℝ) (gap : ℝ) : ℝ × ℝ :=
  (ages.1 + gap, ages.2 + gap)

@[simp] theorem ageCouplingFlow_preserves_cost (η gap : ℝ) (ages : ℝ × ℝ) :
    boundedAgeCost η (ageCouplingFlow ages gap).1
      (ageCouplingFlow ages gap).2 = boundedAgeCost η ages.1 ages.2 := by
  simp [ageCouplingFlow, boundedAgeCost]

/-- The exact three-mark common/excess reset rates.  Their two coordinate
marginals have reset intensities `cμ(t) h(a)` and `cν(t) h(b)`. -/
def ageCouplingRate (cμ cν hazard : ℝ → ℝ)
    (state : TimedState (ℝ × ℝ)) (mark : AgeCouplingMark) : ℝ :=
  let a := state.1.1
  let b := state.1.2
  let c0 := min (cμ state.2) (cν state.2)
  if mark.1 = 0 then c0 * min (hazard a) (hazard b)
  else if mark.1 = 1 then c0 * max (hazard a - hazard b) 0 +
      max (cμ state.2 - cν state.2) 0 * hazard a
  else c0 * max (hazard b - hazard a) 0 +
      max (cν state.2 - cμ state.2) 0 * hazard b

theorem ageCouplingRate_nonneg
    (cμ cν hazard : ℝ → ℝ)
    (hcμ : ∀ t, 0 ≤ cμ t) (hcν : ∀ t, 0 ≤ cν t)
    (hhazard : ∀ a, 0 ≤ hazard a) :
    ∀ state mark, 0 ≤ ageCouplingRate cμ cν hazard state mark := by
  intro state mark
  have hc0 : 0 ≤ min (cμ state.2) (cν state.2) :=
    le_min (hcμ state.2) (hcν state.2)
  fin_cases mark
  · simpa [ageCouplingRate] using
      mul_nonneg hc0 (le_min (hhazard state.1.1) (hhazard state.1.2))
  · norm_num [ageCouplingRate]
    exact add_nonneg
      (mul_nonneg hc0 (le_max_right _ _))
      (mul_nonneg (le_max_right _ _) (hhazard _))
  · norm_num [ageCouplingRate]
    exact add_nonneg
      (mul_nonneg hc0 (le_max_right _ _))
      (mul_nonneg (le_max_right _ _) (hhazard _))

/-- The coupled candidate rate is at most the sum of its two marginal reset
rates.  A simultaneous reset is counted only once by the coupled process. -/
theorem totalAgeCouplingRate_le_marginals
    (cμ cν hazard : ℝ → ℝ)
    (hcμ : ∀ t, 0 ≤ cμ t) (hcν : ∀ t, 0 ≤ cν t)
    (hhazard : ∀ a, 0 ≤ hazard a) (state : TimedState (ℝ × ℝ)) :
    totalMarkRate (ageCouplingRate cμ cν hazard) state ≤
      cμ state.2 * hazard state.1.1 + cν state.2 * hazard state.1.2 := by
  rcases le_total (cμ state.2) (cν state.2) with hc | hc <;>
    rcases le_total (hazard state.1.1) (hazard state.1.2) with hh | hh
  all_goals
    unfold totalMarkRate
    rw [Fin.sum_univ_three]
    norm_num [ageCouplingRate]
  · rw [min_eq_left hc, min_eq_left hh, max_eq_right (sub_nonpos.mpr hh),
      max_eq_left (sub_nonneg.mpr hh), max_eq_right (sub_nonpos.mpr hc),
      max_eq_left (sub_nonneg.mpr hc)]
    nlinarith [mul_nonneg (hcμ state.2) (hhazard state.1.1)]
  · rw [min_eq_left hc, min_eq_right hh, max_eq_left (sub_nonneg.mpr hh),
      max_eq_right (sub_nonpos.mpr hh), max_eq_right (sub_nonpos.mpr hc),
      max_eq_left (sub_nonneg.mpr hc)]
    nlinarith [mul_nonneg (hcμ state.2) (hhazard state.1.2)]
  · rw [min_eq_right hc, min_eq_left hh, max_eq_right (sub_nonpos.mpr hh),
      max_eq_left (sub_nonneg.mpr hh), max_eq_left (sub_nonneg.mpr hc),
      max_eq_right (sub_nonpos.mpr hc)]
    nlinarith [mul_nonneg (hcν state.2) (hhazard state.1.1)]
  · rw [min_eq_right hc, min_eq_right hh, max_eq_left (sub_nonneg.mpr hh),
      max_eq_right (sub_nonpos.mpr hh), max_eq_left (sub_nonneg.mpr hc),
      max_eq_right (sub_nonpos.mpr hc)]
    nlinarith [mul_nonneg (hcν state.2) (hhazard state.1.2)]

theorem ageCouplingRate_first_marginal
    (cμ cν hazard : ℝ → ℝ) (state : TimedState (ℝ × ℝ)) :
    ageCouplingRate cμ cν hazard state 0 +
      ageCouplingRate cμ cν hazard state 1 =
        cμ state.2 * hazard state.1.1 := by
  rcases le_total (cμ state.2) (cν state.2) with hc | hc <;>
    rcases le_total (hazard state.1.1) (hazard state.1.2) with hh | hh
  all_goals norm_num [ageCouplingRate]
  · rw [min_eq_left hc, min_eq_left hh, max_eq_right (sub_nonpos.mpr hh),
      max_eq_right (sub_nonpos.mpr hc)]
    ring
  · rw [min_eq_left hc, min_eq_right hh, max_eq_left (sub_nonneg.mpr hh),
      max_eq_right (sub_nonpos.mpr hc)]
    ring
  · rw [min_eq_right hc, min_eq_left hh, max_eq_right (sub_nonpos.mpr hh),
      max_eq_left (sub_nonneg.mpr hc)]
    ring
  · rw [min_eq_right hc, min_eq_right hh, max_eq_left (sub_nonneg.mpr hh),
      max_eq_left (sub_nonneg.mpr hc)]
    ring

theorem ageCouplingRate_second_marginal
    (cμ cν hazard : ℝ → ℝ) (state : TimedState (ℝ × ℝ)) :
    ageCouplingRate cμ cν hazard state 0 +
      ageCouplingRate cμ cν hazard state 2 =
        cν state.2 * hazard state.1.2 := by
  rcases le_total (cμ state.2) (cν state.2) with hc | hc <;>
    rcases le_total (hazard state.1.1) (hazard state.1.2) with hh | hh
  all_goals norm_num [ageCouplingRate]
  · rw [min_eq_left hc, min_eq_left hh, max_eq_left (sub_nonneg.mpr hh),
      max_eq_left (sub_nonneg.mpr hc)]
    ring
  · rw [min_eq_left hc, min_eq_right hh, max_eq_right (sub_nonpos.mpr hh),
      max_eq_left (sub_nonneg.mpr hc)]
    ring
  · rw [min_eq_right hc, min_eq_left hh, max_eq_left (sub_nonneg.mpr hh),
      max_eq_right (sub_nonpos.mpr hc)]
    ring
  · rw [min_eq_right hc, min_eq_right hh, max_eq_right (sub_nonpos.mpr hh),
      max_eq_right (sub_nonpos.mpr hc)]
    ring

def ageCouplingDominatingRate (C H : ℝ) : ℝ := 2 * C * H + 1

theorem ageCouplingDominatingRate_pos (C H : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    0 < ageCouplingDominatingRate C H := by
  unfold ageCouplingDominatingRate
  positivity

theorem totalAgeCouplingRate_le
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C)
    (hcμ : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcν : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H) :
    ∀ state, totalMarkRate (ageCouplingRate cμ cν hazard) state ≤
      ageCouplingDominatingRate C H := by
  intro state
  have hmarginal := totalAgeCouplingRate_le_marginals cμ cν hazard
    (fun t => (hcμ t).1) (fun t => (hcν t).1) (fun a => (hhazard a).1) state
  have hfirst : cμ state.2 * hazard state.1.1 ≤ C * H :=
    mul_le_mul (hcμ state.2).2 (hhazard state.1.1).2
      (hhazard state.1.1).1 hC
  have hsecond : cν state.2 * hazard state.1.2 ≤ C * H :=
    mul_le_mul (hcν state.2).2 (hhazard state.1.2).2
      (hhazard state.1.2).1 hC
  unfold ageCouplingDominatingRate
  linarith

theorem measurable_ageCouplingRate
    (cμ cν hazard : ℝ → ℝ)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) :
    ∀ mark, Measurable
      (fun state : TimedState (ℝ × ℝ) => ageCouplingRate cμ cν hazard state mark) := by
  intro mark
  fin_cases mark <;> norm_num [ageCouplingRate] <;> fun_prop

theorem measurable_ageCouplingFlow :
    Measurable (fun pair : (ℝ × ℝ) × ℝ =>
      ageCouplingFlow pair.1 pair.2) := by
  unfold ageCouplingFlow
  fun_prop

theorem measurable_ageCouplingApplyMark :
    Measurable (fun pair : (ℝ × ℝ) × Option AgeCouplingMark =>
      applyMark ageCouplingReset pair.2 pair.1) := by
  have hfun : (fun pair : (ℝ × ℝ) × Option AgeCouplingMark =>
      applyMark ageCouplingReset pair.2 pair.1) = fun pair =>
        if pair.2 = none then pair.1
        else if pair.2 = some 0 then (0, 0)
        else if pair.2 = some 1 then (0, pair.1.2)
        else (pair.1.1, 0) := by
    funext pair
    cases hmark : pair.2 with
    | none => simp [applyMark]
    | some mark =>
        fin_cases mark <;> simp [applyMark, ageCouplingReset]
  rw [hfun]
  have hnone : MeasurableSet
      {pair : (ℝ × ℝ) × Option AgeCouplingMark | pair.2 = none} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hzero : MeasurableSet
      {pair : (ℝ × ℝ) × Option AgeCouplingMark | pair.2 = some 0} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hone : MeasurableSet
      {pair : (ℝ × ℝ) × Option AgeCouplingMark | pair.2 = some 1} :=
    measurableSet_eq_fun measurable_snd measurable_const
  exact Measurable.piecewise hnone measurable_fst
    (Measurable.piecewise hzero measurable_const
      (Measurable.piecewise hone
        (measurable_const.prodMk (measurable_snd.comp measurable_fst))
        ((measurable_fst.comp measurable_fst).prodMk measurable_const)))

/-- Probability law of the bounded common/excess coupling candidate chain. -/
noncomputable def ageCouplingTrajectoryMeasure
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (initial : ℝ × ℝ) :
    Measure (ℕ → TimedState (ℝ × ℝ)) :=
  timedTrajectoryMeasure (ageCouplingRate cμ cν hazard) ageCouplingReset
    ageCouplingFlow (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow (initial, 0)

theorem ageCouplingTrajectoryMeasure_isProbability
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (initial : ℝ × ℝ) :
    IsProbabilityMeasure
      (ageCouplingTrajectoryMeasure cμ cν hazard C H hC hH hcμBounds
        hcνBounds hhazardBounds hcμ hcν hhazard initial) := by
  unfold ageCouplingTrajectoryMeasure
  exact timedTrajectoryMeasure_isProbability
    (ageCouplingRate cμ cν hazard) ageCouplingReset ageCouplingFlow
    (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow (initial, 0)

theorem ae_ageCouplingTrajectoryMeasure_time_strictMono
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (initial : ℝ × ℝ) :
    ∀ᵐ path ∂ageCouplingTrajectoryMeasure cμ cν hazard C H hC hH hcμBounds
        hcνBounds hhazardBounds hcμ hcν hhazard initial,
      StrictMono (fun n => (path n).2) := by
  unfold ageCouplingTrajectoryMeasure
  exact ae_timedTrajectoryMeasure_time_strictMono
    (ageCouplingRate cμ cν hazard) ageCouplingReset ageCouplingFlow
    (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow (initial, 0)

theorem ae_ageCouplingTrajectoryMeasure_nonexplosive
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (initial : ℝ × ℝ) :
    ∀ᵐ path ∂ageCouplingTrajectoryMeasure cμ cν hazard C H hC hH hcμBounds
        hcνBounds hhazardBounds hcμ hcν hhazard initial,
      ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite := by
  unfold ageCouplingTrajectoryMeasure
  exact ae_timedTrajectoryMeasure_nonexplosive
    (ageCouplingRate cμ cν hazard) ageCouplingReset ageCouplingFlow
    (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow (initial, 0)

/-- Coupled trajectory started from an arbitrary probability coupling of the
two initial ages.  This is the law needed for Wasserstein contraction. -/
noncomputable def ageCouplingTrajectoryMeasureFrom
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ)) :
    Measure (ℕ → TimedState (ℝ × ℝ)) := by
  let initialTimed : Measure (TimedState (ℝ × ℝ)) :=
    Γ.map (fun ages => (ages, 0))
  exact timedTrajectoryMeasureFrom (ageCouplingRate cμ cν hazard)
    ageCouplingReset ageCouplingFlow (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow initialTimed

theorem ageCouplingTrajectoryMeasureFrom_isProbability
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ] :
    IsProbabilityMeasure
      (ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
        hcνBounds hhazardBounds hcμ hcν hhazard Γ) := by
  let initialTimed : Measure (TimedState (ℝ × ℝ)) :=
    Γ.map (fun ages => (ages, 0))
  haveI : IsProbabilityMeasure initialTimed :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  simpa [ageCouplingTrajectoryMeasureFrom, initialTimed] using
    (timedTrajectoryMeasureFrom_isProbability
      (ageCouplingRate cμ cν hazard) ageCouplingReset ageCouplingFlow
      (ageCouplingDominatingRate C H)
      (ageCouplingDominatingRate_pos C H hC hH)
      (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
        (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
      (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
        hhazardBounds)
      (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
      measurable_ageCouplingApplyMark measurable_ageCouplingFlow initialTimed)

/-- The candidate skeleton started from a coupling measure has exactly that
coupling (with timestamp zero) as its zeroth-coordinate law. -/
theorem ageCouplingTrajectoryMeasureFrom_map_zero
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ)) :
    (ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
      hcνBounds hhazardBounds hcμ hcν hhazard Γ).map
        (fun path => path 0) = Γ.map (fun ages => (ages, (0 : ℝ))) := by
  let K := timedCandidateKernel (ageCouplingRate cμ cν hazard)
    ageCouplingReset ageCouplingFlow (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov
    (ageCouplingRate cμ cν hazard) ageCouplingReset ageCouplingFlow
    (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  let initialTimed : Measure (TimedState (ℝ × ℝ)) :=
    Γ.map (fun ages => (ages, 0))
  have hzero := FinitePDMP.homogeneousTrajectoryMeasureFrom_map_zero K initialTimed
  simpa [ageCouplingTrajectoryMeasureFrom, K, initialTimed] using hzero

/-- Candidate timestamps remain strictly increasing when the coupling starts
from an arbitrary probability coupling. -/
theorem ae_ageCouplingTrajectoryMeasureFrom_time_strictMono
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ] :
    ∀ᵐ path ∂ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
        hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ,
      StrictMono (fun n => (path n).2) := by
  let initialTimed : Measure (TimedState (ℝ × ℝ)) :=
    Γ.map (fun ages => (ages, 0))
  letI : IsProbabilityMeasure initialTimed :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  let K := timedCandidateKernel (ageCouplingRate cμ cν hazard)
    ageCouplingReset ageCouplingFlow (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov
    (ageCouplingRate cμ cν hazard) ageCouplingReset ageCouplingFlow
    (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  have hstrict := FinitePDMP.ae_homogeneousTrajectoryMeasureFrom_time_strictMono
    K initialTimed (ae_timedCandidateKernel_time_gt
      (ageCouplingRate cμ cν hazard) ageCouplingReset ageCouplingFlow
      (ageCouplingDominatingRate C H)
      (ageCouplingDominatingRate_pos C H hC hH)
      (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
        (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
      (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
        hhazardBounds)
      (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
      measurable_ageCouplingApplyMark measurable_ageCouplingFlow)
  simpa [ageCouplingTrajectoryMeasureFrom, timedTrajectoryMeasureFrom,
    K, initialTimed] using hstrict

/-- Candidate timestamps are locally finite also when the coupling starts
from an arbitrary probability coupling of the two initial ages. -/
theorem ae_ageCouplingTrajectoryMeasureFrom_nonexplosive
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ] :
    ∀ᵐ path ∂ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
        hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ,
      ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite := by
  let initialTimed : Measure (TimedState (ℝ × ℝ)) :=
    Γ.map (fun ages => (ages, 0))
  letI : IsProbabilityMeasure initialTimed :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  simpa [ageCouplingTrajectoryMeasureFrom, initialTimed] using
    ae_timedTrajectoryMeasureFrom_nonexplosive
      (ageCouplingRate cμ cν hazard) ageCouplingReset ageCouplingFlow
      (ageCouplingDominatingRate C H)
      (ageCouplingDominatingRate_pos C H hC hH)
      (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
        (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
      (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
        hhazardBounds)
      (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
      measurable_ageCouplingApplyMark measurable_ageCouplingFlow initialTimed

/-! ## Real-time interpolation -/

/-- Real-time interpolation of the post-candidate coupling skeleton.  On the
unique active candidate interval, both ages advance by the elapsed time. -/
noncomputable def ageCouplingRealTimeAges
    (path : ℕ → TimedState (ℝ × ℝ)) (t : ℝ) : ℝ × ℝ :=
  ∑' n : ℕ,
    if (path n).2 ≤ t ∧ t < (path (n + 1)).2 then
      ageCouplingFlow (path n).1 (t - (path n).2)
    else (0, 0)

theorem measurable_ageCouplingRealTimeAges :
    Measurable (fun pair : (ℕ → TimedState (ℝ × ℝ)) × ℝ =>
      ageCouplingRealTimeAges pair.1 pair.2) := by
  unfold ageCouplingRealTimeAges
  apply Measurable.tsum
  intro n
  have hn : Measurable
      (fun pair : (ℕ → TimedState (ℝ × ℝ)) × ℝ => (pair.1 n)) :=
    (measurable_pi_apply n).comp measurable_fst
  have hnext : Measurable
      (fun pair : (ℕ → TimedState (ℝ × ℝ)) × ℝ => (pair.1 (n + 1))) :=
    (measurable_pi_apply (n + 1)).comp measurable_fst
  have hset : MeasurableSet
      {pair : (ℕ → TimedState (ℝ × ℝ)) × ℝ |
        (pair.1 n).2 ≤ pair.2 ∧ pair.2 < (pair.1 (n + 1)).2} :=
    (measurableSet_le hn.snd measurable_snd).inter
      (measurableSet_lt measurable_snd hnext.snd)
  apply Measurable.ite hset
  · unfold ageCouplingFlow
    exact ((hn.fst.fst.add (measurable_snd.sub hn.snd)).prodMk
      (hn.fst.snd.add (measurable_snd.sub hn.snd)))
  · exact measurable_const

theorem measurable_ageCouplingRealTimeAges_fixed (t : ℝ) :
    Measurable (fun path : ℕ → TimedState (ℝ × ℝ) =>
      ageCouplingRealTimeAges path t) :=
  measurable_ageCouplingRealTimeAges.comp (measurable_id.prodMk measurable_const)

theorem ageCouplingRealTimeAges_eq_between
    (path : ℕ → TimedState (ℝ × ℝ))
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (t : ℝ) (hlower : (path n).2 ≤ t)
    (hupper : t < (path (n + 1)).2) :
    ageCouplingRealTimeAges path t =
      ageCouplingFlow (path n).1 (t - (path n).2) := by
  unfold ageCouplingRealTimeAges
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

theorem boundedAgeCost_realTime_eq_between
    (η : ℝ) (path : ℕ → TimedState (ℝ × ℝ))
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (t : ℝ) (hlower : (path n).2 ≤ t)
    (hupper : t < (path (n + 1)).2) :
    boundedAgeCost η (ageCouplingRealTimeAges path t).1
      (ageCouplingRealTimeAges path t).2 =
        boundedAgeCost η (path n).1.1 (path n).1.2 := by
  rw [ageCouplingRealTimeAges_eq_between path hstrict n t hlower hupper]
  exact ageCouplingFlow_preserves_cost η (t - (path n).2) (path n).1

noncomputable def ageCouplingRealTimeTrajectory
    (path : ℕ → TimedState (ℝ × ℝ)) : ℝ → ℝ × ℝ :=
  fun t => ageCouplingRealTimeAges path t

theorem measurable_ageCouplingRealTimeTrajectory :
    Measurable ageCouplingRealTimeTrajectory := by
  apply measurable_pi_iff.2
  intro t
  exact measurable_ageCouplingRealTimeAges_fixed t

/-- Probability law of the complete real-indexed coupling path. -/
noncomputable def ageCouplingRealTimeTrajectoryMeasureFrom
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ)) :
    Measure (ℝ → ℝ × ℝ) :=
  (ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard Γ).map
      ageCouplingRealTimeTrajectory

theorem ageCouplingRealTimeTrajectoryMeasureFrom_isProbability
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ] :
    IsProbabilityMeasure
      (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
        hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ) := by
  unfold ageCouplingRealTimeTrajectoryMeasureFrom
  letI := ageCouplingTrajectoryMeasureFrom_isProbability cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  exact Measure.isProbabilityMeasure_map
    measurable_ageCouplingRealTimeTrajectory.aemeasurable

/-- Pair law of a real-time coupling trajectory at a fixed physical time. -/
noncomputable def ageCouplingRealTimeMarginal
    (P : Measure (ℝ → ℝ × ℝ)) (t : ℝ) : Measure (ℝ × ℝ) :=
  P.map (fun path => path t)

theorem ageCouplingRealTimeMarginal_isProbability
    (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P] (t : ℝ) :
    IsProbabilityMeasure (ageCouplingRealTimeMarginal P t) := by
  unfold ageCouplingRealTimeMarginal
  exact Measure.isProbabilityMeasure_map (measurable_pi_apply t).aemeasurable

set_option maxHeartbeats 800000 in
/-- The real-time coupling has exactly the supplied coupling law at physical
time zero. -/
theorem ageCouplingRealTimeMarginal_zero
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ] :
    ageCouplingRealTimeMarginal
      (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
        hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ) 0 = Γ := by
  let P := ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  let initialTimed : Measure (TimedState (ℝ × ℝ)) :=
    Γ.map (fun ages => (ages, 0))
  have hzeroMap : P.map (fun path => path 0) = initialTimed := by
    simpa [P, initialTimed] using ageCouplingTrajectoryMeasureFrom_map_zero
      cμ cν hazard C H hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν
      hhazard Γ
  have hstrict : ∀ᵐ path ∂P, StrictMono (fun n => (path n).2) := by
    simpa [P] using ae_ageCouplingTrajectoryMeasureFrom_time_strictMono
      cμ cν hazard C H hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν
      hhazard Γ
  have htimeSet : MeasurableSet
      {state : TimedState (ℝ × ℝ) | state.2 = 0} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hzero : ∀ᵐ path ∂P, (path 0).2 = 0 := by
    change ∀ᵐ path ∂P, path 0 ∈ {state : TimedState (ℝ × ℝ) | state.2 = 0}
    apply (ae_map_iff (μ := P)
      ((measurable_pi_apply 0 : Measurable
        (fun path : ℕ → TimedState (ℝ × ℝ) => path 0)).aemeasurable)
      htimeSet).1
    rw [hzeroMap]
    apply (ae_map_iff (by fun_prop) htimeSet).2
    exact Filter.Eventually.of_forall fun _ages => rfl
  have heq : ∀ᵐ path ∂P,
      ageCouplingRealTimeAges path 0 = (path 0).1 := by
    filter_upwards [hstrict, hzero] with path hpath hz
    have hnext : 0 < (path 1).2 := by
      rw [← hz]
      exact hpath (Nat.zero_lt_one)
    have hbetween := ageCouplingRealTimeAges_eq_between path hpath 0 0
      (by simp [hz]) hnext
    simpa [ageCouplingFlow, hz] using hbetween
  change (P.map ageCouplingRealTimeTrajectory).map (fun path => path 0) = Γ
  rw [Measure.map_map (measurable_pi_apply 0)
    measurable_ageCouplingRealTimeTrajectory]
  change P.map (fun path => ageCouplingRealTimeAges path 0) = Γ
  rw [Measure.map_congr heq]
  calc
    P.map (fun path => (path 0).1) =
        (P.map (fun path => path 0)).map Prod.fst := by
      exact (Measure.map_map measurable_fst (measurable_pi_apply 0)).symm
    _ = initialTimed.map Prod.fst := by rw [hzeroMap]
    _ = Γ := by
      calc
        initialTimed.map Prod.fst = Γ.map (Prod.fst ∘ fun ages => (ages, 0)) := by
          dsimp [initialTimed]
          exact Measure.map_map measurable_fst (by fun_prop)
        _ = Γ.map id := by rfl
        _ = Γ := Measure.map_id

/-- First coordinate marginal of the real-time coupling law. -/
noncomputable def ageCouplingFirstMarginal
    (P : Measure (ℝ → ℝ × ℝ)) (t : ℝ) : Measure ℝ :=
  (ageCouplingRealTimeMarginal P t).map Prod.fst

/-- Second coordinate marginal of the real-time coupling law. -/
noncomputable def ageCouplingSecondMarginal
    (P : Measure (ℝ → ℝ × ℝ)) (t : ℝ) : Measure ℝ :=
  (ageCouplingRealTimeMarginal P t).map Prod.snd

theorem ageCouplingFirstMarginal_isProbability
    (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P] (t : ℝ) :
    IsProbabilityMeasure (ageCouplingFirstMarginal P t) := by
  letI : IsProbabilityMeasure (ageCouplingRealTimeMarginal P t) :=
    ageCouplingRealTimeMarginal_isProbability P t
  unfold ageCouplingFirstMarginal
  exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

theorem ageCouplingSecondMarginal_isProbability
    (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P] (t : ℝ) :
    IsProbabilityMeasure (ageCouplingSecondMarginal P t) := by
  letI : IsProbabilityMeasure (ageCouplingRealTimeMarginal P t) :=
    ageCouplingRealTimeMarginal_isProbability P t
  unfold ageCouplingSecondMarginal
  exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

/-- A real-time pair marginal is tautologically a coupling of its two
coordinate marginals. -/
theorem ageCouplingRealTimeMarginal_isAgeCoupling
    (P : Measure (ℝ → ℝ × ℝ)) (t : ℝ) :
    IsAgeCoupling (ageCouplingFirstMarginal P t)
      (ageCouplingSecondMarginal P t) (ageCouplingRealTimeMarginal P t) :=
  ⟨rfl, rfl⟩

/-- Expected bounded age cost at physical time `t`. -/
noncomputable def ageCouplingExpectedCost
    (η : ℝ) (P : Measure (ℝ → ℝ × ℝ)) (t : ℝ) : ℝ :=
  ageCouplingCost η (ageCouplingRealTimeMarginal P t)

theorem ageCouplingExpectedCost_zero
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ] :
    ageCouplingExpectedCost η
      (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
        hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ) 0 =
      ageCouplingCost η Γ := by
  unfold ageCouplingExpectedCost
  rw [ageCouplingRealTimeMarginal_zero cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard Γ]

theorem ageCouplingExpectedCost_nonneg
    (η : ℝ) (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (hη : 0 ≤ η) (t : ℝ) : 0 ≤ ageCouplingExpectedCost η P t := by
  letI : IsProbabilityMeasure (ageCouplingRealTimeMarginal P t) :=
    ageCouplingRealTimeMarginal_isProbability P t
  exact ageCouplingCost_nonneg η (ageCouplingRealTimeMarginal P t) hη

theorem ageCouplingExpectedCost_le_one
    (η : ℝ) (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (hη : 0 ≤ η) (t : ℝ) : ageCouplingExpectedCost η P t ≤ 1 := by
  let μ := ageCouplingRealTimeMarginal P t
  letI : IsProbabilityMeasure μ := ageCouplingRealTimeMarginal_isProbability P t
  have hcost : Integrable (fun p : ℝ × ℝ => boundedAgeCost η p.1 p.2) μ :=
    integrable_boundedAgeCost_pair η μ hη
  unfold ageCouplingExpectedCost ageCouplingCost
  change (∫ p, boundedAgeCost η p.1 p.2 ∂μ) ≤ 1
  calc
    (∫ p, boundedAgeCost η p.1 p.2 ∂μ) ≤ ∫ _p, (1 : ℝ) ∂μ := by
      apply integral_mono_ae hcost (integrable_const (1 : ℝ))
      exact ae_of_all _ fun p => boundedAgeCost_le_one η p.1 p.2
    _ = 1 := by simp

/-- The expected cost of any real-time coupling is an admissible upper bound
for the bounded Wasserstein distance between its two coordinate marginals. -/
theorem boundedAgeWasserstein_le_ageCouplingExpectedCost
    (η : ℝ) (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (μ ν : Measure ℝ) (t : ℝ) (hη : 0 ≤ η)
    (hcoupling : IsAgeCoupling μ ν (ageCouplingRealTimeMarginal P t)) :
    boundedAgeWasserstein η μ ν ≤ ageCouplingExpectedCost η P t := by
  letI : IsProbabilityMeasure (ageCouplingRealTimeMarginal P t) :=
    ageCouplingRealTimeMarginal_isProbability P t
  exact boundedAgeWasserstein_le_couplingCost η μ ν
    (ageCouplingRealTimeMarginal P t) hη
    ⟨hcoupling, by simp⟩

theorem ageCoupling_markStepExpectation_generator
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (Λ : ℝ)
    (state : TimedState (ℝ × ℝ)) (hΛ : Λ ≠ 0) :
    Λ * (markStepExpectation (ageCouplingRate cμ cν hazard)
        (timedReset ageCouplingReset) Λ state
        (fun timed => boundedAgeCost η timed.1.1 timed.1.2) -
          boundedAgeCost η state.1.1 state.1.2) =
      nonlinearAgeCouplingDrift η hazard (cμ state.2) (cν state.2)
        state.1.1 state.1.2 := by
  rw [markStepExpectation_generator]
  · rw [Fin.sum_univ_three]
    simp [ageCouplingRate, ageCouplingReset, timedReset,
      nonlinearAgeCouplingDrift, scalarCouplingDrift,
      multiplierMismatchDrift, firstResetChange, secondResetChange]
    ring
  · exact hΛ

/-- Exact one-candidate resolvent identity for the constructed common/excess
coupling.  The expected post-candidate cost is the exponential-flow average of
the current cost plus the nonlinear coupling drift divided by the dominating
Poisson rate. -/
theorem integral_ageCouplingCandidate_cost_eq_resolvent
    (η Λ : ℝ) (cμ cν hazard : ℝ → ℝ)
    (state : TimedState (ℝ × ℝ)) (hη : 0 ≤ η) (hΛ : 0 < Λ)
    (hcμ0 : ∀ t, 0 ≤ cμ t) (hcν0 : ∀ t, 0 ≤ cν t)
    (hhazard0 : ∀ a, 0 ≤ hazard a)
    (hbound : ∀ state,
      totalMarkRate (ageCouplingRate cμ cν hazard) state ≤ Λ)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) :
    ∫ next, boundedAgeCost η next.1.1 next.1.2
        ∂(timedCandidateKernel (ageCouplingRate cμ cν hazard) ageCouplingReset
          ageCouplingFlow Λ hΛ
          (ageCouplingRate_nonneg cμ cν hazard hcμ0 hcν0 hhazard0) hbound
          (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
          measurable_ageCouplingApplyMark measurable_ageCouplingFlow state) =
      ∫ flowed,
        (boundedAgeCost η flowed.1.1 flowed.1.2 +
          nonlinearAgeCouplingDrift η hazard (cμ flowed.2) (cν flowed.2)
            flowed.1.1 flowed.1.2 / Λ)
        ∂(exponentialFlowKernel (timedFlow ageCouplingFlow) Λ
          (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow) state) := by
  let rate := ageCouplingRate cμ cν hazard
  let reward : TimedState (ℝ × ℝ) → ℝ :=
    fun timed => boundedAgeCost η timed.1.1 timed.1.2
  let K := timedCandidateKernel rate ageCouplingReset ageCouplingFlow Λ hΛ
    (ageCouplingRate_nonneg cμ cν hazard hcμ0 hcν0 hhazard0) hbound
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov rate
    ageCouplingReset ageCouplingFlow Λ hΛ
    (ageCouplingRate_nonneg cμ cν hazard hcμ0 hcν0 hhazard0) hbound
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  letI : IsProbabilityMeasure (K state) := inferInstance
  have hreward : Measurable reward := by
    unfold reward boundedAgeCost
    fun_prop
  have hintegrable : Integrable reward (K state) := by
    apply Integrable.of_bound hreward.aestronglyMeasurable 1
    filter_upwards [] with timed
    rw [Real.norm_eq_abs, abs_of_nonneg (boundedAgeCost_nonneg hη)]
    exact boundedAgeCost_le_one _ _ _
  rw [show (∫ next, reward next ∂(K state)) =
      ∫ flowed, markStepExpectation rate (timedReset ageCouplingReset) Λ
        flowed reward ∂(exponentialFlowKernel (timedFlow ageCouplingFlow) Λ
          (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow) state) by
    exact integral_timedCandidateKernel_eq_integral_markStepExpectation rate
      ageCouplingReset ageCouplingFlow Λ hΛ
      (ageCouplingRate_nonneg cμ cν hazard hcμ0 hcν0 hhazard0) hbound
      (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
      measurable_ageCouplingApplyMark measurable_ageCouplingFlow reward hreward state
      hintegrable]
  apply integral_congr_ae
  filter_upwards [] with flowed
  have hgen := ageCoupling_markStepExpectation_generator η cμ cν hazard Λ
    flowed hΛ.ne'
  have hdiv :
      markStepExpectation rate (timedReset ageCouplingReset) Λ flowed reward -
          reward flowed =
        nonlinearAgeCouplingDrift η hazard (cμ flowed.2) (cν flowed.2)
          flowed.1.1 flowed.1.2 / Λ := by
    apply (eq_div_iff hΛ.ne').2
    simpa [rate, reward, mul_comm] using hgen
  change markStepExpectation rate (timedReset ageCouplingReset) Λ flowed reward = _
  dsimp [reward] at hdiv ⊢
  linarith

/-- The exponential deterministic flow preserves the bounded age distance
exactly, also after integration over its physical waiting time. -/
theorem integral_boundedAgeCost_exponentialFlowKernel
    (η Λ : ℝ) (state : TimedState (ℝ × ℝ)) (hΛ : 0 < Λ) :
    ∫ flowed, boundedAgeCost η flowed.1.1 flowed.1.2
        ∂(exponentialFlowKernel (timedFlow ageCouplingFlow) Λ
          (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow) state) =
      boundedAgeCost η state.1.1 state.1.2 := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  rw [exponentialFlowKernel_apply_eq_map _ Λ hΛ]
  rw [integral_map]
  · simp [timedFlow, ageCouplingFlow_preserves_cost]
  · exact (measurable_timedFlow ageCouplingFlow
      measurable_ageCouplingFlow).comp (measurable_const.prodMk measurable_id)
        |>.aemeasurable
  · exact (continuous_boundedAgeCost_pair η).measurable.comp measurable_fst
      |>.aestronglyMeasurable

private theorem abs_nonlinearAgeCouplingDrift_le_totalRate_pre
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (state : TimedState (ℝ × ℝ))
    (hη : 0 ≤ η) (hcμ : ∀ t, 0 ≤ cμ t) (hcν : ∀ t, 0 ≤ cν t)
    (hhazard : ∀ a, 0 ≤ hazard a) :
    |nonlinearAgeCouplingDrift η hazard (cμ state.2) (cν state.2)
        state.1.1 state.1.2| ≤
      totalMarkRate (ageCouplingRate cμ cν hazard) state := by
  have heq : nonlinearAgeCouplingDrift η hazard (cμ state.2) (cν state.2)
        state.1.1 state.1.2 =
      ∑ mark : AgeCouplingMark,
        ageCouplingRate cμ cν hazard state mark *
          (boundedAgeCost η (ageCouplingReset mark state.1).1
              (ageCouplingReset mark state.1).2 -
            boundedAgeCost η state.1.1 state.1.2) := by
    rw [Fin.sum_univ_three]
    norm_num [ageCouplingRate, ageCouplingReset, nonlinearAgeCouplingDrift,
      scalarCouplingDrift, multiplierMismatchDrift, firstResetChange,
      secondResetChange]
    ring
  rw [heq]
  calc
    |∑ mark : AgeCouplingMark,
        ageCouplingRate cμ cν hazard state mark *
          (boundedAgeCost η (ageCouplingReset mark state.1).1
              (ageCouplingReset mark state.1).2 -
            boundedAgeCost η state.1.1 state.1.2)| ≤
      ∑ mark : AgeCouplingMark,
        |ageCouplingRate cμ cν hazard state mark *
          (boundedAgeCost η (ageCouplingReset mark state.1).1
              (ageCouplingReset mark state.1).2 -
            boundedAgeCost η state.1.1 state.1.2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ mark : AgeCouplingMark, ageCouplingRate cμ cν hazard state mark := by
      apply Finset.sum_le_sum
      intro mark hmark
      have hr : 0 ≤ ageCouplingRate cμ cν hazard state mark :=
        ageCouplingRate_nonneg cμ cν hazard hcμ hcν hhazard state mark
      have hreset0 : 0 ≤ boundedAgeCost η (ageCouplingReset mark state.1).1
          (ageCouplingReset mark state.1).2 := boundedAgeCost_nonneg hη
      have hreset1 : boundedAgeCost η (ageCouplingReset mark state.1).1
          (ageCouplingReset mark state.1).2 ≤ 1 := boundedAgeCost_le_one _ _ _
      have hstate0 : 0 ≤ boundedAgeCost η state.1.1 state.1.2 :=
        boundedAgeCost_nonneg hη
      have hstate1 : boundedAgeCost η state.1.1 state.1.2 ≤ 1 :=
        boundedAgeCost_le_one _ _ _
      rw [abs_mul, abs_of_nonneg hr]
      have hdiff : |boundedAgeCost η (ageCouplingReset mark state.1).1
          (ageCouplingReset mark state.1).2 -
        boundedAgeCost η state.1.1 state.1.2| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      nlinarith
    _ = totalMarkRate (ageCouplingRate cμ cν hazard) state := rfl

/-- A pointwise negative drift margin gives a literal contraction estimate
for one constructed common/excess exponential candidate step. -/
theorem integral_ageCouplingCandidate_cost_le_of_drift
    (η Λ Δ : ℝ) (cμ cν hazard : ℝ → ℝ)
    (state : TimedState (ℝ × ℝ)) (hη : 0 ≤ η) (hΛ : 0 < Λ)
    (hcμ0 : ∀ t, 0 ≤ cμ t) (hcν0 : ∀ t, 0 ≤ cν t)
    (hhazard0 : ∀ a, 0 ≤ hazard a)
    (hbound : ∀ state,
      totalMarkRate (ageCouplingRate cμ cν hazard) state ≤ Λ)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (hcontract : ∀ flowed : TimedState (ℝ × ℝ),
      nonlinearAgeCouplingDrift η hazard (cμ flowed.2) (cν flowed.2)
          flowed.1.1 flowed.1.2 ≤
        -Δ * boundedAgeCost η flowed.1.1 flowed.1.2) :
    ∫ next, boundedAgeCost η next.1.1 next.1.2
        ∂(timedCandidateKernel (ageCouplingRate cμ cν hazard) ageCouplingReset
          ageCouplingFlow Λ hΛ
          (ageCouplingRate_nonneg cμ cν hazard hcμ0 hcν0 hhazard0) hbound
          (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
          measurable_ageCouplingApplyMark measurable_ageCouplingFlow state) ≤
      (1 - Δ / Λ) * boundedAgeCost η state.1.1 state.1.2 := by
  let flowK := exponentialFlowKernel (timedFlow ageCouplingFlow) Λ
    (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow)
  letI : IsMarkovKernel flowK := exponentialFlowKernel_isMarkov
    (timedFlow ageCouplingFlow) Λ hΛ
      (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow)
  letI : IsProbabilityMeasure (flowK state) := inferInstance
  rw [integral_ageCouplingCandidate_cost_eq_resolvent η Λ cμ cν hazard state
    hη hΛ hcμ0 hcν0 hhazard0 hbound hcμ hcν hhazard]
  let lhs : TimedState (ℝ × ℝ) → ℝ := fun flowed =>
    boundedAgeCost η flowed.1.1 flowed.1.2 +
      nonlinearAgeCouplingDrift η hazard (cμ flowed.2) (cν flowed.2)
        flowed.1.1 flowed.1.2 / Λ
  let rhs : TimedState (ℝ × ℝ) → ℝ := fun flowed =>
    (1 - Δ / Λ) * boundedAgeCost η flowed.1.1 flowed.1.2
  have hlhsMeas : Measurable lhs := by
    unfold lhs nonlinearAgeCouplingDrift multiplierMismatchDrift scalarCouplingDrift
      firstResetChange secondResetChange boundedAgeCost
    fun_prop
  have hlhsInt : Integrable lhs (flowK state) := by
    apply Integrable.of_bound hlhsMeas.aestronglyMeasurable 2
    filter_upwards [] with flowed
    have hdriftAbs := abs_nonlinearAgeCouplingDrift_le_totalRate_pre η cμ cν hazard
      flowed hη hcμ0 hcν0 hhazard0
    have hdriftBound : |nonlinearAgeCouplingDrift η hazard
        (cμ flowed.2) (cν flowed.2) flowed.1.1 flowed.1.2| ≤ Λ :=
      hdriftAbs.trans (hbound flowed)
    have hcost0 := boundedAgeCost_nonneg
      (a := flowed.1.1) (b := flowed.1.2) hη
    have hcost1 := boundedAgeCost_le_one η flowed.1.1 flowed.1.2
    rw [Real.norm_eq_abs]
    dsimp [lhs]
    calc
      |boundedAgeCost η flowed.1.1 flowed.1.2 +
          nonlinearAgeCouplingDrift η hazard (cμ flowed.2) (cν flowed.2)
            flowed.1.1 flowed.1.2 / Λ| ≤
        |boundedAgeCost η flowed.1.1 flowed.1.2| +
          |nonlinearAgeCouplingDrift η hazard (cμ flowed.2) (cν flowed.2)
            flowed.1.1 flowed.1.2 / Λ| := abs_add_le _ _
      _ ≤ 1 + 1 := by
        rw [abs_of_nonneg hcost0, abs_div, abs_of_pos hΛ]
        exact add_le_add hcost1 ((div_le_one hΛ).2 hdriftBound)
      _ = 2 := by norm_num
  have hrhsMeas : Measurable rhs := by
    unfold rhs boundedAgeCost
    fun_prop
  have hrhsInt : Integrable rhs (flowK state) := by
    apply Integrable.of_bound hrhsMeas.aestronglyMeasurable |1 - Δ / Λ|
    filter_upwards [] with flowed
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (boundedAgeCost_nonneg
        (a := flowed.1.1) (b := flowed.1.2) hη)]
    simpa using mul_le_mul_of_nonneg_left
      (boundedAgeCost_le_one η flowed.1.1 flowed.1.2)
      (abs_nonneg (1 - Δ / Λ))
  calc
    (∫ flowed, lhs flowed ∂flowK state) ≤ ∫ flowed, rhs flowed ∂flowK state := by
      apply integral_mono_ae hlhsInt hrhsInt
      filter_upwards [] with flowed
      have hc := hcontract flowed
      have hdiv := (div_le_div_iff_of_pos_right hΛ).2 hc
      dsimp [lhs, rhs]
      calc
        boundedAgeCost η flowed.1.1 flowed.1.2 +
            nonlinearAgeCouplingDrift η hazard (cμ flowed.2) (cν flowed.2)
              flowed.1.1 flowed.1.2 / Λ ≤
          boundedAgeCost η flowed.1.1 flowed.1.2 +
            (-Δ * boundedAgeCost η flowed.1.1 flowed.1.2) / Λ := by
              simpa [add_comm] using
                (add_le_add_left hdiv (boundedAgeCost η flowed.1.1 flowed.1.2))
        _ = (1 - Δ / Λ) * boundedAgeCost η flowed.1.1 flowed.1.2 := by ring
    _ = (1 - Δ / Λ) * boundedAgeCost η state.1.1 state.1.2 := by
      unfold rhs
      rw [integral_const_mul]
      rw [show (∫ flowed, boundedAgeCost η flowed.1.1 flowed.1.2 ∂flowK state) =
        boundedAgeCost η state.1.1 state.1.2 by
          exact integral_boundedAgeCost_exponentialFlowKernel η Λ state hΛ]

/-- With a common feedback multiplier, the reset-aware scalar hypothesis
gives an explicit contraction factor for the actual candidate kernel. -/
theorem integral_ageCouplingCandidate_cost_le_common_multiplier
    (η Λ c hminus hplus chi : ℝ) (hazard : ℝ → ℝ)
    (state : TimedState (ℝ × ℝ))
    (hη : 0 ≤ η) (hΛ : 0 < Λ) (hc : 0 ≤ c)
    (hhminus : 0 ≤ hminus)
    (hhazard : Continuous hazard)
    (hhazardBounds : ∀ a, hazard a ∈ Set.Icc hminus hplus)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hbound : ∀ state,
      totalMarkRate (ageCouplingRate (fun _ => c) (fun _ => c) hazard) state ≤ Λ) :
    ∫ next, boundedAgeCost η next.1.1 next.1.2
        ∂(timedCandidateKernel
          (ageCouplingRate (fun _ => c) (fun _ => c) hazard)
          ageCouplingReset ageCouplingFlow Λ hΛ
          (ageCouplingRate_nonneg (fun _ => c) (fun _ => c) hazard
            (fun _ => hc) (fun _ => hc)
            (fun a => hhminus.trans (hhazardBounds a).1)) hbound
          (measurable_ageCouplingRate (fun _ => c) (fun _ => c) hazard
            continuous_const continuous_const hhazard)
          measurable_ageCouplingApplyMark measurable_ageCouplingFlow state) ≤
      (1 - (c * (hminus - chi)) / Λ) *
        boundedAgeCost η state.1.1 state.1.2 := by
  apply integral_ageCouplingCandidate_cost_le_of_drift η Λ
    (c * (hminus - chi)) (fun _ => c) (fun _ => c) hazard state
    hη hΛ (fun _ => hc) (fun _ => hc)
    (fun a => hhminus.trans (hhazardBounds a).1) hbound
    continuous_const continuous_const hhazard
  intro flowed
  have hbase := nonlinearAgeCouplingDrift_le η hplus c c hazard
    flowed.1.1 flowed.1.2 hη (by simpa using hc)
    (hhminus.trans (hhazardBounds flowed.1.1).1)
    (hhminus.trans (hhazardBounds flowed.1.2).1)
    (hhazardBounds flowed.1.1).2 (hhazardBounds flowed.1.2).2
  have hscalar := scalarCouplingDriftBound_le η hminus chi hazard
    flowed.1.1 flowed.1.2 hη (hhazardBounds flowed.1.1).1
    (hhazardBounds flowed.1.2).1 (hexcess flowed.1.1 flowed.1.2)
  have hmul := mul_le_mul_of_nonneg_left hscalar hc
  calc
    nonlinearAgeCouplingDrift η hazard c c flowed.1.1 flowed.1.2 ≤
        c * scalarCouplingDriftBound η hazard flowed.1.1 flowed.1.2 := by
      simpa using hbase
    _ ≤ c * (-(hminus - chi) *
        boundedAgeCost η flowed.1.1 flowed.1.2) := hmul
    _ = -(c * (hminus - chi)) *
        boundedAgeCost η flowed.1.1 flowed.1.2 := by ring

/-- Any one-candidate real-valued contraction estimate for the bounded age
cost iterates geometrically.  In particular, applying this theorem with
`integral_ageCouplingCandidate_cost_le_common_multiplier` gives the exact
candidate-index contraction for the constructed common/excess PDMP. -/
theorem lintegral_boundedAgeCost_kernel_pow_le
    (K : Kernel (TimedState (ℝ × ℝ)) (TimedState (ℝ × ℝ)))
    [IsMarkovKernel K] (η q : ℝ) (hη : 0 ≤ η) (hq : 0 ≤ q)
    (hstep : ∀ state,
      ∫ next, boundedAgeCost η next.1.1 next.1.2 ∂(K state) ≤
        q * boundedAgeCost η state.1.1 state.1.2)
    (n : ℕ) (state : TimedState (ℝ × ℝ)) :
    ∫⁻ next, ENNReal.ofReal (boundedAgeCost η next.1.1 next.1.2)
        ∂((K ^ n) state) ≤
      ENNReal.ofReal q ^ n *
        ENNReal.ofReal (boundedAgeCost η state.1.1 state.1.2) := by
  let costR : TimedState (ℝ × ℝ) → ℝ :=
    fun timed => boundedAgeCost η timed.1.1 timed.1.2
  let costE : TimedState (ℝ × ℝ) → ENNReal :=
    fun timed => ENNReal.ofReal (costR timed)
  have hcostRMeas : Measurable costR := by
    unfold costR boundedAgeCost
    fun_prop
  have hcostEMeas : Measurable costE :=
    ENNReal.measurable_ofReal.comp hcostRMeas
  apply lintegral_kernel_pow_le K costE hcostEMeas (ENNReal.ofReal q)
  intro current
  letI : IsProbabilityMeasure (K current) := inferInstance
  have hcostInt : Integrable costR (K current) := by
    apply Integrable.of_bound hcostRMeas.aestronglyMeasurable 1
    filter_upwards [] with timed
    rw [Real.norm_eq_abs, abs_of_nonneg (boundedAgeCost_nonneg hη)]
    exact boundedAgeCost_le_one _ _ _
  calc
    (∫⁻ next, costE next ∂(K current)) =
        ENNReal.ofReal (∫ next, costR next ∂(K current)) := by
      exact (ofReal_integral_eq_lintegral_ofReal hcostInt
        (ae_of_all _ fun timed => boundedAgeCost_nonneg hη)).symm
    _ ≤ ENNReal.ofReal (q * costR current) :=
      ENNReal.ofReal_le_ofReal (hstep current)
    _ = ENNReal.ofReal q * costE current := ENNReal.ofReal_mul hq

/-- Real-valued form of the geometric candidate-index estimate. -/
theorem integral_boundedAgeCost_kernel_pow_le
    (K : Kernel (TimedState (ℝ × ℝ)) (TimedState (ℝ × ℝ)))
    [IsMarkovKernel K] (η q : ℝ) (hη : 0 ≤ η) (hq : 0 ≤ q)
    (hstep : ∀ state,
      ∫ next, boundedAgeCost η next.1.1 next.1.2 ∂(K state) ≤
        q * boundedAgeCost η state.1.1 state.1.2)
    (n : ℕ) (state : TimedState (ℝ × ℝ)) :
    ∫ next, boundedAgeCost η next.1.1 next.1.2 ∂((K ^ n) state) ≤
      q ^ n * boundedAgeCost η state.1.1 state.1.2 := by
  let costR : TimedState (ℝ × ℝ) → ℝ :=
    fun timed ↦ boundedAgeCost η timed.1.1 timed.1.2
  have hmarkovPow : IsMarkovKernel (K ^ n) := by
    induction n with
    | zero =>
        change IsMarkovKernel (Kernel.id :
          Kernel (TimedState (ℝ × ℝ)) (TimedState (ℝ × ℝ)))
        infer_instance
    | succ n ih =>
        rw [pow_succ]
        change IsMarkovKernel ((K ^ n) ∘ₖ K)
        infer_instance
  letI : IsMarkovKernel (K ^ n) := hmarkovPow
  have hcostMeas : Measurable costR := by
    unfold costR boundedAgeCost
    fun_prop
  have hcostInt : Integrable costR ((K ^ n) state) := by
    apply Integrable.of_bound hcostMeas.aestronglyMeasurable 1
    filter_upwards [] with timed
    rw [Real.norm_eq_abs, abs_of_nonneg (boundedAgeCost_nonneg hη)]
    exact boundedAgeCost_le_one _ _ _
  have hlin := lintegral_boundedAgeCost_kernel_pow_le K η q hη hq
    hstep n state
  have hleft : ENNReal.ofReal (∫ next, costR next ∂((K ^ n) state)) =
      ∫⁻ next, ENNReal.ofReal (costR next) ∂((K ^ n) state) :=
    ofReal_integral_eq_lintegral_ofReal hcostInt
      (ae_of_all _ fun timed ↦ boundedAgeCost_nonneg hη)
  have hright : ENNReal.ofReal
      (q ^ n * boundedAgeCost η state.1.1 state.1.2) =
      ENNReal.ofReal q ^ n *
        ENNReal.ofReal (boundedAgeCost η state.1.1 state.1.2) := by
    rw [ENNReal.ofReal_mul (pow_nonneg hq n), ENNReal.ofReal_pow hq]
  rw [← hleft, ← hright] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (pow_nonneg hq n) (boundedAgeCost_nonneg hη))).1 hlin

/-- Exact algebraic Poissonization of a one-candidate contraction.  This
mixes the powers `K^n` with Poisson weights and does not assume a Dynkin
identity.  When `K` itself contains exponential holding gaps, an additional
identification theorem is required before this mixture can be called the
fixed-physical-time law of the interpolated trajectory. -/
theorem poissonized_boundedAgeCost_decay
    (K : Kernel (TimedState (ℝ × ℝ)) (TimedState (ℝ × ℝ)))
    [IsMarkovKernel K] (η Λ δ t : ℝ)
    (hη : 0 ≤ η) (hΛ : 0 < Λ) (hδ : 0 ≤ δ)
    (hδΛ : δ ≤ Λ) (ht : 0 ≤ t)
    (hstep : ∀ state,
      ∫ next, boundedAgeCost η next.1.1 next.1.2 ∂(K state) ≤
        (1 - δ / Λ) * boundedAgeCost η state.1.1 state.1.2)
    (state : TimedState (ℝ × ℝ)) :
    let r : NNReal := ⟨Λ * t, mul_nonneg hΛ.le ht⟩
    ∫ n : ℕ,
        (∫ next, boundedAgeCost η next.1.1 next.1.2 ∂((K ^ n) state))
      ∂(poissonMeasure r) ≤
        Real.exp (-δ * t) * boundedAgeCost η state.1.1 state.1.2 := by
  dsimp only
  apply poissonized_candidate_contraction Λ t δ
    (boundedAgeCost η state.1.1 state.1.2) hΛ ht hδ hδΛ
    (boundedAgeCost_nonneg hη)
  · intro n
    exact integral_nonneg_of_ae
      (ae_of_all _ fun next ↦ boundedAgeCost_nonneg hη)
  · intro n
    have hq : 0 ≤ 1 - δ / Λ := by
      rw [sub_nonneg, div_le_one hΛ]
      exact hδΛ
    exact integral_boundedAgeCost_kernel_pow_le K η (1 - δ / Λ)
      hη hq hstep n state

/-- The algebraic Poissonized contraction also holds after averaging over an
arbitrary probability-distributed initial coupling. -/
theorem integral_poissonized_boundedAgeCost_decay
    (K : Kernel (TimedState (ℝ × ℝ)) (TimedState (ℝ × ℝ)))
    [IsMarkovKernel K] (initial : Measure (TimedState (ℝ × ℝ)))
    [IsProbabilityMeasure initial] (η Λ δ t : ℝ)
    (hη : 0 ≤ η) (hΛ : 0 < Λ) (hδ : 0 ≤ δ)
    (hδΛ : δ ≤ Λ) (ht : 0 ≤ t)
    (hstep : ∀ state,
      ∫ next, boundedAgeCost η next.1.1 next.1.2 ∂(K state) ≤
        (1 - δ / Λ) * boundedAgeCost η state.1.1 state.1.2) :
    let r : NNReal := ⟨Λ * t, mul_nonneg hΛ.le ht⟩
    ∫ state,
        (∫ n : ℕ,
          (∫ next, boundedAgeCost η next.1.1 next.1.2 ∂((K ^ n) state))
          ∂(poissonMeasure r)) ∂initial ≤
      Real.exp (-δ * t) *
        ∫ state, boundedAgeCost η state.1.1 state.1.2 ∂initial := by
  dsimp only
  let r : NNReal := ⟨Λ * t, mul_nonneg hΛ.le ht⟩
  let cost : TimedState (ℝ × ℝ) → ℝ :=
    fun state ↦ boundedAgeCost η state.1.1 state.1.2
  let mixed : TimedState (ℝ × ℝ) → ℝ := fun state ↦
    ∫ n : ℕ, (∫ next, cost next ∂((K ^ n) state)) ∂(poissonMeasure r)
  have hpowMarkov (n : ℕ) : IsMarkovKernel (K ^ n) := by
    induction n with
    | zero =>
        change IsMarkovKernel (Kernel.id :
          Kernel (TimedState (ℝ × ℝ)) (TimedState (ℝ × ℝ)))
        infer_instance
    | succ n ih =>
        rw [pow_succ]
        change IsMarkovKernel ((K ^ n) ∘ₖ K)
        infer_instance
  have hcostMeas : Measurable cost := by
    unfold cost boundedAgeCost
    fun_prop
  have hinnerMeas (n : ℕ) : Measurable
      (fun state ↦ ∫ next, cost next ∂((K ^ n) state)) := by
    letI : IsMarkovKernel (K ^ n) := hpowMarkov n
    exact hcostMeas.stronglyMeasurable.integral_kernel.measurable
  have hmixedMeas : Measurable mixed := by
    have heq : mixed = fun state ↦
        ∑' n : ℕ,
          (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
            (∫ next, cost next ∂((K ^ n) state)) := by
      funext state
      unfold mixed
      rw [integral_poissonMeasure]
      simp only [smul_eq_mul]
    rw [heq]
    exact Measurable.tsum fun n ↦ measurable_const.mul (hinnerMeas n)
  have hcostInt : Integrable cost initial := by
    apply Integrable.of_bound hcostMeas.aestronglyMeasurable 1
    filter_upwards [] with state
    rw [Real.norm_eq_abs, abs_of_nonneg (boundedAgeCost_nonneg hη)]
    exact boundedAgeCost_le_one _ _ _
  have hmixed0 (state : TimedState (ℝ × ℝ)) : 0 ≤ mixed state := by
    unfold mixed
    exact integral_nonneg_of_ae (ae_of_all _ fun n ↦
      integral_nonneg_of_ae
        (ae_of_all _ fun next ↦ boundedAgeCost_nonneg hη))
  have hpoint (state : TimedState (ℝ × ℝ)) :
      mixed state ≤ Real.exp (-δ * t) * cost state := by
    unfold mixed cost
    exact poissonized_boundedAgeCost_decay K η Λ δ t hη hΛ hδ hδΛ ht
      hstep state
  have hexp0 : 0 ≤ Real.exp (-δ * t) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-δ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hδ ht]
  have hmixedInt : Integrable mixed initial := by
    apply Integrable.of_bound hmixedMeas.aestronglyMeasurable 1
    filter_upwards [] with state
    rw [Real.norm_eq_abs, abs_of_nonneg (hmixed0 state)]
    exact (hpoint state).trans <| by
      unfold cost
      exact mul_le_one₀ hexp1 (boundedAgeCost_nonneg hη)
        (boundedAgeCost_le_one η state.1.1 state.1.2)
  have hrhsInt : Integrable
      (fun state ↦ Real.exp (-δ * t) * cost state) initial :=
    hcostInt.const_mul _
  change (∫ state, mixed state ∂initial) ≤
    Real.exp (-δ * t) * ∫ state, cost state ∂initial
  calc
    (∫ state, mixed state ∂initial) ≤
        ∫ state, Real.exp (-δ * t) * cost state ∂initial :=
      integral_mono_ae hmixedInt hrhsInt (ae_of_all _ hpoint)
    _ = Real.exp (-δ * t) * ∫ state, cost state ∂initial := by
      rw [integral_const_mul]

/-- A probability coupling whose expected cost is stationary for a strictly
contractive candidate kernel is concentrated on the diagonal.  This is a
discrete semigroup uniqueness theorem and needs neither an optimizer nor a
continuous-time Dynkin identity. -/
theorem ae_age_eq_of_stationary_candidate_contraction
    (K : Kernel (TimedState (ℝ × ℝ)) (TimedState (ℝ × ℝ)))
    [IsMarkovKernel K] (initial : Measure (TimedState (ℝ × ℝ)))
    [IsProbabilityMeasure initial] (η q : ℝ)
    (hη : 0 < η) (hq1 : q < 1)
    (hstep : ∀ state,
      ∫ next, boundedAgeCost η next.1.1 next.1.2 ∂(K state) ≤
        q * boundedAgeCost η state.1.1 state.1.2)
    (hstationaryCost :
      ∫ state, (∫ next, boundedAgeCost η next.1.1 next.1.2 ∂(K state))
          ∂initial =
        ∫ state, boundedAgeCost η state.1.1 state.1.2 ∂initial) :
    ∀ᵐ state ∂initial, state.1.1 = state.1.2 := by
  let cost : TimedState (ℝ × ℝ) → ℝ :=
    fun state ↦ boundedAgeCost η state.1.1 state.1.2
  let nextCost : TimedState (ℝ × ℝ) → ℝ :=
    fun state ↦ ∫ next, cost next ∂(K state)
  have hcostMeas : Measurable cost := by
    unfold cost boundedAgeCost
    fun_prop
  have hnextMeas : Measurable nextCost := by
    unfold nextCost
    exact hcostMeas.stronglyMeasurable.integral_kernel.measurable
  have hcostInt : Integrable cost initial := by
    apply Integrable.of_bound hcostMeas.aestronglyMeasurable 1
    filter_upwards [] with state
    rw [Real.norm_eq_abs, abs_of_nonneg (boundedAgeCost_nonneg hη.le)]
    exact boundedAgeCost_le_one _ _ _
  have hnextInt : Integrable nextCost initial := by
    apply Integrable.of_bound hnextMeas.aestronglyMeasurable 1
    filter_upwards [] with state
    have hnonneg : 0 ≤ nextCost state := by
      unfold nextCost cost
      exact integral_nonneg_of_ae
        (ae_of_all _ fun next ↦ boundedAgeCost_nonneg hη.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact (hstep state).trans <| by
      exact mul_le_one₀ hq1.le (boundedAgeCost_nonneg hη.le)
        (boundedAgeCost_le_one η state.1.1 state.1.2)
  have hqCostInt : Integrable (fun state ↦ q * cost state) initial :=
    hcostInt.const_mul q
  have hintegrated : (∫ state, nextCost state ∂initial) ≤
      q * ∫ state, cost state ∂initial := by
    calc
      (∫ state, nextCost state ∂initial) ≤
          ∫ state, q * cost state ∂initial := by
        exact integral_mono_ae hnextInt hqCostInt
          (ae_of_all _ fun state ↦ hstep state)
      _ = q * ∫ state, cost state ∂initial := by
        rw [integral_const_mul]
  have hcostNonneg : 0 ≤ ∫ state, cost state ∂initial :=
    integral_nonneg_of_ae
      (ae_of_all _ fun state ↦ boundedAgeCost_nonneg hη.le)
  have hcostZero : ∫ state, cost state ∂initial = 0 := by
    change (∫ state, nextCost state ∂initial) = _ at hstationaryCost
    rw [hstationaryCost] at hintegrated
    nlinarith
  have hzero : ∀ᵐ state ∂initial, cost state = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun state ↦ boundedAgeCost_nonneg hη.le) hcostInt).mp
        hcostZero
  filter_upwards [hzero] with state hstate
  unfold cost boundedAgeCost at hstate
  by_cases hsmall : η * |state.1.1 - state.1.2| ≤ 1
  · rw [min_eq_right hsmall] at hstate
    have habs : |state.1.1 - state.1.2| = 0 :=
      (mul_eq_zero.mp hstate).resolve_left hη.ne'
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · rw [min_eq_left (le_of_not_ge hsmall)] at hstate
    norm_num at hstate

/-- Almost-sure equality of the two age coordinates identifies their
pushforward laws. -/
theorem age_marginals_eq_of_ae_age_eq
    (initial : Measure (TimedState (ℝ × ℝ)))
    (hdiag : ∀ᵐ state ∂initial, state.1.1 = state.1.2) :
    initial.map (fun state ↦ state.1.1) =
      initial.map (fun state ↦ state.1.2) := by
  exact Measure.map_congr hdiag

/-- Measure-level stationary rigidity: a coupling law whose expected cost
is stationary for a strictly contractive candidate kernel has identical age
marginals. -/
theorem age_marginals_eq_of_stationary_candidate_contraction
    (K : Kernel (TimedState (ℝ × ℝ)) (TimedState (ℝ × ℝ)))
    [IsMarkovKernel K] (initial : Measure (TimedState (ℝ × ℝ)))
    [IsProbabilityMeasure initial] (η q : ℝ)
    (hη : 0 < η) (hq1 : q < 1)
    (hstep : ∀ state,
      ∫ next, boundedAgeCost η next.1.1 next.1.2 ∂(K state) ≤
        q * boundedAgeCost η state.1.1 state.1.2)
    (hstationaryCost :
      ∫ state, (∫ next, boundedAgeCost η next.1.1 next.1.2 ∂(K state))
          ∂initial =
        ∫ state, boundedAgeCost η state.1.1 state.1.2 ∂initial) :
    initial.map (fun state ↦ state.1.1) =
      initial.map (fun state ↦ state.1.2) := by
  apply age_marginals_eq_of_ae_age_eq
  exact ae_age_eq_of_stationary_candidate_contraction K initial η q hη hq1
    hstep hstationaryCost

/-- Exponential Poissonized-kernel estimate for the constructed homogeneous
common/excess candidate kernel with a common feedback multiplier. -/
theorem poissonized_ageCouplingCandidate_cost_le_common_multiplier
    (η Λ c hminus hplus chi t : ℝ) (hazard : ℝ → ℝ)
    (state : TimedState (ℝ × ℝ))
    (hη : 0 ≤ η) (hΛ : 0 < Λ) (hc : 0 ≤ c)
    (hhminus : 0 ≤ hminus) (hgap : 0 ≤ hminus - chi)
    (hmargin : c * (hminus - chi) ≤ Λ) (ht : 0 ≤ t)
    (hhazard : Continuous hazard)
    (hhazardBounds : ∀ a, hazard a ∈ Set.Icc hminus hplus)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hbound : ∀ state,
      totalMarkRate (ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard) state ≤ Λ) :
    let K := timedCandidateKernel
      (ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard)
      ageCouplingReset ageCouplingFlow Λ hΛ
      (ageCouplingRate_nonneg (fun _ ↦ c) (fun _ ↦ c) hazard
        (fun _ ↦ hc) (fun _ ↦ hc)
        (fun a ↦ hhminus.trans (hhazardBounds a).1)) hbound
      (measurable_ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard
        continuous_const continuous_const hhazard)
      measurable_ageCouplingApplyMark measurable_ageCouplingFlow
    let r : NNReal := ⟨Λ * t, mul_nonneg hΛ.le ht⟩
    ∫ n : ℕ,
        (∫ next, boundedAgeCost η next.1.1 next.1.2 ∂((K ^ n) state))
      ∂(poissonMeasure r) ≤
        Real.exp (-(c * (hminus - chi)) * t) *
          boundedAgeCost η state.1.1 state.1.2 := by
  dsimp only
  let K := timedCandidateKernel
    (ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard)
    ageCouplingReset ageCouplingFlow Λ hΛ
    (ageCouplingRate_nonneg (fun _ ↦ c) (fun _ ↦ c) hazard
      (fun _ ↦ hc) (fun _ ↦ hc)
      (fun a ↦ hhminus.trans (hhazardBounds a).1)) hbound
    (measurable_ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard
      continuous_const continuous_const hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov
    (ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard)
    ageCouplingReset ageCouplingFlow Λ hΛ
    (ageCouplingRate_nonneg (fun _ ↦ c) (fun _ ↦ c) hazard
      (fun _ ↦ hc) (fun _ ↦ hc)
      (fun a ↦ hhminus.trans (hhazardBounds a).1)) hbound
    (measurable_ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard
      continuous_const continuous_const hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  apply poissonized_boundedAgeCost_decay K η Λ (c * (hminus - chi)) t
    hη hΛ (mul_nonneg hc hgap) hmargin ht
  intro current
  exact integral_ageCouplingCandidate_cost_le_common_multiplier
    η Λ c hminus hplus chi hazard current hη hΛ hc hhminus
    hhazard hhazardBounds hexcess hbound

/-- Probability-distributed initial-state version of the constructed
homogeneous common/excess Poissonized-kernel estimate.  Identifying this
mixture with the fixed-time real trajectory remains a separate theorem. -/
theorem integral_poissonized_ageCouplingCandidate_cost_le_common_multiplier
    (η Λ c hminus hplus chi t : ℝ) (hazard : ℝ → ℝ)
    (initial : Measure (TimedState (ℝ × ℝ))) [IsProbabilityMeasure initial]
    (hη : 0 ≤ η) (hΛ : 0 < Λ) (hc : 0 ≤ c)
    (hhminus : 0 ≤ hminus) (hgap : 0 ≤ hminus - chi)
    (hmargin : c * (hminus - chi) ≤ Λ) (ht : 0 ≤ t)
    (hhazard : Continuous hazard)
    (hhazardBounds : ∀ a, hazard a ∈ Set.Icc hminus hplus)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hbound : ∀ state,
      totalMarkRate (ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard) state ≤ Λ) :
    let K := timedCandidateKernel
      (ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard)
      ageCouplingReset ageCouplingFlow Λ hΛ
      (ageCouplingRate_nonneg (fun _ ↦ c) (fun _ ↦ c) hazard
        (fun _ ↦ hc) (fun _ ↦ hc)
        (fun a ↦ hhminus.trans (hhazardBounds a).1)) hbound
      (measurable_ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard
        continuous_const continuous_const hhazard)
      measurable_ageCouplingApplyMark measurable_ageCouplingFlow
    let r : NNReal := ⟨Λ * t, mul_nonneg hΛ.le ht⟩
    ∫ state,
        (∫ n : ℕ,
          (∫ next, boundedAgeCost η next.1.1 next.1.2 ∂((K ^ n) state))
          ∂(poissonMeasure r)) ∂initial ≤
      Real.exp (-(c * (hminus - chi)) * t) *
        ∫ state, boundedAgeCost η state.1.1 state.1.2 ∂initial := by
  dsimp only
  let K := timedCandidateKernel
    (ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard)
    ageCouplingReset ageCouplingFlow Λ hΛ
    (ageCouplingRate_nonneg (fun _ ↦ c) (fun _ ↦ c) hazard
      (fun _ ↦ hc) (fun _ ↦ hc)
      (fun a ↦ hhminus.trans (hhazardBounds a).1)) hbound
    (measurable_ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard
      continuous_const continuous_const hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov
    (ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard)
    ageCouplingReset ageCouplingFlow Λ hΛ
    (ageCouplingRate_nonneg (fun _ ↦ c) (fun _ ↦ c) hazard
      (fun _ ↦ hc) (fun _ ↦ hc)
      (fun a ↦ hhminus.trans (hhazardBounds a).1)) hbound
    (measurable_ageCouplingRate (fun _ ↦ c) (fun _ ↦ c) hazard
      continuous_const continuous_const hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  apply integral_poissonized_boundedAgeCost_decay K initial η Λ
    (c * (hminus - chi)) t hη hΛ (mul_nonneg hc hgap) hmargin ht
  intro current
  exact integral_ageCouplingCandidate_cost_le_common_multiplier
    η Λ c hminus hplus chi hazard current hη hΛ hc hhminus
    hhazard hhazardBounds hexcess hbound

theorem nonlinearAgeCouplingDrift_eq_rate_sum
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (state : TimedState (ℝ × ℝ)) :
    nonlinearAgeCouplingDrift η hazard (cμ state.2) (cν state.2)
        state.1.1 state.1.2 =
      ∑ mark : AgeCouplingMark,
        ageCouplingRate cμ cν hazard state mark *
          (boundedAgeCost η (ageCouplingReset mark state.1).1
              (ageCouplingReset mark state.1).2 -
            boundedAgeCost η state.1.1 state.1.2) := by
  rw [Fin.sum_univ_three]
  norm_num [ageCouplingRate, ageCouplingReset, nonlinearAgeCouplingDrift,
    scalarCouplingDrift, multiplierMismatchDrift, firstResetChange,
    secondResetChange]
  ring

theorem continuous_nonlinearAgeCouplingDrift_pair
    (η cμ cν : ℝ) (hazard : ℝ → ℝ) (hhazard : Continuous hazard) :
    Continuous (fun p : ℝ × ℝ =>
      nonlinearAgeCouplingDrift η hazard cμ cν p.1 p.2) := by
  unfold nonlinearAgeCouplingDrift multiplierMismatchDrift scalarCouplingDrift
    firstResetChange secondResetChange boundedAgeCost
  fun_prop

theorem abs_nonlinearAgeCouplingDrift_le_totalRate
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (state : TimedState (ℝ × ℝ))
    (hη : 0 ≤ η) (hcμ : ∀ t, 0 ≤ cμ t) (hcν : ∀ t, 0 ≤ cν t)
    (hhazard : ∀ a, 0 ≤ hazard a) :
    |nonlinearAgeCouplingDrift η hazard (cμ state.2) (cν state.2)
        state.1.1 state.1.2| ≤
      totalMarkRate (ageCouplingRate cμ cν hazard) state :=
  abs_nonlinearAgeCouplingDrift_le_totalRate_pre η cμ cν hazard state
    hη hcμ hcν hhazard

/-- One candidate step satisfies the exact manuscript drift estimate.  The
quantity `W` is the current expected coupling cost; it remains outside the
pointwise state because its feedback mismatch is a law-level quantity. -/
theorem ageCoupling_markStepExpectation_le_margin
    (η rho hminus hplus ell chi W M N Λ : ℝ) (k : ℕ)
    (hazard : ℝ → ℝ) (state : TimedState (ℝ × ℝ))
    (hΛ : 0 < Λ) (hη : 0 ≤ η) (hrho : 0 < rho)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hM : M ∈ Set.Icc hminus hplus) (hN : N ∈ Set.Icc hminus hplus)
    (ha0 : 0 ≤ hazard state.1.1) (hb0 : 0 ≤ hazard state.1.2)
    (ha : hminus ≤ hazard state.1.1) (hb : hminus ≤ hazard state.1.2)
    (haUpper : hazard state.1.1 ≤ hplus)
    (hbUpper : hazard state.1.2 ≤ hplus)
    (hexcess : positiveResetExcess η hazard state.1.1 state.1.2 ≤
      chi * boundedAgeCost η state.1.1 state.1.2)
    (hmeanMismatch : |M - N| ≤ ell * W) :
    markStepExpectation
        (ageCouplingRate (fun _ => feedbackPower rho k M)
          (fun _ => feedbackPower rho k N) hazard)
        (timedReset ageCouplingReset) Λ state
        (fun timed => boundedAgeCost η timed.1.1 timed.1.2) ≤
      boundedAgeCost η state.1.1 state.1.2 +
        (-feedbackPower rho k hminus * (hminus - chi) *
            boundedAgeCost η state.1.1 state.1.2 +
          hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W) / Λ := by
  have hgen := ageCoupling_markStepExpectation_generator η
    (fun _ => feedbackPower rho k M) (fun _ => feedbackPower rho k N)
    hazard Λ state hΛ.ne'
  have hdrift := nonlinearAgeCouplingDrift_le_margin_explicit η rho hminus
    hplus ell chi W M N k hazard state.1.1 state.1.2 hη hrho hhminus
    hhplus hgap hM hN ha0 hb0 ha hb haUpper hbUpper hexcess hmeanMismatch
  have hscaled :
      Λ * (markStepExpectation
          (ageCouplingRate (fun _ => feedbackPower rho k M)
            (fun _ => feedbackPower rho k N) hazard)
          (timedReset ageCouplingReset) Λ state
          (fun timed => boundedAgeCost η timed.1.1 timed.1.2) -
            boundedAgeCost η state.1.1 state.1.2) ≤
        -feedbackPower rho k hminus * (hminus - chi) *
            boundedAgeCost η state.1.1 state.1.2 +
          hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W := by
    rw [hgen]
    exact hdrift
  have hdiv :
      markStepExpectation
          (ageCouplingRate (fun _ => feedbackPower rho k M)
            (fun _ => feedbackPower rho k N) hazard)
          (timedReset ageCouplingReset) Λ state
          (fun timed => boundedAgeCost η timed.1.1 timed.1.2) -
            boundedAgeCost η state.1.1 state.1.2 ≤
        (-feedbackPower rho k hminus * (hminus - chi) *
            boundedAgeCost η state.1.1 state.1.2 +
          hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W) / Λ := by
    rw [le_div_iff₀ hΛ]
    simpa [mul_comm] using hscaled
  linarith

end

end Renewal.AgePDE
