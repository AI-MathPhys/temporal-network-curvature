import Renewal.AgePDETimeDependentDynkin

/-!
# Timestamp-aware jump compensation for the scalar renewal PDMP

The backward observable used in weak uniqueness depends on physical time.
This module lifts the one-candidate uniformization identity from an age-only
reward to a reward `test age time`.  Since reset marks preserve the
timestamp, the ordinary scalar generator theorem applies at each flowed
state after freezing its second coordinate.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Renewal.AgePDE

open GeneralFinitePDMP

noncomputable section

local instance : MeasurableSpace (Option AgeEventMark) := ⊤

/-- Reset part of the time-inhomogeneous scalar age generator acting on a
time-dependent observable. -/
def scalarAgeTimeJumpGenerator
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (state : TimedState ℝ) : ℝ :=
  multiplier state.2 * hazard state.1 *
    (test 0 state.2 - test state.1 state.2)

/-- The timestamp-aware reset generator is measurable whenever the
observable is jointly measurable. -/
theorem measurable_scalarAgeTimeJumpGenerator
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (hmultiplier : Measurable multiplier)
    (hhazard : Measurable hazard)
    (htest : Measurable (Function.uncurry test)) :
    Measurable (scalarAgeTimeJumpGenerator multiplier hazard test) := by
  unfold scalarAgeTimeJumpGenerator
  exact (hmultiplier.comp measurable_snd).mul
    (hhazard.comp measurable_fst) |>.mul
      ((htest.comp (measurable_const.prodMk measurable_snd)).sub
        (htest.comp (measurable_fst.prodMk measurable_snd)))

/-- Uniform bound for the timestamp-aware reset generator. -/
theorem scalarAgeTimeJumpGenerator_bound
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (C H R : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (htest : ∀ age time, ‖test age time‖ ≤ R)
    (state : TimedState ℝ) :
    ‖scalarAgeTimeJumpGenerator multiplier hazard test state‖ ≤
      2 * C * H * R := by
  have hm := hmultiplier state.2
  have hh := hhazard state.1
  unfold scalarAgeTimeJumpGenerator
  calc
    ‖multiplier state.2 * hazard state.1 *
        (test 0 state.2 - test state.1 state.2)‖ =
        multiplier state.2 * hazard state.1 *
          ‖test 0 state.2 - test state.1 state.2‖ := by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg hm.1,
              Real.norm_of_nonneg hh.1]
    _ ≤ C * H * (2 * R) := by
      apply mul_le_mul
      · exact mul_le_mul hm.2 hh.2 hh.1 hC
      · calc
          ‖test 0 state.2 - test state.1 state.2‖ ≤
              ‖test 0 state.2‖ + ‖test state.1 state.2‖ :=
                norm_sub_le _ _
          _ ≤ R + R := add_le_add (htest _ _) (htest _ _)
          _ = 2 * R := by ring
      · exact norm_nonneg _
      · exact mul_nonneg hC hH
    _ = 2 * C * H * R := by ring

/-- Freezing the timestamp turns the existing age-only mark generator into
the timestamp-aware generator. -/
theorem scalarAgeTime_markStepExpectation_generator
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (Λ : ℝ) (state : TimedState ℝ) (hΛ : Λ ≠ 0) :
    Λ * (markStepExpectation
          (scalarAgeEventRate multiplier hazard)
          (timedReset scalarAgeReset) Λ state
          (fun timed => test timed.1 timed.2) -
        test state.1 state.2) =
      scalarAgeTimeJumpGenerator multiplier hazard test state := by
  let frozen : ℝ → ℝ := fun age => test age state.2
  have hbase := scalarAge_markStepExpectation_generator
    multiplier hazard frozen Λ state hΛ
  simpa [frozen, scalarAgeTimeJumpGenerator, timedReset, scalarAgeReset]
    using hbase

/-- One complete candidate step has the exact timestamp-aware jump
resolvent.  Conditional on the exponentially flowed state, the observable
is its flowed value plus the reset generator divided by the dominating
candidate rate. -/
theorem integral_scalarAgeCandidate_timeReward_eq_jump_resolvent
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (C H R : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (htestBound : ∀ age time, ‖test age time‖ ≤ R)
    (state : TimedState ℝ) :
    ∫ next, test next.1 next.2
        ∂(scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
          hhazard hmultiplierMeasurable hhazardMeasurable state) =
      ∫ flowed,
        (test flowed.1 flowed.2 +
          scalarAgeTimeJumpGenerator multiplier hazard test flowed /
            scalarAgeDominatingRate C H)
        ∂(exponentialFlowKernel (timedFlow scalarAgeFlow)
          (scalarAgeDominatingRate C H)
          (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow)
          state) := by
  let Λ := scalarAgeDominatingRate C H
  have hΛ : 0 < Λ := scalarAgeDominatingRate_pos C H hC hH
  let rate := scalarAgeEventRate multiplier hazard
  let rewardTimed : TimedState ℝ → ℝ := fun timed =>
    test timed.1 timed.2
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
    hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  letI : IsProbabilityMeasure (K state) := inferInstance
  have hrewardTimed : Measurable rewardTimed :=
    htestMeasurable.comp (measurable_fst.prodMk measurable_snd)
  have hintegrable : Integrable rewardTimed (K state) := by
    apply Integrable.of_bound hrewardTimed.aestronglyMeasurable R
    exact ae_of_all _ fun timed => htestBound timed.1 timed.2
  have hrate : ∀ timed mark, 0 ≤ rate timed mark :=
    scalarAgeEventRate_nonneg multiplier hazard
      (fun t => (hmultiplier t).1) (fun age => (hhazard age).1)
  have hbound : ∀ timed, totalMarkRate rate timed ≤ Λ :=
    scalarAgeEventRate_total_le multiplier hazard C H hC hH
      hmultiplier hhazard
  have hrateMeasurable : ∀ mark, Measurable (fun timed => rate timed mark) :=
    measurable_scalarAgeEventRate multiplier hazard
      hmultiplierMeasurable hhazardMeasurable
  change (∫ next, rewardTimed next ∂(K state)) = _
  rw [show (∫ next, rewardTimed next ∂(K state)) =
      ∫ flowed,
        markStepExpectation rate (timedReset scalarAgeReset) Λ
          flowed rewardTimed
        ∂(exponentialFlowKernel (timedFlow scalarAgeFlow) Λ
          (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow)
          state) by
    exact integral_timedCandidateKernel_eq_integral_markStepExpectation rate
      scalarAgeReset scalarAgeFlow Λ hΛ hrate hbound hrateMeasurable
      measurable_scalarAgeApplyMark measurable_scalarAgeFlow rewardTimed
      hrewardTimed state hintegrable]
  apply integral_congr_ae
  filter_upwards [] with flowed
  have hgen := scalarAgeTime_markStepExpectation_generator
    multiplier hazard test Λ flowed hΛ.ne'
  have hdiv :
      markStepExpectation rate (timedReset scalarAgeReset) Λ
          flowed rewardTimed - rewardTimed flowed =
        scalarAgeTimeJumpGenerator multiplier hazard test flowed / Λ := by
    apply (eq_div_iff hΛ.ne').2
    simpa [rate, rewardTimed, mul_comm] using hgen
  change markStepExpectation rate (timedReset scalarAgeReset) Λ
      flowed rewardTimed = _
  dsimp [rewardTimed, Λ] at hdiv ⊢
  linarith

set_option maxHeartbeats 2400000 in
/-- One-step physical-time compensator for a timestamp-aware observable.
Conditional on the current timed state, its expected jump before the fixed
horizon equals the reset generator integrated until the earlier of the
exponential candidate clock and that horizon. -/
theorem integral_scalarAgeCandidate_stoppedTimeJumpChange_eq_stoppedGenerator
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (C H R : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (htestBound : ∀ age time, ‖test age time‖ ≤ R)
    (state : TimedState ℝ) (time : ℝ) (hstateTime : state.2 ≤ time) :
    (∫ next,
        (if next.2 ≤ time then
          test next.1 next.2 -
            test
              (scalarAgeFlow state.1 (next.2 - state.2))
              next.2
        else 0)
        ∂(scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
          hhazard hmultiplierMeasurable hhazardMeasurable state)) =
      ∫ gap,
        (∫ s in (0 : ℝ)..min (max gap 0) (time - state.2),
          scalarAgeTimeJumpGenerator multiplier hazard test
            (timedFlow scalarAgeFlow state s))
        ∂expMeasure (scalarAgeDominatingRate C H) := by
  let Λ := scalarAgeDominatingRate C H
  have hΛ : 0 < Λ := scalarAgeDominatingRate_pos C H hC hH
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
    hhazard hmultiplierMeasurable hhazardMeasurable
  let F := exponentialFlowKernel (timedFlow scalarAgeFlow) Λ
    (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow)
  let observed : TimedState ℝ → ℝ := fun next =>
    if next.2 ≤ time then
      test next.1 next.2 -
        test (scalarAgeFlow state.1 (next.2 - state.2)) next.2
    else 0
  let q : ℝ → ℝ := fun gap =>
    scalarAgeTimeJumpGenerator multiplier hazard test
      (timedFlow scalarAgeFlow state gap)
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  letI : IsProbabilityMeasure (K state) := inferInstance
  have hobservedMeasurable : Measurable observed := by
    dsimp [observed]
    apply Measurable.ite (measurableSet_le measurable_snd measurable_const)
    · exact
        (htestMeasurable.comp (measurable_fst.prodMk measurable_snd)).sub
          (htestMeasurable.comp
            ((measurable_const.add
              (measurable_snd.sub measurable_const)).prodMk measurable_snd))
    · exact measurable_const
  have hobservedBound : ∀ next, ‖observed next‖ ≤ 2 * R := by
    intro next
    dsimp [observed]
    split_ifs
    · calc
        ‖test next.1 next.2 -
            test (scalarAgeFlow state.1 (next.2 - state.2)) next.2‖ ≤
            ‖test next.1 next.2‖ +
              ‖test (scalarAgeFlow state.1
                (next.2 - state.2)) next.2‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (htestBound _ _) (htestBound _ _)
        _ = 2 * R := by ring
    · simpa using
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          ((norm_nonneg (test 0 0)).trans (htestBound 0 0)))
  have hobservedIntegrable : Integrable observed (K state) := by
    apply Integrable.of_bound hobservedMeasurable.aestronglyMeasurable
      (2 * R)
    exact ae_of_all _ hobservedBound
  have hqMeasurable : Measurable q := by
    exact (measurable_scalarAgeTimeJumpGenerator multiplier hazard test
      hmultiplierMeasurable hhazardMeasurable htestMeasurable).comp
        ((measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow).comp
          (measurable_const.prodMk measurable_id))
  have hqBound : ∀ gap, ‖q gap‖ ≤ 2 * C * H * R := by
    intro gap
    exact scalarAgeTimeJumpGenerator_bound multiplier hazard test C H R
      hC hH hmultiplier hhazard htestBound
      (timedFlow scalarAgeFlow state gap)
  have hmarkExpectation (gap : ℝ) :
      markStepExpectation (scalarAgeEventRate multiplier hazard)
          (timedReset scalarAgeReset) Λ
            (timedFlow scalarAgeFlow state gap) observed =
        if state.2 + gap ≤ time then q gap / Λ
        else 0 := by
    let flowed := timedFlow scalarAgeFlow state gap
    by_cases ht : state.2 + gap ≤ time
    · rw [if_pos ht]
      have hgen := scalarAgeTime_markStepExpectation_generator
        multiplier hazard test Λ flowed hΛ.ne'
      have hsame : markStepExpectation
          (scalarAgeEventRate multiplier hazard)
          (timedReset scalarAgeReset) Λ flowed observed =
          markStepExpectation (scalarAgeEventRate multiplier hazard)
            (timedReset scalarAgeReset) Λ flowed
              (fun timed => test timed.1 timed.2) -
            test flowed.1 flowed.2 := by
        simp only [markStepExpectation, totalMarkRate]
        simp [observed, ht, timedReset, scalarAgeReset, scalarAgeFlow, flowed]
        ring
      rw [hsame]
      exact (eq_div_iff hΛ.ne').2
        (by simpa [q, flowed, mul_comm] using hgen)
    · rw [if_neg ht]
      simp only [markStepExpectation, totalMarkRate]
      simp [observed, ht, timedReset]
  rw [show (∫ next,
        (if next.2 ≤ time then
          test next.1 next.2 -
            test (scalarAgeFlow state.1 (next.2 - state.2)) next.2
        else 0) ∂K state) =
      ∫ next, observed next ∂K state by rfl]
  have hflowMap : F state = (expMeasure Λ).map
      (timedFlow scalarAgeFlow state) := by
    simpa [F] using exponentialFlowKernel_apply_eq_map
      (timedFlow scalarAgeFlow) Λ hΛ
        (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow) state
  have hmarkMeasurable : Measurable (fun flowed : TimedState ℝ =>
      markStepExpectation (scalarAgeEventRate multiplier hazard)
        (timedReset scalarAgeReset) Λ flowed observed) := by
    have hrateMeasurable := measurable_scalarAgeEventRate multiplier hazard
      hmultiplierMeasurable hhazardMeasurable
    have hresetMeasurable : Measurable (fun flowed : TimedState ℝ =>
        timedReset scalarAgeReset PUnit.unit flowed) :=
      measurable_const.prodMk measurable_snd
    have hsingle : Measurable (fun flowed : TimedState ℝ =>
        (1 - scalarAgeEventRate multiplier hazard flowed PUnit.unit / Λ) *
            observed flowed +
          scalarAgeEventRate multiplier hazard flowed PUnit.unit / Λ *
            observed (timedReset scalarAgeReset PUnit.unit flowed)) :=
      ((measurable_const.sub
        ((hrateMeasurable PUnit.unit).div_const Λ)).mul
          hobservedMeasurable).add
        (((hrateMeasurable PUnit.unit).div_const Λ).mul
          (hobservedMeasurable.comp hresetMeasurable))
    simpa [markStepExpectation, totalMarkRate] using hsingle
  calc
    (∫ next, observed next ∂K state) =
        ∫ flowed,
          markStepExpectation (scalarAgeEventRate multiplier hazard)
            (timedReset scalarAgeReset) Λ flowed observed ∂F state := by
      simpa [K, F, Λ] using
        integral_timedCandidateKernel_eq_integral_markStepExpectation
          (scalarAgeEventRate multiplier hazard) scalarAgeReset scalarAgeFlow
          Λ hΛ
          (scalarAgeEventRate_nonneg multiplier hazard
            (fun t => (hmultiplier t).1)
            (fun age => (hhazard age).1))
          (scalarAgeEventRate_total_le multiplier hazard C H hC hH
            hmultiplier hhazard)
          (measurable_scalarAgeEventRate multiplier hazard
            hmultiplierMeasurable hhazardMeasurable)
          measurable_scalarAgeApplyMark measurable_scalarAgeFlow observed
          hobservedMeasurable state hobservedIntegrable
    _ = ∫ gap,
          markStepExpectation (scalarAgeEventRate multiplier hazard)
            (timedReset scalarAgeReset) Λ
              (timedFlow scalarAgeFlow state gap) observed
          ∂expMeasure Λ := by
      rw [hflowMap, integral_map]
      · exact
          ((measurable_timedFlow scalarAgeFlow
              measurable_scalarAgeFlow).comp
            (measurable_const.prodMk measurable_id)).aemeasurable
      · exact hmarkMeasurable.aestronglyMeasurable
    _ = ∫ gap,
        (if state.2 + gap ≤ time then q gap / Λ else 0)
          ∂expMeasure Λ := by
      apply integral_congr_ae
      exact ae_of_all _ hmarkExpectation
    _ = _ := by
      have hset :
          (fun gap =>
            if state.2 + gap ≤ time then q gap / Λ else 0) =
          Set.indicator (Set.Iic (time - state.2))
            (fun gap => q gap / Λ) := by
        funext gap
        by_cases hg : state.2 + gap ≤ time
        · have hmem : gap ∈ Set.Iic (time - state.2) := by
            change gap ≤ time - state.2
            linarith
          rw [if_pos hg, Set.indicator_of_mem hmem]
        · have hnot : gap ∉ Set.Iic (time - state.2) := by
            intro hmem
            apply hg
            change gap ≤ time - state.2 at hmem
            linarith
          rw [if_neg hg, Set.indicator_of_notMem hnot]
      rw [hset, integral_indicator measurableSet_Iic]
      have hpositive : ∀ᵐ gap ∂expMeasure Λ, 0 < gap :=
        FinitePDMP.ae_expMeasure_pos Λ hΛ
      have hsets : Set.Iic (time - state.2) =ᵐ[expMeasure Λ]
          Set.Ioc 0 (time - state.2) := by
        filter_upwards [hpositive] with gap hgap
        apply propext
        change (gap ≤ time - state.2) ↔
          (0 < gap ∧ gap ≤ time - state.2)
        exact ⟨fun hg => ⟨hgap, hg⟩, fun hg => hg.2⟩
      rw [MeasureTheory.Measure.restrict_congr_set hsets]
      exact
        ExponentialCompensator.setIntegral_div_expMeasure_eq_integral_stopped
          Λ (time - state.2) (2 * C * H * R) hΛ
          (sub_nonneg.mpr hstateTime) q hqMeasurable hqBound

/-- Globally bounded timestamp-aware jump increment, with an explicit
physical-time guard for use under arbitrary candidate-state marginals. -/
def scalarAgeStoppedTimeJumpIncrement
    (test : ℝ → ℝ → ℝ) (time : ℝ)
    (state next : TimedState ℝ) : ℝ :=
  if (0 ≤ state.2 ∧ state.2 ≤ time) ∧ next.2 ≤ time then
    test next.1 next.2 -
      test (scalarAgeFlow state.1 (next.2 - state.2)) next.2
  else 0

/-- Timestamp-aware reset-generator contribution on the part of one
candidate segment lying in `[0,time]`. -/
def scalarAgeStoppedTimeGeneratorSegment
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (time : ℝ) (state next : TimedState ℝ) : ℝ :=
  if 0 ≤ state.2 ∧ state.2 ≤ time then
    ∫ s in (0 : ℝ)..min (max (next.2 - state.2) 0) (time - state.2),
      scalarAgeTimeJumpGenerator multiplier hazard test
        (timedFlow scalarAgeFlow state s)
  else 0

theorem measurable_scalarAgeStoppedTimeJumpIncrement
    (test : ℝ → ℝ → ℝ)
    (htest : Measurable (Function.uncurry test)) (time : ℝ) :
    Measurable (fun pair : TimedState ℝ × TimedState ℝ =>
      scalarAgeStoppedTimeJumpIncrement test time pair.1 pair.2) := by
  unfold scalarAgeStoppedTimeJumpIncrement
  apply Measurable.ite
  · have hzero : MeasurableSet
        {pair : TimedState ℝ × TimedState ℝ | (0 : ℝ) ≤ pair.1.2} :=
      measurableSet_le measurable_const
        (measurable_snd.comp measurable_fst)
    have htimeState : MeasurableSet
        {pair : TimedState ℝ × TimedState ℝ | pair.1.2 ≤ time} :=
      measurableSet_le (measurable_snd.comp measurable_fst)
        measurable_const
    have htimeNext : MeasurableSet
        {pair : TimedState ℝ × TimedState ℝ | pair.2.2 ≤ time} :=
      measurableSet_le (measurable_snd.comp measurable_snd)
        measurable_const
    exact (hzero.inter htimeState).inter htimeNext
  · exact
      (htest.comp
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_snd))).sub
        (htest.comp
          (((measurable_fst.comp measurable_fst).add
            ((measurable_snd.comp measurable_snd).sub
              (measurable_snd.comp measurable_fst))).prodMk
            (measurable_snd.comp measurable_snd)))
  · exact measurable_const

theorem scalarAgeStoppedTimeJumpIncrement_bound
    (test : ℝ → ℝ → ℝ) (R time : ℝ)
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (state next : TimedState ℝ) :
    ‖scalarAgeStoppedTimeJumpIncrement test time state next‖ ≤ 2 * R := by
  unfold scalarAgeStoppedTimeJumpIncrement
  split_ifs
  · exact (norm_sub_le _ _).trans
      (by simpa [two_mul] using
        add_le_add (htestBound _ _) (htestBound _ _))
  · simpa using
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        ((norm_nonneg (test 0 0)).trans (htestBound 0 0)))

set_option maxHeartbeats 1600000 in
theorem measurable_scalarAgeStoppedTimeGeneratorSegment
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (hmultiplier : Measurable multiplier)
    (hhazard : Measurable hazard)
    (htest : Measurable (Function.uncurry test)) (time : ℝ) :
    Measurable (fun pair : TimedState ℝ × TimedState ℝ =>
      scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
        pair.1 pair.2) := by
  let upper : TimedState ℝ × TimedState ℝ → ℝ := fun pair =>
    min (max (pair.2.2 - pair.1.2) 0) (time - pair.1.2)
  let g : (TimedState ℝ × TimedState ℝ) × ℝ → ℝ := fun z =>
    scalarAgeTimeJumpGenerator multiplier hazard test
      (timedFlow scalarAgeFlow z.1.1 z.2)
  have hupper : Measurable upper := by
    dsimp [upper]
    fun_prop
  have hg : Measurable g := by
    exact
      (measurable_scalarAgeTimeJumpGenerator multiplier hazard test
        hmultiplier hhazard htest).comp
          ((measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow).comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  let integrand :
      (TimedState ℝ × TimedState ℝ) × ℝ → ℝ := fun z =>
    Set.indicator
      {z : (TimedState ℝ × TimedState ℝ) × ℝ |
        z.2 ∈ Set.Ioc 0 (upper z.1)} g z
  have hset : MeasurableSet
      {z : (TimedState ℝ × TimedState ℝ) × ℝ |
        z.2 ∈ Set.Ioc 0 (upper z.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hupper.comp measurable_fst))
  have hintegrand : StronglyMeasurable integrand :=
    hg.stronglyMeasurable.indicator hset
  have hint : StronglyMeasurable
      (fun pair => ∫ s, integrand (pair, s)) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := volume)
      hintegrand
  have hguard : MeasurableSet
      {pair : TimedState ℝ × TimedState ℝ |
        0 ≤ pair.1.2 ∧ pair.1.2 ≤ time} :=
    (measurableSet_le measurable_const
      (measurable_snd.comp measurable_fst)).inter
        (measurableSet_le
          (measurable_snd.comp measurable_fst) measurable_const)
  have hrepr :
      (fun pair : TimedState ℝ × TimedState ℝ =>
        scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
          pair.1 pair.2) =
      fun pair =>
        if 0 ≤ pair.1.2 ∧ pair.1.2 ≤ time then
          ∫ s, integrand (pair, s)
        else 0 := by
    funext pair
    simp only [scalarAgeStoppedTimeGeneratorSegment]
    by_cases hp : 0 ≤ pair.1.2 ∧ pair.1.2 ≤ time
    · rw [if_pos hp, if_pos hp]
      have hu : 0 ≤ upper pair :=
        le_min (le_max_right _ _) (sub_nonneg.mpr hp.2)
      rw [intervalIntegral.integral_of_le hu,
        ← integral_indicator measurableSet_Ioc]
      rfl
    · rw [if_neg hp, if_neg hp]
  rw [hrepr]
  exact Measurable.ite hguard hint.measurable measurable_const

theorem scalarAgeStoppedTimeGeneratorSegment_bound
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (state next : TimedState ℝ) :
    ‖scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
        state next‖ ≤
      (2 * C * H * R) * time := by
  have hR : 0 ≤ R :=
    (norm_nonneg (test 0 0)).trans (htestBound 0 0)
  unfold scalarAgeStoppedTimeGeneratorSegment
  split_ifs with hs
  · have hupper0 :
        0 ≤ min (max (next.2 - state.2) 0) (time - state.2) :=
      le_min (le_max_right _ _) (sub_nonneg.mpr hs.2)
    have hupperTime :
        min (max (next.2 - state.2) 0) (time - state.2) ≤ time :=
      (min_le_right _ _).trans (sub_le_self time hs.1)
    have hgen : ∀ s,
        ‖scalarAgeTimeJumpGenerator multiplier hazard test
          (timedFlow scalarAgeFlow state s)‖ ≤ 2 * C * H * R :=
      fun s => scalarAgeTimeJumpGenerator_bound
        multiplier hazard test C H R hC hH hmultiplier hhazard
          htestBound (timedFlow scalarAgeFlow state s)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ))
      (b := min (max (next.2 - state.2) 0) (time - state.2))
      (C := 2 * C * H * R) (fun s _hs => hgen s)
    rw [sub_zero, abs_of_nonneg hupper0] at hnorm
    exact hnorm.trans
      (mul_le_mul_of_nonneg_left hupperTime
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hH) hR))
  · simpa using mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hH) hR)
      htime

set_option maxHeartbeats 2400000 in
/-- Kernel form of the timestamp-aware one-step compensator.  The physical
time guard makes both sides zero on unreachable timed states. -/
theorem integral_scalarAgeCandidate_stoppedTimeIncrement_eq_segment
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (state : TimedState ℝ) :
    (∫ next,
        scalarAgeStoppedTimeJumpIncrement test time state next
      ∂scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
        hhazard hmultiplierMeasurable hhazardMeasurable state) =
      ∫ next,
        scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
          state next
      ∂scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
        hhazard hmultiplierMeasurable hhazardMeasurable state := by
  by_cases hs : 0 ≤ state.2 ∧ state.2 ≤ time
  · rw [show
      (∫ next,
        scalarAgeStoppedTimeJumpIncrement test time state next
        ∂scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
          hhazard hmultiplierMeasurable hhazardMeasurable state) =
      ∫ next,
        (if next.2 ≤ time then
          test next.1 next.2 -
            test (scalarAgeFlow state.1 (next.2 - state.2)) next.2
        else 0)
        ∂scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
          hhazard hmultiplierMeasurable hhazardMeasurable state by
      apply integral_congr_ae
      filter_upwards [] with next
      simp [scalarAgeStoppedTimeJumpIncrement, hs]]
    rw [integral_scalarAgeCandidate_stoppedTimeJumpChange_eq_stoppedGenerator
      multiplier hazard test C H R hC hH hmultiplier hhazard
      hmultiplierMeasurable hhazardMeasurable htestMeasurable htestBound
      state time hs.2]
    let K := scalarAgeCandidateKernel multiplier hazard C H hC hH
      hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
    let Λ := scalarAgeDominatingRate C H
    have hΛ : 0 < Λ := scalarAgeDominatingRate_pos C H hC hH
    let gap : TimedState ℝ → ℝ := fun next => next.2 - state.2
    let segment : TimedState ℝ → ℝ := fun next =>
      scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
        state next
    let segmentGap : ℝ → ℝ := fun dt =>
      ∫ s in (0 : ℝ)..min (max dt 0) (time - state.2),
        scalarAgeTimeJumpGenerator multiplier hazard test
          (timedFlow scalarAgeFlow state s)
    have hgapMeasurable : Measurable gap := by
      dsimp [gap]
      fun_prop
    have hgapLaw : (K state).map gap = expMeasure Λ := by
      simpa [K, Λ, scalarAgeCandidateKernel, gap] using
        timedCandidateKernel_gap_map
          (scalarAgeEventRate multiplier hazard) scalarAgeReset
          scalarAgeFlow Λ hΛ
          (scalarAgeEventRate_nonneg multiplier hazard
            (fun t => (hmultiplier t).1)
            (fun age => (hhazard age).1))
          (scalarAgeEventRate_total_le multiplier hazard C H hC hH
            hmultiplier hhazard)
          (measurable_scalarAgeEventRate multiplier hazard
            hmultiplierMeasurable hhazardMeasurable)
          measurable_scalarAgeApplyMark measurable_scalarAgeFlow state
    have hsegmentMeasurable : Measurable segment := by
      exact
        (measurable_scalarAgeStoppedTimeGeneratorSegment
          multiplier hazard test hmultiplierMeasurable hhazardMeasurable
          htestMeasurable time).comp
            (measurable_const.prodMk measurable_id)
    have hsegmentGapMeasurable : Measurable segmentGap := by
      have hcanonical : Measurable
          (fun dt : ℝ => ((0 : ℝ), state.2 + dt)) :=
        measurable_const.prodMk (measurable_const.add measurable_id)
      have hcomp := hsegmentMeasurable.comp hcanonical
      have heq :
          (fun dt : ℝ => segment ((0 : ℝ), state.2 + dt)) =
            segmentGap := by
        funext dt
        simp [segment, segmentGap,
          scalarAgeStoppedTimeGeneratorSegment, hs]
      rw [← heq]
      exact hcomp
    calc
      (∫ dt,
          (∫ s in (0 : ℝ)..min (max dt 0) (time - state.2),
            scalarAgeTimeJumpGenerator multiplier hazard test
              (timedFlow scalarAgeFlow state s))
          ∂expMeasure Λ) =
          ∫ dt, segmentGap dt ∂(K state).map gap := by
            rw [hgapLaw]
      _ = ∫ next, segmentGap (gap next) ∂K state := by
        rw [integral_map hgapMeasurable.aemeasurable
          hsegmentGapMeasurable.aestronglyMeasurable]
      _ = ∫ next, segment next ∂K state := by
        apply integral_congr_ae
        filter_upwards [] with next
        simp [segment, segmentGap, gap,
          scalarAgeStoppedTimeGeneratorSegment, hs]
  · apply integral_congr_ae
    filter_upwards [] with next
    simp [scalarAgeStoppedTimeJumpIncrement,
      scalarAgeStoppedTimeGeneratorSegment, hs]

set_option maxHeartbeats 3200000 in
/-- Finite deterministic truncations of the timestamp-aware jump sum can be
compensated term by term under the complete candidate-chain law. -/
theorem integral_sum_scalarAgeStoppedTimeJump_eq_generatorSegment
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] (N : ℕ) :
    (∫ path,
        ∑ j ∈ Finset.range N,
          scalarAgeStoppedTimeJumpIncrement test time
            (path j) (path (j + 1))
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) =
      ∫ path,
        ∑ j ∈ Finset.range N,
          scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
            (path j) (path (j + 1))
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ := by
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K :=
    scalarAgeCandidateKernel_isMarkov multiplier hazard C H hC hH
      hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
  let initial : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  letI : IsProbabilityMeasure initial :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  let P := FinitePDMP.homogeneousTrajectoryMeasureFrom K initial
  letI : IsProbabilityMeasure P := inferInstance
  have hjumpMeasurable (j : ℕ) : Measurable
      (fun path : ℕ → TimedState ℝ =>
        scalarAgeStoppedTimeJumpIncrement test time
          (path j) (path (j + 1))) :=
    (measurable_scalarAgeStoppedTimeJumpIncrement
      test htestMeasurable time).comp
        ((measurable_pi_apply j : Measurable
          (fun path : ℕ → TimedState ℝ => path j)).prodMk
            (measurable_pi_apply (j + 1)))
  have hsegmentMeasurable (j : ℕ) : Measurable
      (fun path : ℕ → TimedState ℝ =>
        scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
          (path j) (path (j + 1))) :=
    (measurable_scalarAgeStoppedTimeGeneratorSegment
      multiplier hazard test hmultiplierMeasurable hhazardMeasurable
      htestMeasurable time).comp
        ((measurable_pi_apply j : Measurable
          (fun path : ℕ → TimedState ℝ => path j)).prodMk
            (measurable_pi_apply (j + 1)))
  have hjumpIntegrable (j : ℕ) : Integrable
      (fun path : ℕ → TimedState ℝ =>
        scalarAgeStoppedTimeJumpIncrement test time
          (path j) (path (j + 1))) P := by
    apply Integrable.of_bound
      (hjumpMeasurable j).aestronglyMeasurable (2 * R)
    exact ae_of_all _ fun path =>
      scalarAgeStoppedTimeJumpIncrement_bound test R time htestBound
        (path j) (path (j + 1))
  have hsegmentIntegrable (j : ℕ) : Integrable
      (fun path : ℕ → TimedState ℝ =>
        scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
          (path j) (path (j + 1))) P := by
    apply Integrable.of_bound
      (hsegmentMeasurable j).aestronglyMeasurable
      ((2 * C * H * R) * time)
    exact ae_of_all _ fun path =>
      scalarAgeStoppedTimeGeneratorSegment_bound
        multiplier hazard test C H R time hC hH htime hmultiplier
          hhazard htestBound (path j) (path (j + 1))
  have hone (j : ℕ) :
      (∫ path,
          scalarAgeStoppedTimeJumpIncrement test time
            (path j) (path (j + 1)) ∂P) =
        ∫ path,
          scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
            (path j) (path (j + 1)) ∂P := by
    let lastIndex : Finset.Iic j :=
      ⟨j, Finset.mem_Iic.mpr le_rfl⟩
    let fJump :
        (((i : Finset.Iic j) → TimedState ℝ) × TimedState ℝ) → ℝ :=
      fun pair =>
        scalarAgeStoppedTimeJumpIncrement test time
          (pair.1 lastIndex) pair.2
    let fSegment :
        (((i : Finset.Iic j) → TimedState ℝ) × TimedState ℝ) → ℝ :=
      fun pair =>
        scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
          (pair.1 lastIndex) pair.2
    have hcurrent : Measurable
        (fun pair :
            (((i : Finset.Iic j) → TimedState ℝ) × TimedState ℝ) =>
          pair.1 lastIndex) :=
      (measurable_pi_apply lastIndex).comp measurable_fst
    have hfJump : Measurable fJump :=
      (measurable_scalarAgeStoppedTimeJumpIncrement
        test htestMeasurable time).comp
          (hcurrent.prodMk measurable_snd)
    have hfSegment : Measurable fSegment :=
      (measurable_scalarAgeStoppedTimeGeneratorSegment
        multiplier hazard test hmultiplierMeasurable hhazardMeasurable
        htestMeasurable time).comp
          (hcurrent.prodMk measurable_snd)
    have hleft :=
      FinitePDMP.integral_homogeneousTrajectoryMeasureFrom_next
        K initial j fJump hfJump (2 * R)
          (fun pair =>
            scalarAgeStoppedTimeJumpIncrement_bound test R time htestBound
              (pair.1 lastIndex) pair.2)
    have hright :=
      FinitePDMP.integral_homogeneousTrajectoryMeasureFrom_next
        K initial j fSegment hfSegment ((2 * C * H * R) * time)
          (fun pair =>
            scalarAgeStoppedTimeGeneratorSegment_bound
              multiplier hazard test C H R time hC hH htime hmultiplier
              hhazard htestBound (pair.1 lastIndex) pair.2)
    rw [show
      (∫ path,
        scalarAgeStoppedTimeJumpIncrement test time
          (path j) (path (j + 1)) ∂P) =
      ∫ path,
        fJump (Preorder.frestrictLe j path, path (j + 1)) ∂P by rfl]
    rw [hleft]
    rw [show
      (∫ path,
        scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
          (path j) (path (j + 1)) ∂P) =
      ∫ path,
        fSegment (Preorder.frestrictLe j path, path (j + 1)) ∂P by rfl]
    rw [hright]
    apply integral_congr_ae
    filter_upwards [] with path
    exact
      integral_scalarAgeCandidate_stoppedTimeIncrement_eq_segment
        multiplier hazard test C H R time hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable htestMeasurable
        htestBound (path j)
  change
    (∫ path,
      ∑ j ∈ Finset.range N,
        scalarAgeStoppedTimeJumpIncrement test time
          (path j) (path (j + 1)) ∂P) =
    ∫ path,
      ∑ j ∈ Finset.range N,
        scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
          (path j) (path (j + 1)) ∂P
  rw [integral_finsetSum _ (fun j _hj => hjumpIntegrable j),
    integral_finsetSum _ (fun j _hj => hsegmentIntegrable j)]
  exact Finset.sum_congr rfl fun j _hj => hone j

/-- Once a strict candidate path crosses the horizon, the timestamp-aware
stopped jump sum has stabilized at the last candidate before that horizon. -/
theorem sum_scalarAgeStoppedTimeJumpIncrement_eq_cutoff
    (test : ℝ → ℝ → ℝ) (time : ℝ)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) (hN : n ≤ N) :
    (∑ j ∈ Finset.range N,
      scalarAgeStoppedTimeJumpIncrement test time
        (path j) (path (j + 1))) =
      ∑ j ∈ Finset.range n,
        scalarAgeTimeCandidateJumpChange test path j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero =>
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have h0j : (path 0).2 ≤ (path j).2 :=
        hstrict.monotone (Nat.zero_le j)
      have hjnTime : (path (j + 1)).2 ≤ time :=
        (hstrict.monotone (Nat.succ_le_iff.mpr hjn)).trans hlower
      have hjTime : (path j).2 ≤ time :=
        (hstrict.monotone (Nat.le_succ j)).trans hjnTime
      have hj0 : 0 ≤ (path j).2 := by simpa [hzero] using h0j
      simp [scalarAgeStoppedTimeJumpIncrement, hj0, hjTime, hjnTime,
        scalarAgeTimeCandidateJumpChange]
  | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih (by omega)]
      have hcross : time < (path (n + k + 1)).2 :=
        hupper.trans_le (hstrict.monotone (by omega))
      simp [scalarAgeStoppedTimeJumpIncrement, not_le.mpr hcross]

/-- Timestamp-aware reset generator evaluated on the real-time
interpolation. -/
def scalarAgeTimeRealTimeJumpGenerator
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (path : ℕ → TimedState ℝ) (time : ℝ) : ℝ :=
  scalarAgeTimeJumpGenerator multiplier hazard test
    (scalarAgeRealTime path time, time)

theorem scalarAgeStoppedTimeGeneratorSegment_eq_candidateIntegral
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (time : ℝ) (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2)) (j : ℕ)
    (hstate0 : 0 ≤ (path j).2) (hnext : (path (j + 1)).2 ≤ time) :
    scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
        (path j) (path (j + 1)) =
      ∫ s in (path j).2..(path (j + 1)).2,
        scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s := by
  have hgap : 0 ≤ (path (j + 1)).2 - (path j).2 :=
    sub_nonneg.mpr (hstrict.monotone (Nat.le_succ j))
  have hstateTime : (path j).2 ≤ time :=
    (hstrict.monotone (Nat.le_succ j)).trans hnext
  have hgapLe :
      (path (j + 1)).2 - (path j).2 ≤ time - (path j).2 :=
    sub_le_sub_right hnext _
  unfold scalarAgeStoppedTimeGeneratorSegment
  rw [if_pos ⟨hstate0, hstateTime⟩, max_eq_left hgap,
    min_eq_left hgapLe]
  let qLocal : ℝ → ℝ := fun u =>
    scalarAgeTimeJumpGenerator multiplier hazard test
      (timedFlow scalarAgeFlow (path j) u)
  let flowed : ℝ → ℝ := fun s =>
    scalarAgeTimeJumpGenerator multiplier hazard test
      (timedFlow scalarAgeFlow (path j) (s - (path j).2))
  have hshift :
      (∫ u in (0 : ℝ)..(path (j + 1)).2 - (path j).2, qLocal u) =
        ∫ s in (path j).2..(path (j + 1)).2, flowed s := by
    have h := intervalIntegral.integral_comp_add_right
      flowed (path j).2 (a := (0 : ℝ))
      (b := (path (j + 1)).2 - (path j).2)
    simpa [qLocal, flowed, sub_eq_add_neg, add_assoc] using h
  rw [hshift]
  apply intervalIntegral.integral_congr_ae_restrict
  have hae :=
    ae_scalarAgeRealTime_eq_flow_on_candidateInterval path hstrict j
  filter_upwards [hae] with s hs
  simp [flowed, scalarAgeTimeRealTimeJumpGenerator, hs, timedFlow]

theorem scalarAgeStoppedTimeGeneratorSegment_eq_finalIntegral
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (time : ℝ) (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2)) (n : ℕ)
    (hstate0 : 0 ≤ (path n).2) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
        (path n) (path (n + 1)) =
      ∫ s in (path n).2..time,
        scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s := by
  have hgap : 0 ≤ (path (n + 1)).2 - (path n).2 :=
    sub_nonneg.mpr (hstrict.monotone (Nat.le_succ n))
  have hpartial :
      time - (path n).2 ≤ (path (n + 1)).2 - (path n).2 :=
    sub_le_sub_right hupper.le _
  unfold scalarAgeStoppedTimeGeneratorSegment
  rw [if_pos ⟨hstate0, hlower⟩, max_eq_left hgap,
    min_eq_right hpartial]
  let qLocal : ℝ → ℝ := fun u =>
    scalarAgeTimeJumpGenerator multiplier hazard test
      (timedFlow scalarAgeFlow (path n) u)
  let flowed : ℝ → ℝ := fun s =>
    scalarAgeTimeJumpGenerator multiplier hazard test
      (timedFlow scalarAgeFlow (path n) (s - (path n).2))
  have hshift :
      (∫ u in (0 : ℝ)..time - (path n).2, qLocal u) =
        ∫ s in (path n).2..time, flowed s := by
    have h := intervalIntegral.integral_comp_add_right
      flowed (path n).2 (a := (0 : ℝ))
      (b := time - (path n).2)
    simpa [qLocal, flowed, sub_eq_add_neg, add_assoc] using h
  rw [hshift]
  apply intervalIntegral.integral_congr_ae_restrict
  have hae := ae_scalarAgeRealTime_eq_flow_on_finalInterval
    path hstrict n time hlower hupper
  filter_upwards [hae] with s hs
  simp [flowed, scalarAgeTimeRealTimeJumpGenerator, hs, timedFlow]

theorem scalarAgeTimeRealTimeJumpGenerator_intervalIntegrable
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (C H R start finish : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (path : ℕ → TimedState ℝ) :
    IntervalIntegrable
      (scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path)
      volume start finish := by
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound (by simp [Real.volume_uIoc])
  · exact
      ((measurable_scalarAgeTimeJumpGenerator multiplier hazard test
        hmultiplierMeasurable hhazardMeasurable htestMeasurable).comp
          ((measurable_scalarAgeRealTime.comp
            (measurable_const.prodMk measurable_id)).prodMk
              measurable_id)).aestronglyMeasurable.restrict
  · exact ae_restrict_of_forall_mem measurableSet_uIoc fun s _hs =>
      scalarAgeTimeJumpGenerator_bound multiplier hazard test C H R
        hC hH hmultiplier hhazard htestBound
          (scalarAgeRealTime path s, s)

set_option maxHeartbeats 2400000 in
/-- At the first truncation past the physical-time cutoff, the stopped
timestamp-aware generator segments assemble into one real-time integral. -/
theorem sum_scalarAgeStoppedTimeGeneratorSegment_eq_integral
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    (∑ j ∈ Finset.range (n + 1),
      scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
        (path j) (path (j + 1))) =
      ∫ s in (0 : ℝ)..time,
        scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s := by
  let drift :=
    scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path
  have hstate0 (j : ℕ) : 0 ≤ (path j).2 := by
    rw [← hzero]
    exact hstrict.monotone (Nat.zero_le j)
  have hsegment (j : ℕ) : IntervalIntegrable drift volume
      (path j).2 (path (j + 1)).2 :=
    scalarAgeTimeRealTimeJumpGenerator_intervalIntegrable
      multiplier hazard test C H R (path j).2 (path (j + 1)).2
      hC hH hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
      htestMeasurable htestBound path
  have hprefix : IntervalIntegrable drift volume
      (path 0).2 (path n).2 :=
    IntervalIntegrable.trans_iterate_Ico (Nat.zero_le n)
      (fun j _hj => hsegment j)
  have hfinal : IntervalIntegrable drift volume (path n).2 time :=
    scalarAgeTimeRealTimeJumpGenerator_intervalIntegrable
      multiplier hazard test C H R (path n).2 time hC hH hmultiplier
      hhazard hmultiplierMeasurable hhazardMeasurable htestMeasurable
      htestBound path
  have hsum :
      (∑ j ∈ Finset.range n,
        ∫ s in (path j).2..(path (j + 1)).2, drift s) =
      ∫ s in (path 0).2..(path n).2, drift s := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := drift) (μ := volume) (a := fun j => (path j).2)
      (Nat.zero_le n) (fun j _hj => hsegment j)
  rw [Finset.sum_range_succ]
  calc
    (∑ j ∈ Finset.range n,
        scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
          (path j) (path (j + 1))) +
        scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
          (path n) (path (n + 1)) =
      (∑ j ∈ Finset.range n,
        ∫ s in (path j).2..(path (j + 1)).2, drift s) +
        ∫ s in (path n).2..time, drift s := by
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            have hjn := Finset.mem_range.mp hj
            exact
              scalarAgeStoppedTimeGeneratorSegment_eq_candidateIntegral
                multiplier hazard test time path hstrict j (hstate0 j)
                  ((hstrict.monotone
                    (Nat.succ_le_iff.mpr hjn)).trans hlower)
          · exact
              scalarAgeStoppedTimeGeneratorSegment_eq_finalIntegral
                multiplier hazard test time path hstrict n (hstate0 n)
                  hlower hupper
    _ = (∫ s in (path 0).2..(path n).2, drift s) +
        ∫ s in (path n).2..time, drift s := by rw [hsum]
    _ = ∫ s in (path 0).2..time, drift s :=
      intervalIntegral.integral_add_adjacent_intervals hprefix hfinal
    _ = ∫ s in (0 : ℝ)..time,
        scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s := by
      simp [drift, hzero]

theorem sum_scalarAgeStoppedTimeGeneratorSegment_eq_integral_of_cutoff_le
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) (hN : n + 1 ≤ N) :
    (∑ j ∈ Finset.range N,
      scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
        (path j) (path (j + 1))) =
      ∫ s in (0 : ℝ)..time,
        scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero =>
      exact sum_scalarAgeStoppedTimeGeneratorSegment_eq_integral
        multiplier hazard test C H R time hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable htestMeasurable htestBound
        path hzero hstrict n hlower hupper
  | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih (by omega)]
      have hpast : time < (path (n + 1 + k)).2 :=
        hupper.trans_le (hstrict.monotone (by omega))
      simp [scalarAgeStoppedTimeGeneratorSegment, not_le.mpr hpast]

/-- Uniform bound on the accumulated timestamp-aware jump changes before a
fixed physical horizon, obtained from the time-dependent pathwise Dynkin
formula. -/
theorem norm_sum_scalarAgeTimeCandidateJumpChange_le
    (test drift : ℝ → ℝ → ℝ) (R D time : ℝ)
    (hpathContinuous : ∀ age start,
      Continuous (fun s => test (scalarAgeFlow age (s - start)) s))
    (hderiv : ∀ age start s, s ∈ Set.Ioo (0 : ℝ) time →
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (hdriftBound : ∀ age t, ‖drift age t‖ ≤ D)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (htime : 0 ≤ time) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    ‖∑ j ∈ Finset.range n,
      scalarAgeTimeCandidateJumpChange test path j‖ ≤
        2 * R + D * time := by
  have hdynkin := scalarAgeTimeRealTime_pathwise_dynkin_on_slab
    test drift time hpathContinuous hderiv hcontinuous path hzero hstrict n
      hlower hupper
  have hint :
      ‖∫ s in (0 : ℝ)..time,
        drift (scalarAgeRealTime path s) s‖ ≤ D * time := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := time) (C := D)
      (fun s _hs => hdriftBound (scalarAgeRealTime path s) s)
    rw [sub_zero, abs_of_nonneg htime] at hnorm
    exact hnorm
  have hrewards :
      ‖test (scalarAgeRealTime path time) time -
          test (path 0).1 0‖ ≤ 2 * R :=
    (norm_sub_le _ _).trans
      (by simpa [two_mul] using
        add_le_add (htestBound _ _) (htestBound _ _))
  have hsum :
      (∑ j ∈ Finset.range n,
        scalarAgeTimeCandidateJumpChange test path j) =
      (test (scalarAgeRealTime path time) time -
        test (path 0).1 0) -
      ∫ s in (0 : ℝ)..time,
        drift (scalarAgeRealTime path s) s := by
    linarith
  rw [hsum]
  exact (norm_sub_le _ _).trans (add_le_add hrewards hint)

theorem norm_sum_scalarAgeStoppedTimeJumpIncrement_le
    (test drift : ℝ → ℝ → ℝ) (R D time : ℝ)
    (hpathContinuous : ∀ age start,
      Continuous (fun s => test (scalarAgeFlow age (s - start)) s))
    (hderiv : ∀ age start s, s ∈ Set.Ioo (0 : ℝ) time →
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (hdriftBound : ∀ age t, ‖drift age t‖ ≤ D)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (htime : 0 ≤ time) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    ‖∑ j ∈ Finset.range N,
      scalarAgeStoppedTimeJumpIncrement test time
        (path j) (path (j + 1))‖ ≤
      2 * R + D * time := by
  by_cases hN : N ≤ n
  · have hprefix :
      (∑ j ∈ Finset.range N,
        scalarAgeStoppedTimeJumpIncrement test time
          (path j) (path (j + 1))) =
      ∑ j ∈ Finset.range N,
        scalarAgeTimeCandidateJumpChange test path j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have h0j : (path 0).2 ≤ (path j).2 :=
        hstrict.monotone (Nat.zero_le j)
      have hjnext : (path (j + 1)).2 ≤ time :=
        (hstrict.monotone
          ((Nat.succ_le_iff.mpr hjN).trans hN)).trans hlower
      have hjtime : (path j).2 ≤ time :=
        (hstrict.monotone (Nat.le_succ j)).trans hjnext
      have hj0 : 0 ≤ (path j).2 := by simpa [hzero] using h0j
      simp [scalarAgeStoppedTimeJumpIncrement, hj0, hjtime, hjnext,
        scalarAgeTimeCandidateJumpChange]
    rw [hprefix]
    have hNtime : (path N).2 ≤ time :=
      (hstrict.monotone hN).trans hlower
    have hN0 : 0 ≤ (path N).2 := by
      rw [← hzero]
      exact hstrict.monotone (Nat.zero_le N)
    have hbound := norm_sum_scalarAgeTimeCandidateJumpChange_le
      test drift R D (path N).2 hpathContinuous
      (fun age start s hs =>
        hderiv age start s
          ⟨hs.1, hs.2.trans_le hNtime⟩)
      hcontinuous htestBound
      hdriftBound path hzero hstrict N hN0 le_rfl
        (hstrict (Nat.lt_succ_self N))
    have hD : 0 ≤ D :=
      (norm_nonneg (drift 0 0)).trans (hdriftBound 0 0)
    exact hbound.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hNtime hD) _)
  · have hnN : n ≤ N := Nat.le_of_lt (lt_of_not_ge hN)
    rw [sum_scalarAgeStoppedTimeJumpIncrement_eq_cutoff
      test time path hzero hstrict n N hlower hupper hnN]
    exact norm_sum_scalarAgeTimeCandidateJumpChange_le
      test drift R D time hpathContinuous hderiv hcontinuous
      htestBound hdriftBound
      path hzero hstrict n htime hlower hupper

set_option maxHeartbeats 2400000 in
theorem sum_scalarAgeStoppedTimeGeneratorSegment_prefix_eq_integral
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (N : ℕ) (hNtime : (path N).2 ≤ time) :
    (∑ j ∈ Finset.range N,
      scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
        (path j) (path (j + 1))) =
      ∫ s in (0 : ℝ)..(path N).2,
        scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s := by
  let drift :=
    scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path
  have hstate0 (j : ℕ) : 0 ≤ (path j).2 := by
    rw [← hzero]
    exact hstrict.monotone (Nat.zero_le j)
  have hsegment (j : ℕ) : IntervalIntegrable drift volume
      (path j).2 (path (j + 1)).2 :=
    scalarAgeTimeRealTimeJumpGenerator_intervalIntegrable
      multiplier hazard test C H R (path j).2 (path (j + 1)).2
      hC hH hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
      htestMeasurable htestBound path
  have hsum :
      (∑ j ∈ Finset.range N,
        ∫ s in (path j).2..(path (j + 1)).2, drift s) =
      ∫ s in (path 0).2..(path N).2, drift s := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := drift) (μ := volume) (a := fun j => (path j).2)
      (Nat.zero_le N) (fun j _hj => hsegment j)
  calc
    (∑ j ∈ Finset.range N,
      scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
        (path j) (path (j + 1))) =
      ∑ j ∈ Finset.range N,
        ∫ s in (path j).2..(path (j + 1)).2, drift s := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjN := Finset.mem_range.mp hj
          exact
            scalarAgeStoppedTimeGeneratorSegment_eq_candidateIntegral
              multiplier hazard test time path hstrict j (hstate0 j)
                ((hstrict.monotone
                  (Nat.succ_le_iff.mpr hjN)).trans hNtime)
    _ = ∫ s in (path 0).2..(path N).2, drift s := hsum
    _ = ∫ s in (0 : ℝ)..(path N).2,
        scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s := by
      simp [drift, hzero]

theorem norm_sum_scalarAgeStoppedTimeGeneratorSegment_le
    (multiplier hazard : ℝ → ℝ) (test : ℝ → ℝ → ℝ)
    (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    ‖∑ j ∈ Finset.range N,
      scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
        (path j) (path (j + 1))‖ ≤
      (2 * C * H * R) * time := by
  have hR : 0 ≤ R :=
    (norm_nonneg (test 0 0)).trans (htestBound 0 0)
  have hG : 0 ≤ 2 * C * H * R :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hH) hR
  by_cases hN : N ≤ n
  · rw [sum_scalarAgeStoppedTimeGeneratorSegment_prefix_eq_integral
      multiplier hazard test C H R time hC hH hmultiplier hhazard
      hmultiplierMeasurable hhazardMeasurable htestMeasurable htestBound
      path hzero hstrict N ((hstrict.monotone hN).trans hlower)]
    have hN0 : 0 ≤ (path N).2 := by
      rw [← hzero]
      exact hstrict.monotone (Nat.zero_le N)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (path N).2) (C := 2 * C * H * R)
      (fun s _hs =>
        scalarAgeTimeJumpGenerator_bound multiplier hazard test C H R
          hC hH hmultiplier hhazard htestBound
            (scalarAgeRealTime path s, s))
    rw [sub_zero, abs_of_nonneg hN0] at hnorm
    exact hnorm.trans
      (mul_le_mul_of_nonneg_left
        ((hstrict.monotone hN).trans hlower) hG)
  · have hnN : n + 1 ≤ N :=
      Nat.succ_le_iff.mpr (lt_of_not_ge hN)
    rw [sum_scalarAgeStoppedTimeGeneratorSegment_eq_integral_of_cutoff_le
      multiplier hazard test C H R time hC hH hmultiplier hhazard
      hmultiplierMeasurable hhazardMeasurable htestMeasurable htestBound
      path hzero hstrict n N hlower hupper hnN]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := time) (C := 2 * C * H * R)
      (fun s _hs =>
        scalarAgeTimeJumpGenerator_bound multiplier hazard test C H R
          hC hH hmultiplier hhazard htestBound
            (scalarAgeRealTime path s, s))
    rw [sub_zero, abs_of_nonneg htime] at hnorm
    exact hnorm

set_option maxHeartbeats 4800000 in
/-- Expected time-dependent physical-time Dynkin identity for the bounded
scalar renewal PDMP.  This is the duality-ready version: both the terminal
observable and its transport derivative may depend on physical time. -/
theorem integral_scalarAgeTimeRealTime_dynkin_residual_eq_jumpGenerator
    (multiplier hazard : ℝ → ℝ) (test drift : ℝ → ℝ → ℝ)
    (C H R D time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (hdriftMeasurable : Measurable (Function.uncurry drift))
    (hpathContinuous : ∀ age start,
      Continuous (fun s => test (scalarAgeFlow age (s - start)) s))
    (hderiv : ∀ age start s, s ∈ Set.Ioo (0 : ℝ) time →
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (hdriftBound : ∀ age t, ‖drift age t‖ ≤ D)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    (∫ path,
        ((test (scalarAgeRealTime path time) time -
            test (path 0).1 0) -
          ∫ s in (0 : ℝ)..time,
            drift (scalarAgeRealTime path s) s)
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) =
      ∫ path,
        (∫ s in (0 : ℝ)..time,
          scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s)
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  let jumpSum : ℕ → (ℕ → TimedState ℝ) → ℝ := fun N path =>
    ∑ j ∈ Finset.range N,
      scalarAgeStoppedTimeJumpIncrement test time
        (path j) (path (j + 1))
  let generatorSum : ℕ → (ℕ → TimedState ℝ) → ℝ := fun N path =>
    ∑ j ∈ Finset.range N,
      scalarAgeStoppedTimeGeneratorSegment multiplier hazard test time
        (path j) (path (j + 1))
  let jumpLimit : (ℕ → TimedState ℝ) → ℝ := fun path =>
    (test (scalarAgeRealTime path time) time - test (path 0).1 0) -
      ∫ s in (0 : ℝ)..time, drift (scalarAgeRealTime path s) s
  let generatorLimit : (ℕ → TimedState ℝ) → ℝ := fun path =>
    ∫ s in (0 : ℝ)..time,
      scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s
  letI : IsProbabilityMeasure P := inferInstance
  have hjumpSumMeasurable (N : ℕ) : Measurable (jumpSum N) := by
    dsimp [jumpSum]
    apply Finset.measurable_sum
    intro j _hj
    exact
      (measurable_scalarAgeStoppedTimeJumpIncrement
        test htestMeasurable time).comp
          ((measurable_pi_apply j : Measurable
            (fun path : ℕ → TimedState ℝ => path j)).prodMk
              (measurable_pi_apply (j + 1)))
  have hgeneratorSumMeasurable (N : ℕ) :
      Measurable (generatorSum N) := by
    dsimp [generatorSum]
    apply Finset.measurable_sum
    intro j _hj
    exact
      (measurable_scalarAgeStoppedTimeGeneratorSegment
        multiplier hazard test hmultiplierMeasurable hhazardMeasurable
        htestMeasurable time).comp
          ((measurable_pi_apply j : Measurable
            (fun path : ℕ → TimedState ℝ => path j)).prodMk
              (measurable_pi_apply (j + 1)))
  have htransportMeasurable : Measurable
      (fun path : ℕ → TimedState ℝ =>
        ∫ s in (0 : ℝ)..time,
          drift (scalarAgeRealTime path s) s) := by
    simpa using measurable_scalarAgeRealTime_intervalIntegral
      (fun state : TimedState ℝ => drift state.1 state.2)
      (hdriftMeasurable.comp (measurable_fst.prodMk measurable_snd))
      time htime
  have hjumpLimitMeasurable : Measurable jumpLimit := by
    dsimp [jumpLimit]
    exact
      ((htestMeasurable.comp
        ((measurable_scalarAgeRealTime_fixed time).prodMk
          measurable_const)).sub
        (htestMeasurable.comp
          (((measurable_pi_apply 0 : Measurable
            (fun path : ℕ → TimedState ℝ => path 0)).fst).prodMk
              measurable_const))).sub htransportMeasurable
  have hgeneratorLimitMeasurable : Measurable generatorLimit := by
    dsimp [generatorLimit, scalarAgeTimeRealTimeJumpGenerator]
    exact measurable_scalarAgeRealTime_intervalIntegral
      (scalarAgeTimeJumpGenerator multiplier hazard test)
      (measurable_scalarAgeTimeJumpGenerator multiplier hazard test
        hmultiplierMeasurable hhazardMeasurable htestMeasurable)
      time htime
  have hzeroMap : P.map (fun path => path 0) =
      Γ.map (fun age => (age, 0)) := by
    let K := scalarAgeCandidateKernel multiplier hazard C H hC hH
      hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
    letI : IsMarkovKernel K :=
      scalarAgeCandidateKernel_isMarkov multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
    let initial : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
    letI : IsProbabilityMeasure initial :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    simpa [P, scalarAgeTrajectoryMeasureFrom, K, initial] using
      FinitePDMP.homogeneousTrajectoryMeasureFrom_map_zero K initial
  have hzero : ∀ᵐ path ∂P, (path 0).2 = 0 := by
    have hzeroSet : MeasurableSet
        {state : TimedState ℝ | state.2 = 0} :=
      measurableSet_eq_fun measurable_snd measurable_const
    change ∀ᵐ path ∂P, path 0 ∈
      {state : TimedState ℝ | state.2 = 0}
    apply (ae_map_iff (μ := P)
      ((measurable_pi_apply 0 : Measurable
        (fun path : ℕ → TimedState ℝ => path 0)).aemeasurable)
        hzeroSet).1
    rw [hzeroMap]
    apply (ae_map_iff (μ := Γ) (by fun_prop) hzeroSet).2
    exact Filter.Eventually.of_forall fun _age => rfl
  have hstrict : ∀ᵐ path ∂P,
      StrictMono (fun n => (path n).2) := by
    simpa [P] using
      ae_scalarAgeTrajectoryMeasureFrom_time_strictMono
        multiplier hazard C H hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable Γ
  have hfinite : ∀ᵐ path ∂P,
      ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite := by
    simpa [P] using
      ae_scalarAgeTrajectoryMeasureFrom_nonexplosive
        multiplier hazard C H hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable Γ
  have hcutoff : ∀ᵐ path ∂P, ∃ n : ℕ,
      (path 0).2 = 0 ∧ StrictMono (fun k => (path k).2) ∧
        (path n).2 ≤ time ∧ time < (path (n + 1)).2 := by
    filter_upwards [hzero, hstrict, hfinite] with path hz hs hf
    obtain ⟨n, hlower, hupper⟩ :=
      exists_scalar_candidateInterval path time
        (by simpa [hz] using htime) (hf time)
    exact ⟨n, hz, hs, hlower, hupper⟩
  have hjumpTendsto : ∀ᵐ path ∂P,
      Tendsto (fun N => jumpSum N path) Filter.atTop
        (𝓝 (jumpLimit path)) := by
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    apply tendsto_atTop_of_eventually_const (i₀ := n)
    intro N hN
    rw [show jumpSum N path =
      ∑ j ∈ Finset.range N,
        scalarAgeStoppedTimeJumpIncrement test time
          (path j) (path (j + 1)) by rfl]
    rw [sum_scalarAgeStoppedTimeJumpIncrement_eq_cutoff
      test time path hz hs n N hlower hupper hN]
    have hdynkin := scalarAgeTimeRealTime_pathwise_dynkin_on_slab
      test drift time hpathContinuous hderiv hcontinuous path hz hs n
        hlower hupper
    dsimp [jumpLimit]
    linarith
  have hgeneratorTendsto : ∀ᵐ path ∂P,
      Tendsto (fun N => generatorSum N path) Filter.atTop
        (𝓝 (generatorLimit path)) := by
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    apply tendsto_atTop_of_eventually_const (i₀ := n + 1)
    intro N hN
    dsimp [generatorSum, generatorLimit]
    exact
      sum_scalarAgeStoppedTimeGeneratorSegment_eq_integral_of_cutoff_le
        multiplier hazard test C H R time hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable htestMeasurable htestBound
        path hz hs n N hlower hupper hN
  have hjumpBound : ∀ᶠ N in Filter.atTop, ∀ᵐ path ∂P,
      ‖jumpSum N path‖ ≤ 2 * R + D * time := by
    filter_upwards with N
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    exact norm_sum_scalarAgeStoppedTimeJumpIncrement_le
      test drift R D time hpathContinuous hderiv hcontinuous htestBound
      hdriftBound path hz hs n N htime hlower hupper
  have hgeneratorBound : ∀ᶠ N in Filter.atTop, ∀ᵐ path ∂P,
      ‖generatorSum N path‖ ≤ (2 * C * H * R) * time := by
    filter_upwards with N
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    exact norm_sum_scalarAgeStoppedTimeGeneratorSegment_le
      multiplier hazard test C H R time hC hH htime hmultiplier hhazard
      hmultiplierMeasurable hhazardMeasurable htestMeasurable htestBound
      path hz hs n N hlower hupper
  have hjumpIntegralTendsto : Tendsto
      (fun N => ∫ path, jumpSum N path ∂P) Filter.atTop
      (𝓝 (∫ path, jumpLimit path ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _path : ℕ → TimedState ℝ => 2 * R + D * time)
    · filter_upwards with N
      exact (hjumpSumMeasurable N).aestronglyMeasurable
    · exact hjumpBound
    · exact integrable_const _
    · exact hjumpTendsto
  have hgeneratorIntegralTendsto : Tendsto
      (fun N => ∫ path, generatorSum N path ∂P) Filter.atTop
      (𝓝 (∫ path, generatorLimit path ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _path : ℕ → TimedState ℝ => (2 * C * H * R) * time)
    · filter_upwards with N
      exact (hgeneratorSumMeasurable N).aestronglyMeasurable
    · exact hgeneratorBound
    · exact integrable_const _
    · exact hgeneratorTendsto
  have hintegralEq (N : ℕ) :
      (∫ path, jumpSum N path ∂P) =
        ∫ path, generatorSum N path ∂P := by
    simpa [jumpSum, generatorSum, P] using
      integral_sum_scalarAgeStoppedTimeJump_eq_generatorSegment
        multiplier hazard test C H R time hC hH htime hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable htestMeasurable htestBound
        Γ N
  have hsameSequence :
      (fun N => ∫ path, jumpSum N path ∂P) =
      fun N => ∫ path, generatorSum N path ∂P :=
    funext hintegralEq
  rw [hsameSequence] at hjumpIntegralTendsto
  have hlimits := tendsto_nhds_unique hjumpIntegralTendsto
    hgeneratorIntegralTendsto
  simpa [P, jumpLimit, generatorLimit] using hlimits

/-- Standard expected time-dependent Dynkin formula, with the characteristic
transport and reset-generator contributions displayed separately. -/
theorem integral_scalarAgeTimeRealTime_dynkin
    (multiplier hazard : ℝ → ℝ) (test drift : ℝ → ℝ → ℝ)
    (C H R D time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (hdriftMeasurable : Measurable (Function.uncurry drift))
    (hpathContinuous : ∀ age start,
      Continuous (fun s => test (scalarAgeFlow age (s - start)) s))
    (hderiv : ∀ age start s, s ∈ Set.Ioo (0 : ℝ) time →
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (hdriftBound : ∀ age t, ‖drift age t‖ ≤ D)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    (∫ path,
        test (scalarAgeRealTime path time) time - test (path 0).1 0
      ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) =
      (∫ path,
        (∫ s in (0 : ℝ)..time,
          drift (scalarAgeRealTime path s) s)
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) +
      ∫ path,
        (∫ s in (0 : ℝ)..time,
          scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s)
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  let observable : (ℕ → TimedState ℝ) → ℝ := fun path =>
    test (scalarAgeRealTime path time) time - test (path 0).1 0
  let transport : (ℕ → TimedState ℝ) → ℝ := fun path =>
    ∫ s in (0 : ℝ)..time, drift (scalarAgeRealTime path s) s
  let resetDrift : (ℕ → TimedState ℝ) → ℝ := fun path =>
    ∫ s in (0 : ℝ)..time,
      scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s
  letI : IsProbabilityMeasure P := inferInstance
  have hobservableMeasurable : Measurable observable := by
    dsimp [observable]
    exact
      (htestMeasurable.comp
        ((measurable_scalarAgeRealTime_fixed time).prodMk
          measurable_const)).sub
        (htestMeasurable.comp
          (((measurable_pi_apply 0 : Measurable
            (fun path : ℕ → TimedState ℝ => path 0)).fst).prodMk
              measurable_const))
  have htransportMeasurable : Measurable transport := by
    dsimp [transport]
    simpa using measurable_scalarAgeRealTime_intervalIntegral
      (fun state : TimedState ℝ => drift state.1 state.2)
      (hdriftMeasurable.comp (measurable_fst.prodMk measurable_snd))
      time htime
  have hresetMeasurable : Measurable resetDrift := by
    dsimp [resetDrift, scalarAgeTimeRealTimeJumpGenerator]
    exact measurable_scalarAgeRealTime_intervalIntegral
      (scalarAgeTimeJumpGenerator multiplier hazard test)
      (measurable_scalarAgeTimeJumpGenerator multiplier hazard test
        hmultiplierMeasurable hhazardMeasurable htestMeasurable)
      time htime
  have hobservableIntegrable : Integrable observable P := by
    apply Integrable.of_bound
      hobservableMeasurable.aestronglyMeasurable (2 * R)
    exact ae_of_all _ fun path =>
      (norm_sub_le _ _).trans
        (by simpa [two_mul] using
          add_le_add (htestBound _ _) (htestBound _ _))
  have htransportIntegrable : Integrable transport P := by
    apply Integrable.of_bound
      htransportMeasurable.aestronglyMeasurable (D * time)
    apply ae_of_all
    intro path
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := time) (C := D)
      (fun s _hs => hdriftBound (scalarAgeRealTime path s) s)
    rw [sub_zero, abs_of_nonneg htime] at hnorm
    exact hnorm
  have hresidual :=
    integral_scalarAgeTimeRealTime_dynkin_residual_eq_jumpGenerator
      multiplier hazard test drift C H R D time hC hH htime
      hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
      htestMeasurable hdriftMeasurable hpathContinuous hderiv hcontinuous
      htestBound hdriftBound Γ
  change (∫ path, observable path ∂P) =
    (∫ path, transport path ∂P) + ∫ path, resetDrift path ∂P
  have hsub :
      (∫ path, observable path - transport path ∂P) =
        (∫ path, observable path ∂P) -
          ∫ path, transport path ∂P :=
    integral_sub hobservableIntegrable htransportIntegrable
  change (∫ path, observable path - transport path ∂P) =
    ∫ path, resetDrift path ∂P at hresidual
  rw [hsub] at hresidual
  linarith

/-- Backward-duality conservation for the constructed scalar PDMP.  A
bounded timestamp-aware observable whose characteristic drift cancels its
reset generator has the same expectation at the terminal and initial
times. -/
theorem integral_scalarAgeTimeRealTime_backward_eq
    (multiplier hazard : ℝ → ℝ) (test drift : ℝ → ℝ → ℝ)
    (C H R D time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htestMeasurable : Measurable (Function.uncurry test))
    (hdriftMeasurable : Measurable (Function.uncurry drift))
    (hpathContinuous : ∀ age start,
      Continuous (fun s => test (scalarAgeFlow age (s - start)) s))
    (hderiv : ∀ age start s, s ∈ Set.Ioo (0 : ℝ) time →
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s)
    (hcontinuous : ∀ age start,
      Continuous (fun s =>
        drift (scalarAgeFlow age (s - start)) s))
    (htestBound : ∀ age t, ‖test age t‖ ≤ R)
    (hdriftBound : ∀ age t, ‖drift age t‖ ≤ D)
    (hbackward : ∀ age t, t ∈ Set.Icc (0 : ℝ) time →
      drift age t +
        scalarAgeTimeJumpGenerator multiplier hazard test (age, t) = 0)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    (∫ path, test (scalarAgeRealTime path time) time
      ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) =
      ∫ path, test (path 0).1 0
      ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  let terminal : (ℕ → TimedState ℝ) → ℝ := fun path =>
    test (scalarAgeRealTime path time) time
  let initial : (ℕ → TimedState ℝ) → ℝ := fun path =>
    test (path 0).1 0
  let transport : (ℕ → TimedState ℝ) → ℝ := fun path =>
    ∫ s in (0 : ℝ)..time, drift (scalarAgeRealTime path s) s
  let resetDrift : (ℕ → TimedState ℝ) → ℝ := fun path =>
    ∫ s in (0 : ℝ)..time,
      scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s
  letI : IsProbabilityMeasure P := inferInstance
  have hdynkin := integral_scalarAgeTimeRealTime_dynkin
    multiplier hazard test drift C H R D time hC hH htime
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
    htestMeasurable hdriftMeasurable hpathContinuous hderiv hcontinuous
    htestBound hdriftBound Γ
  have hcancel (path : ℕ → TimedState ℝ) :
      transport path + resetDrift path = 0 := by
    have hpoint (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) time) :
        scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s =
          -drift (scalarAgeRealTime path s) s := by
      unfold scalarAgeTimeRealTimeJumpGenerator
      linarith [hbackward (scalarAgeRealTime path s) s hs]
    dsimp [transport, resetDrift]
    have heq :
        (∫ s in (0 : ℝ)..time,
          scalarAgeTimeRealTimeJumpGenerator multiplier hazard test path s) =
        ∫ s in (0 : ℝ)..time,
          -drift (scalarAgeRealTime path s) s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le htime] at hs
      exact hpoint s hs
    rw [heq, intervalIntegral.integral_neg]
    ring
  have hterminalMeasurable : Measurable terminal :=
    htestMeasurable.comp
      ((measurable_scalarAgeRealTime_fixed time).prodMk measurable_const)
  have hinitialMeasurable : Measurable initial :=
    htestMeasurable.comp
      (((measurable_pi_apply 0 : Measurable
        (fun path : ℕ → TimedState ℝ => path 0)).fst).prodMk
          measurable_const)
  have hterminalIntegrable : Integrable terminal P := by
    apply Integrable.of_bound hterminalMeasurable.aestronglyMeasurable R
    exact ae_of_all _ fun path => htestBound _ _
  have hinitialIntegrable : Integrable initial P := by
    apply Integrable.of_bound hinitialMeasurable.aestronglyMeasurable R
    exact ae_of_all _ fun path => htestBound _ _
  change (∫ path, terminal path ∂P) = ∫ path, initial path ∂P
  have hleft :
      (∫ path, terminal path - initial path ∂P) =
        (∫ path, terminal path ∂P) - ∫ path, initial path ∂P :=
    integral_sub hterminalIntegrable hinitialIntegrable
  change (∫ path, terminal path - initial path ∂P) =
    (∫ path, transport path ∂P) + ∫ path, resetDrift path ∂P at hdynkin
  have htransportMeasurable : Measurable transport := by
    dsimp [transport]
    simpa using measurable_scalarAgeRealTime_intervalIntegral
      (fun state : TimedState ℝ => drift state.1 state.2)
      (hdriftMeasurable.comp (measurable_fst.prodMk measurable_snd))
      time htime
  have hresetMeasurable : Measurable resetDrift := by
    dsimp [resetDrift, scalarAgeTimeRealTimeJumpGenerator]
    exact measurable_scalarAgeRealTime_intervalIntegral
      (scalarAgeTimeJumpGenerator multiplier hazard test)
      (measurable_scalarAgeTimeJumpGenerator multiplier hazard test
        hmultiplierMeasurable hhazardMeasurable htestMeasurable)
      time htime
  have hright :
      (∫ path, transport path ∂P) + ∫ path, resetDrift path ∂P = 0 := by
    rw [← integral_add]
    · apply integral_eq_zero_of_ae
      exact ae_of_all _ hcancel
    · apply Integrable.of_bound
        htransportMeasurable.aestronglyMeasurable (D * time)
      exact ae_of_all _ fun path => by
        have hnorm :=
          intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (0 : ℝ)) (b := time) (C := D)
            (fun s _hs => hdriftBound (scalarAgeRealTime path s) s)
        rw [sub_zero, abs_of_nonneg htime] at hnorm
        exact hnorm
    · apply Integrable.of_bound
        hresetMeasurable.aestronglyMeasurable ((2 * C * H * R) * time)
      exact ae_of_all _ fun path => by
        have hnorm :=
          intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (0 : ℝ)) (b := time) (C := 2 * C * H * R)
            (fun s _hs =>
              scalarAgeTimeJumpGenerator_bound multiplier hazard test
                C H R hC hH hmultiplier hhazard htestBound
                  (scalarAgeRealTime path s, s))
        rw [sub_zero, abs_of_nonneg htime] at hnorm
        exact hnorm
  rw [hleft] at hdynkin
  rw [hright] at hdynkin
  linarith

end

end Renewal.AgePDE
