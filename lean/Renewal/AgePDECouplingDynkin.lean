import Renewal.AgePDECouplingProcess
import Renewal.AgePDEDynkin
import Renewal.ExponentialCompensator

/-!
# Physical-time Dynkin formula for the bounded age coupling

The bounded age cost is invariant under the common deterministic aging flow.
Consequently its physical-time change is exactly the sum of accepted reset
increments.  This file compensates those increments through the independent
exponential candidate clocks and then passes through the random cutoff.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Renewal.AgePDE

open GeneralFinitePDMP

noncomputable section

local instance : MeasurableSpace (Option AgeCouplingMark) := ⊤

/-- Generic candidate-interval cutoff for any timed physical state. -/
theorem exists_timed_candidateInterval {A : Type*}
    (path : ℕ → TimedState A) (time : ℝ)
    (hzero : (path 0).2 ≤ time)
    (hfinite : (timedCandidateIndicesUpTo path time).Finite) :
    ∃ n : ℕ, (path n).2 ≤ time ∧ time < (path (n + 1)).2 := by
  let s : Set ℕ := timedCandidateIndicesUpTo path time
  have h0 : 0 ∈ s := by
    simpa [s, timedCandidateIndicesUpTo] using hzero
  let candidates := hfinite.toFinset
  have hcandidates : candidates.Nonempty := by
    refine ⟨0, ?_⟩
    simpa [candidates] using h0
  let n := candidates.max' hcandidates
  have hnmemCandidates : n ∈ candidates := Finset.max'_mem candidates hcandidates
  have hnmem : n ∈ s := by simpa [candidates] using hnmemCandidates
  have hnextNot : n + 1 ∉ s := by
    intro hnext
    have hnextCandidates : n + 1 ∈ candidates := by
      simpa [candidates] using hnext
    have hle : n + 1 ≤ n := Finset.le_max' candidates (n + 1) hnextCandidates
    omega
  exact ⟨n, by simpa [s, timedCandidateIndicesUpTo] using hnmem,
    by simpa [s, timedCandidateIndicesUpTo, not_le] using hnextNot⟩

/-- The coupling drift evaluated along its real-time interpolation. -/
def ageCouplingRealTimeDrift
    (η : ℝ) (cμ cν hazard : ℝ → ℝ)
    (path : ℕ → TimedState (ℝ × ℝ)) (time : ℝ) : ℝ :=
  nonlinearAgeCouplingDrift η hazard (cμ time) (cν time)
    (ageCouplingRealTimeAges path time).1
    (ageCouplingRealTimeAges path time).2

/-- Cost jump at one candidate, stopped at a deterministic physical time. -/
def ageCouplingStoppedCostIncrement (η time : ℝ)
    (state next : TimedState (ℝ × ℝ)) : ℝ :=
  if (0 ≤ state.2 ∧ state.2 ≤ time) ∧ next.2 ≤ time then
    boundedAgeCost η next.1.1 next.1.2 -
      boundedAgeCost η state.1.1 state.1.2
  else 0

/-- Drift accumulated over the part of one candidate segment lying before a
deterministic physical-time cutoff. -/
def ageCouplingStoppedDriftSegment
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (time : ℝ)
    (state next : TimedState (ℝ × ℝ)) : ℝ :=
  if 0 ≤ state.2 ∧ state.2 ≤ time then
    ∫ s in (0 : ℝ)..min (max (next.2 - state.2) 0) (time - state.2),
      nonlinearAgeCouplingDrift η hazard
        (cμ (state.2 + s)) (cν (state.2 + s))
        (ageCouplingFlow state.1 s).1 (ageCouplingFlow state.1 s).2
  else 0

theorem measurable_ageCouplingStoppedCostIncrement
    (η time : ℝ) : Measurable
      (fun pair : TimedState (ℝ × ℝ) × TimedState (ℝ × ℝ) =>
        ageCouplingStoppedCostIncrement η time pair.1 pair.2) := by
  unfold ageCouplingStoppedCostIncrement
  apply Measurable.ite
  · exact ((measurableSet_le measurable_const
      (measurable_snd.comp measurable_fst)).inter
        (measurableSet_le (measurable_snd.comp measurable_fst)
          measurable_const)).inter
            (measurableSet_le (measurable_snd.comp measurable_snd)
              measurable_const)
  · exact ((continuous_boundedAgeCost_pair η).measurable.comp
      (measurable_fst.comp measurable_snd)).sub
        ((continuous_boundedAgeCost_pair η).measurable.comp
          (measurable_fst.comp measurable_fst))
  · exact measurable_const

theorem ageCouplingStoppedCostIncrement_bound
    (η time : ℝ) (hη : 0 ≤ η)
    (state next : TimedState (ℝ × ℝ)) :
    ‖ageCouplingStoppedCostIncrement η time state next‖ ≤ 1 := by
  unfold ageCouplingStoppedCostIncrement
  split_ifs
  · rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [boundedAgeCost_nonneg (a := next.1.1) (b := next.1.2) hη,
        boundedAgeCost_le_one η state.1.1 state.1.2]
    · linarith [boundedAgeCost_nonneg (a := state.1.1) (b := state.1.2) hη,
        boundedAgeCost_le_one η next.1.1 next.1.2]
  · norm_num

set_option maxHeartbeats 1600000 in
theorem measurable_ageCouplingStoppedDriftSegment
    (η : ℝ) (cμ cν hazard : ℝ → ℝ)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (time : ℝ) :
    Measurable
      (fun pair : TimedState (ℝ × ℝ) × TimedState (ℝ × ℝ) =>
        ageCouplingStoppedDriftSegment η cμ cν hazard time pair.1 pair.2) := by
  let upper : TimedState (ℝ × ℝ) × TimedState (ℝ × ℝ) → ℝ := fun pair =>
    min (max (pair.2.2 - pair.1.2) 0) (time - pair.1.2)
  let g : (TimedState (ℝ × ℝ) × TimedState (ℝ × ℝ)) × ℝ → ℝ := fun z =>
    nonlinearAgeCouplingDrift η hazard
      (cμ (z.1.1.2 + z.2)) (cν (z.1.1.2 + z.2))
      (ageCouplingFlow z.1.1.1 z.2).1 (ageCouplingFlow z.1.1.1 z.2).2
  have hupper : Measurable upper := by
    dsimp [upper]
    fun_prop
  have hg : Measurable g := by
    dsimp [g, ageCouplingFlow]
    unfold nonlinearAgeCouplingDrift multiplierMismatchDrift scalarCouplingDrift
      firstResetChange secondResetChange boundedAgeCost
    fun_prop
  let integrand :
      (TimedState (ℝ × ℝ) × TimedState (ℝ × ℝ)) × ℝ → ℝ := fun z =>
    Set.indicator {z | z.2 ∈ Set.Ioc 0 (upper z.1)} g z
  have hset : MeasurableSet
      {z : (TimedState (ℝ × ℝ) × TimedState (ℝ × ℝ)) × ℝ |
        z.2 ∈ Set.Ioc 0 (upper z.1)} := by
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hupper.comp measurable_fst))
  have hintegrand : StronglyMeasurable integrand :=
    hg.stronglyMeasurable.indicator hset
  have hint : StronglyMeasurable (fun pair => ∫ s, integrand (pair, s)) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := volume)
      hintegrand
  have hguard : MeasurableSet
      {pair : TimedState (ℝ × ℝ) × TimedState (ℝ × ℝ) |
        0 ≤ pair.1.2 ∧ pair.1.2 ≤ time} := by
    exact (measurableSet_le measurable_const
      (measurable_snd.comp measurable_fst)).inter
        (measurableSet_le (measurable_snd.comp measurable_fst)
          measurable_const)
  have hrepr :
      (fun pair : TimedState (ℝ × ℝ) × TimedState (ℝ × ℝ) =>
        ageCouplingStoppedDriftSegment η cμ cν hazard time pair.1 pair.2) =
      fun pair => if 0 ≤ pair.1.2 ∧ pair.1.2 ≤ time then
        ∫ s, integrand (pair, s) else 0 := by
    funext pair
    by_cases hp : 0 ≤ pair.1.2 ∧ pair.1.2 ≤ time
    · rw [if_pos hp, ageCouplingStoppedDriftSegment, if_pos hp]
      have hu : 0 ≤ upper pair :=
        le_min (le_max_right _ _) (sub_nonneg.mpr hp.2)
      rw [intervalIntegral.integral_of_le hu,
        ← integral_indicator measurableSet_Ioc]
      rfl
    · rw [if_neg hp, ageCouplingStoppedDriftSegment, if_neg hp]
  rw [hrepr]
  exact Measurable.ite hguard hint.measurable measurable_const

/-- Uniform absolute bound for the coupling drift under the dominating-rate
hypotheses. -/
theorem norm_ageCouplingDrift_le_dominatingRate
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (state : TimedState (ℝ × ℝ)) :
    ‖nonlinearAgeCouplingDrift η hazard (cμ state.2) (cν state.2)
      state.1.1 state.1.2‖ ≤ ageCouplingDominatingRate C H := by
  rw [Real.norm_eq_abs]
  exact (abs_nonlinearAgeCouplingDrift_le_totalRate η cμ cν hazard state hη
    (fun t => (hcμBounds t).1) (fun t => (hcνBounds t).1)
    (fun a => (hhazardBounds a).1)).trans
      (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
        hhazardBounds state)

theorem ageCouplingStoppedDriftSegment_bound
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H time : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (htime : 0 ≤ time)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (state next : TimedState (ℝ × ℝ)) :
    ‖ageCouplingStoppedDriftSegment η cμ cν hazard time state next‖ ≤
      ageCouplingDominatingRate C H * time := by
  unfold ageCouplingStoppedDriftSegment
  split_ifs with hs
  · have hu0 : 0 ≤ min (max (next.2 - state.2) 0) (time - state.2) :=
      le_min (le_max_right _ _) (sub_nonneg.mpr hs.2)
    have hut : min (max (next.2 - state.2) 0) (time - state.2) ≤ time :=
      (min_le_right _ _).trans (sub_le_self time hs.1)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ))
      (b := min (max (next.2 - state.2) 0) (time - state.2))
      (C := ageCouplingDominatingRate C H)
      (fun s _hs => norm_ageCouplingDrift_le_dominatingRate η cμ cν hazard
        C H hη hC hcμBounds hcνBounds hhazardBounds
          (timedFlow ageCouplingFlow state s))
    rw [sub_zero, abs_of_nonneg hu0] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left hut
      (ageCouplingDominatingRate_pos C H hC
        ((hhazardBounds 0).1.trans (hhazardBounds 0).2)).le)
  · exact norm_zero.trans_le (mul_nonneg
      (ageCouplingDominatingRate_pos C H hC
        ((hhazardBounds 0).1.trans (hhazardBounds 0).2)).le htime)

set_option maxHeartbeats 3200000 in
/-- One-step stopped compensator for the coupling cost. -/
theorem integral_ageCouplingCandidate_stoppedCost_eq_stoppedDrift
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H time : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (state : TimedState (ℝ × ℝ)) (hstateTime : state.2 ≤ time) :
    (∫ next,
        (if next.2 ≤ time then
          boundedAgeCost η next.1.1 next.1.2 -
            boundedAgeCost η state.1.1 state.1.2
        else 0)
      ∂timedCandidateKernel (ageCouplingRate cμ cν hazard) ageCouplingReset
        ageCouplingFlow (ageCouplingDominatingRate C H)
        (ageCouplingDominatingRate_pos C H hC hH)
        (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
          (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
        (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
          hhazardBounds)
        (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
        measurable_ageCouplingApplyMark measurable_ageCouplingFlow state) =
      ∫ gap,
        (∫ s in (0 : ℝ)..min (max gap 0) (time - state.2),
          nonlinearAgeCouplingDrift η hazard
            (cμ (state.2 + s)) (cν (state.2 + s))
            (ageCouplingFlow state.1 s).1 (ageCouplingFlow state.1 s).2)
        ∂expMeasure (ageCouplingDominatingRate C H) := by
  let Λ := ageCouplingDominatingRate C H
  have hΛ : 0 < Λ := ageCouplingDominatingRate_pos C H hC hH
  let rate := ageCouplingRate cμ cν hazard
  let K := timedCandidateKernel rate ageCouplingReset ageCouplingFlow Λ hΛ
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  let F := exponentialFlowKernel (timedFlow ageCouplingFlow) Λ
    (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow)
  let observed : TimedState (ℝ × ℝ) → ℝ := fun next =>
    if next.2 ≤ time then boundedAgeCost η next.1.1 next.1.2 -
      boundedAgeCost η state.1.1 state.1.2 else 0
  let q : ℝ → ℝ := fun gap =>
    nonlinearAgeCouplingDrift η hazard
      (cμ (state.2 + gap)) (cν (state.2 + gap))
      (ageCouplingFlow state.1 gap).1 (ageCouplingFlow state.1 gap).2
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov rate
    ageCouplingReset ageCouplingFlow Λ hΛ
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  letI : IsProbabilityMeasure (K state) := inferInstance
  have hobserved : Measurable observed := by
    dsimp [observed]
    exact Measurable.ite
      (measurableSet_le measurable_snd measurable_const)
      ((continuous_boundedAgeCost_pair η).measurable.comp measurable_fst |>.sub
        measurable_const) measurable_const
  have hobservedInt : Integrable observed (K state) := by
    apply Integrable.of_bound hobserved.aestronglyMeasurable 1
    exact ae_of_all _ fun next => by
      dsimp [observed]
      split_ifs
      · rw [abs_le]
        constructor
        · linarith [boundedAgeCost_nonneg (a := next.1.1) (b := next.1.2) hη,
            boundedAgeCost_le_one η state.1.1 state.1.2]
        · linarith [boundedAgeCost_nonneg (a := state.1.1) (b := state.1.2) hη,
            boundedAgeCost_le_one η next.1.1 next.1.2]
      · norm_num
  have hqMeasurable : Measurable q := by
    dsimp [q, ageCouplingFlow]
    unfold nonlinearAgeCouplingDrift multiplierMismatchDrift scalarCouplingDrift
      firstResetChange secondResetChange boundedAgeCost
    fun_prop
  have hqBound (gap : ℝ) : ‖q gap‖ ≤ Λ := by
    simpa [q, Λ, timedFlow] using
      norm_ageCouplingDrift_le_dominatingRate η cμ cν hazard C H hη hC
        hcμBounds hcνBounds hhazardBounds
        (timedFlow ageCouplingFlow state gap)
  have hmarkExpectation (gap : ℝ) :
      markStepExpectation rate (timedReset ageCouplingReset) Λ
          (timedFlow ageCouplingFlow state gap) observed =
        if state.2 + gap ≤ time then q gap / Λ else 0 := by
    let flowed := timedFlow ageCouplingFlow state gap
    by_cases ht : state.2 + gap ≤ time
    · rw [if_pos ht]
      have hgen := ageCoupling_markStepExpectation_generator η cμ cν hazard Λ
        flowed hΛ.ne'
      have hsame : markStepExpectation rate (timedReset ageCouplingReset) Λ
          flowed observed =
          markStepExpectation rate (timedReset ageCouplingReset) Λ flowed
              (fun timed => boundedAgeCost η timed.1.1 timed.1.2) -
            boundedAgeCost η flowed.1.1 flowed.1.2 := by
        simp only [markStepExpectation]
        simp [observed, ht, timedReset, ageCouplingFlow_preserves_cost, flowed]
        unfold totalMarkRate
        simp only [Fin.sum_univ_three]
        ring
      rw [hsame]
      exact (eq_div_iff hΛ.ne').2
        (by simpa [q, rate, flowed, mul_comm] using hgen)
    · rw [if_neg ht]
      simp only [markStepExpectation]
      simp [observed, ht, timedReset]
  have hflowMap : F state = (expMeasure Λ).map
      (timedFlow ageCouplingFlow state) := by
    simpa [F] using exponentialFlowKernel_apply_eq_map
      (timedFlow ageCouplingFlow) Λ hΛ
      (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow) state
  have hmarkMeasurable : Measurable (fun flowed : TimedState (ℝ × ℝ) =>
      markStepExpectation rate (timedReset ageCouplingReset) Λ flowed observed) := by
    unfold markStepExpectation
    have htotal : Measurable (totalMarkRate rate) :=
      measurable_totalMarkRate rate
        (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    have hidle : Measurable (fun flowed =>
        (1 - totalMarkRate rate flowed / Λ) * observed flowed) :=
      (measurable_const.sub (htotal.div_const Λ)).mul hobserved
    apply Measurable.add
    · exact hidle
    · apply Finset.measurable_sum
      intro mark _hmark
      have hr : Measurable (fun flowed => rate flowed mark) :=
        measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard mark
      have hreset : Measurable (fun flowed : TimedState (ℝ × ℝ) =>
          timedReset ageCouplingReset mark flowed) := by
        fin_cases mark <;> norm_num [timedReset, ageCouplingReset] <;> fun_prop
      exact (hr.div_const Λ).mul (hobserved.comp hreset)
  change (∫ next, observed next ∂K state) = _
  calc
    (∫ next, observed next ∂K state) =
        ∫ flowed, markStepExpectation rate (timedReset ageCouplingReset) Λ
          flowed observed ∂F state := by
      simpa [K, F, rate, Λ] using
        integral_timedCandidateKernel_eq_integral_markStepExpectation rate
          ageCouplingReset ageCouplingFlow Λ hΛ
          (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
            (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
          (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
            hhazardBounds)
          (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
          measurable_ageCouplingApplyMark measurable_ageCouplingFlow observed
          hobserved state hobservedInt
    _ = ∫ gap, markStepExpectation rate (timedReset ageCouplingReset) Λ
          (timedFlow ageCouplingFlow state gap) observed ∂expMeasure Λ := by
      rw [hflowMap, integral_map]
      · have hm : Measurable (timedFlow ageCouplingFlow state) :=
          (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow).comp
            (measurable_const.prodMk measurable_id)
        exact hm.aemeasurable
      · exact hmarkMeasurable.aestronglyMeasurable
    _ = ∫ gap, (if state.2 + gap ≤ time then q gap / Λ else 0)
          ∂expMeasure Λ := by
      apply integral_congr_ae
      exact ae_of_all _ hmarkExpectation
    _ = _ := by
      have hset : (fun gap => if state.2 + gap ≤ time then q gap / Λ else 0) =
          Set.indicator (Set.Iic (time - state.2)) (fun gap => q gap / Λ) := by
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
        exact ⟨fun hg => ⟨hgap, hg⟩, fun hg => hg.2⟩
      rw [MeasureTheory.Measure.restrict_congr_set hsets]
      exact ExponentialCompensator.setIntegral_div_expMeasure_eq_integral_stopped
        Λ (time - state.2) Λ hΛ (sub_nonneg.mpr hstateTime) q hqMeasurable hqBound

set_option maxHeartbeats 2400000 in
/-- Kernel form of the one-step stopped compensator, made valid on every
timed state by the explicit current-time guard. -/
theorem integral_ageCouplingCandidate_stoppedIncrement_eq_segment
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H time : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (state : TimedState (ℝ × ℝ)) :
    (∫ next, ageCouplingStoppedCostIncrement η time state next
      ∂timedCandidateKernel (ageCouplingRate cμ cν hazard) ageCouplingReset
        ageCouplingFlow (ageCouplingDominatingRate C H)
        (ageCouplingDominatingRate_pos C H hC hH)
        (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
          (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
        (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
          hhazardBounds)
        (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
        measurable_ageCouplingApplyMark measurable_ageCouplingFlow state) =
      ∫ next, ageCouplingStoppedDriftSegment η cμ cν hazard time state next
      ∂timedCandidateKernel (ageCouplingRate cμ cν hazard) ageCouplingReset
        ageCouplingFlow (ageCouplingDominatingRate C H)
        (ageCouplingDominatingRate_pos C H hC hH)
        (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
          (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
        (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
          hhazardBounds)
        (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
        measurable_ageCouplingApplyMark measurable_ageCouplingFlow state := by
  let Λ := ageCouplingDominatingRate C H
  have hΛ : 0 < Λ := ageCouplingDominatingRate_pos C H hC hH
  let K := timedCandidateKernel (ageCouplingRate cμ cν hazard)
    ageCouplingReset ageCouplingFlow Λ hΛ
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  by_cases hs : 0 ≤ state.2 ∧ state.2 ≤ time
  · rw [show (∫ next, ageCouplingStoppedCostIncrement η time state next
        ∂K state) = ∫ next, (if next.2 ≤ time then
          boundedAgeCost η next.1.1 next.1.2 -
            boundedAgeCost η state.1.1 state.1.2 else 0) ∂K state by
      apply integral_congr_ae
      exact ae_of_all _ fun next => by
        simp [ageCouplingStoppedCostIncrement, hs]]
    rw [integral_ageCouplingCandidate_stoppedCost_eq_stoppedDrift η cμ cν
      hazard C H time hη hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν
      hhazard state hs.2]
    let gap : TimedState (ℝ × ℝ) → ℝ := fun next => next.2 - state.2
    let segmentGap : ℝ → ℝ := fun dt =>
      ∫ s in (0 : ℝ)..min (max dt 0) (time - state.2),
        nonlinearAgeCouplingDrift η hazard
          (cμ (state.2 + s)) (cν (state.2 + s))
          (ageCouplingFlow state.1 s).1 (ageCouplingFlow state.1 s).2
    have hgap : Measurable gap := by
      dsimp [gap]
      fun_prop
    have hgapLaw : (K state).map gap = expMeasure Λ := by
      simpa [K, Λ, gap] using timedCandidateKernel_gap_map
        (ageCouplingRate cμ cν hazard) ageCouplingReset ageCouplingFlow Λ hΛ
        (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
          (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
        (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
          hhazardBounds)
        (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
        measurable_ageCouplingApplyMark measurable_ageCouplingFlow state
    have hsegment : Measurable (fun next =>
        ageCouplingStoppedDriftSegment η cμ cν hazard time state next) :=
      (measurable_ageCouplingStoppedDriftSegment η cμ cν hazard hcμ hcν
        hhazard time).comp (measurable_const.prodMk measurable_id)
    have hsegmentGap : Measurable segmentGap := by
      have hcanonical : Measurable (fun dt : ℝ =>
          (state.1, state.2 + dt)) := measurable_const.prodMk
            (measurable_const.add measurable_id)
      have hcomp := hsegment.comp hcanonical
      have heq : (fun dt => ageCouplingStoppedDriftSegment η cμ cν hazard
          time state (state.1, state.2 + dt)) = segmentGap := by
        funext dt
        simp [ageCouplingStoppedDriftSegment, segmentGap, hs]
      rw [← heq]
      exact hcomp
    calc
      (∫ dt, segmentGap dt ∂expMeasure Λ) =
          ∫ dt, segmentGap dt ∂(K state).map gap := by rw [hgapLaw]
      _ = ∫ next, segmentGap (gap next) ∂K state := by
        rw [integral_map hgap.aemeasurable hsegmentGap.aestronglyMeasurable]
      _ = ∫ next, ageCouplingStoppedDriftSegment η cμ cν hazard time
          state next ∂K state := by
        apply integral_congr_ae
        exact ae_of_all _ fun next => by
          simp [segmentGap, gap, ageCouplingStoppedDriftSegment, hs]
  · apply integral_congr_ae
    exact ae_of_all _ fun next => by
      simp [ageCouplingStoppedCostIncrement, ageCouplingStoppedDriftSegment, hs]

set_option maxHeartbeats 3200000 in
/-- Finite deterministic truncations can be compensated term by term under
the constructed trajectory law. -/
theorem integral_sum_ageCouplingStoppedCost_eq_driftSegment
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H time : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ] (N : ℕ) :
    (∫ path, ∑ j ∈ Finset.range N,
        ageCouplingStoppedCostIncrement η time (path j) (path (j + 1))
      ∂ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
        hcνBounds hhazardBounds hcμ hcν hhazard Γ) =
      ∫ path, ∑ j ∈ Finset.range N,
        ageCouplingStoppedDriftSegment η cμ cν hazard time
          (path j) (path (j + 1))
      ∂ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
        hcνBounds hhazardBounds hcμ hcν hhazard Γ := by
  let Λ := ageCouplingDominatingRate C H
  have hΛ : 0 < Λ := ageCouplingDominatingRate_pos C H hC hH
  let K := timedCandidateKernel (ageCouplingRate cμ cν hazard)
    ageCouplingReset ageCouplingFlow Λ hΛ
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  letI : IsMarkovKernel K := timedCandidateKernel_isMarkov
    (ageCouplingRate cμ cν hazard) ageCouplingReset ageCouplingFlow Λ hΛ
    (ageCouplingRate_nonneg cμ cν hazard (fun t => (hcμBounds t).1)
      (fun t => (hcνBounds t).1) (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow
  let initial : Measure (TimedState (ℝ × ℝ)) := Γ.map (fun ages => (ages, 0))
  letI : IsProbabilityMeasure initial := Measure.isProbabilityMeasure_map (by fun_prop)
  let P := FinitePDMP.homogeneousTrajectoryMeasureFrom K initial
  letI : IsProbabilityMeasure P := inferInstance
  have hjumpMeasurable (j : ℕ) : Measurable (fun path : ℕ → TimedState (ℝ × ℝ) =>
      ageCouplingStoppedCostIncrement η time (path j) (path (j + 1))) :=
    (measurable_ageCouplingStoppedCostIncrement η time).comp
      ((measurable_pi_apply j : Measurable
        (fun path : ℕ → TimedState (ℝ × ℝ) => path j)).prodMk
          (measurable_pi_apply (j + 1)))
  have hsegmentMeasurable (j : ℕ) : Measurable
      (fun path : ℕ → TimedState (ℝ × ℝ) =>
        ageCouplingStoppedDriftSegment η cμ cν hazard time
          (path j) (path (j + 1))) :=
    (measurable_ageCouplingStoppedDriftSegment η cμ cν hazard hcμ hcν
      hhazard time).comp
        ((measurable_pi_apply j : Measurable
          (fun path : ℕ → TimedState (ℝ × ℝ) => path j)).prodMk
            (measurable_pi_apply (j + 1)))
  have hjumpInt (j : ℕ) : Integrable (fun path : ℕ → TimedState (ℝ × ℝ) =>
      ageCouplingStoppedCostIncrement η time (path j) (path (j + 1))) P := by
    apply Integrable.of_bound (hjumpMeasurable j).aestronglyMeasurable 1
    exact ae_of_all _ fun path =>
      ageCouplingStoppedCostIncrement_bound η time hη (path j) (path (j + 1))
  have hsegmentInt (j : ℕ) : Integrable
      (fun path : ℕ → TimedState (ℝ × ℝ) =>
        ageCouplingStoppedDriftSegment η cμ cν hazard time
          (path j) (path (j + 1))) P := by
    apply Integrable.of_bound (hsegmentMeasurable j).aestronglyMeasurable
      (ageCouplingDominatingRate C H * time)
    exact ae_of_all _ fun path => ageCouplingStoppedDriftSegment_bound η cμ cν
      hazard C H time hη hC htime hcμBounds hcνBounds hhazardBounds
        (path j) (path (j + 1))
  have hone (j : ℕ) :
      (∫ path, ageCouplingStoppedCostIncrement η time
          (path j) (path (j + 1)) ∂P) =
        ∫ path, ageCouplingStoppedDriftSegment η cμ cν hazard time
          (path j) (path (j + 1)) ∂P := by
    let lastIndex : Finset.Iic j := ⟨j, Finset.mem_Iic.mpr le_rfl⟩
    let fJump : (((i : Finset.Iic j) → TimedState (ℝ × ℝ)) ×
        TimedState (ℝ × ℝ)) → ℝ := fun pair =>
      ageCouplingStoppedCostIncrement η time (pair.1 lastIndex) pair.2
    let fSegment : (((i : Finset.Iic j) → TimedState (ℝ × ℝ)) ×
        TimedState (ℝ × ℝ)) → ℝ := fun pair =>
      ageCouplingStoppedDriftSegment η cμ cν hazard time
        (pair.1 lastIndex) pair.2
    have hcurrent : Measurable (fun pair :
        (((i : Finset.Iic j) → TimedState (ℝ × ℝ)) × TimedState (ℝ × ℝ)) =>
          pair.1 lastIndex) := (measurable_pi_apply lastIndex).comp measurable_fst
    have hfJump : Measurable fJump :=
      (measurable_ageCouplingStoppedCostIncrement η time).comp
        (hcurrent.prodMk measurable_snd)
    have hfSegment : Measurable fSegment :=
      (measurable_ageCouplingStoppedDriftSegment η cμ cν hazard hcμ hcν
        hhazard time).comp (hcurrent.prodMk measurable_snd)
    have hleft := FinitePDMP.integral_homogeneousTrajectoryMeasureFrom_next
      K initial j fJump hfJump 1 (fun pair =>
        ageCouplingStoppedCostIncrement_bound η time hη
          (pair.1 lastIndex) pair.2)
    have hright := FinitePDMP.integral_homogeneousTrajectoryMeasureFrom_next
      K initial j fSegment hfSegment (ageCouplingDominatingRate C H * time)
      (fun pair => ageCouplingStoppedDriftSegment_bound η cμ cν hazard C H
        time hη hC htime hcμBounds hcνBounds hhazardBounds
          (pair.1 lastIndex) pair.2)
    rw [show (∫ path, ageCouplingStoppedCostIncrement η time
        (path j) (path (j + 1)) ∂P) =
      ∫ path, fJump (Preorder.frestrictLe j path, path (j + 1)) ∂P by rfl,
      hleft]
    rw [show (∫ path, ageCouplingStoppedDriftSegment η cμ cν hazard time
        (path j) (path (j + 1)) ∂P) =
      ∫ path, fSegment (Preorder.frestrictLe j path, path (j + 1)) ∂P by rfl,
      hright]
    apply integral_congr_ae
    exact ae_of_all _ fun path =>
      integral_ageCouplingCandidate_stoppedIncrement_eq_segment η cμ cν
        hazard C H time hη hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν
        hhazard (path j)
  change (∫ path, ∑ j ∈ Finset.range N,
      ageCouplingStoppedCostIncrement η time (path j) (path (j + 1)) ∂P) =
    ∫ path, ∑ j ∈ Finset.range N,
      ageCouplingStoppedDriftSegment η cμ cν hazard time
        (path j) (path (j + 1)) ∂P
  rw [integral_finsetSum _ (fun j _hj => hjumpInt j),
    integral_finsetSum _ (fun j _hj => hsegmentInt j)]
  exact Finset.sum_congr rfl fun j _hj => hone j

theorem measurable_ageCouplingRealTimeDrift
    (η : ℝ) (cμ cν hazard : ℝ → ℝ)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) :
    Measurable (fun pair : (ℕ → TimedState (ℝ × ℝ)) × ℝ =>
      ageCouplingRealTimeDrift η cμ cν hazard pair.1 pair.2) := by
  have hages : Measurable (fun pair : (ℕ → TimedState (ℝ × ℝ)) × ℝ =>
      ageCouplingRealTimeAges pair.1 pair.2) :=
    measurable_ageCouplingRealTimeAges
  have ha : Measurable (fun pair : (ℕ → TimedState (ℝ × ℝ)) × ℝ =>
      (ageCouplingRealTimeAges pair.1 pair.2).1) := hages.fst
  have hb : Measurable (fun pair : (ℕ → TimedState (ℝ × ℝ)) × ℝ =>
      (ageCouplingRealTimeAges pair.1 pair.2).2) := hages.snd
  unfold ageCouplingRealTimeDrift nonlinearAgeCouplingDrift
    multiplierMismatchDrift scalarCouplingDrift firstResetChange
    secondResetChange boundedAgeCost
  fun_prop

theorem norm_ageCouplingRealTimeDrift_le
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (path : ℕ → TimedState (ℝ × ℝ)) (time : ℝ) :
    ‖ageCouplingRealTimeDrift η cμ cν hazard path time‖ ≤
      ageCouplingDominatingRate C H := by
  exact norm_ageCouplingDrift_le_dominatingRate η cμ cν hazard C H hη hC
    hcμBounds hcνBounds hhazardBounds
      (ageCouplingRealTimeAges path time, time)

theorem ageCouplingRealTimeDrift_intervalIntegrable
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (path : ℕ → TimedState (ℝ × ℝ)) (a b : ℝ) :
    IntervalIntegrable (ageCouplingRealTimeDrift η cμ cν hazard path)
      volume a b := by
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound (by simp [Real.volume_uIoc])
    ((measurable_ageCouplingRealTimeDrift η cμ cν hazard hcμ hcν hhazard).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
    (ageCouplingDominatingRate C H)
  exact ae_restrict_of_forall_mem measurableSet_uIoc fun time _htime =>
    norm_ageCouplingRealTimeDrift_le η cμ cν hazard C H hη hC hcμBounds
      hcνBounds hhazardBounds path time

theorem ageCouplingStoppedDriftSegment_eq_candidateIntegral
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (time : ℝ)
    (path : ℕ → TimedState (ℝ × ℝ))
    (hstrict : StrictMono (fun n => (path n).2)) (j : ℕ)
    (hstate0 : 0 ≤ (path j).2) (hnext : (path (j + 1)).2 ≤ time) :
    ageCouplingStoppedDriftSegment η cμ cν hazard time
        (path j) (path (j + 1)) =
      ∫ s in (path j).2..(path (j + 1)).2,
        ageCouplingRealTimeDrift η cμ cν hazard path s := by
  have hgap : 0 ≤ (path (j + 1)).2 - (path j).2 :=
    sub_nonneg.mpr (hstrict.monotone (Nat.le_succ j))
  have hjtime : (path j).2 ≤ time :=
    (hstrict.monotone (Nat.le_succ j)).trans hnext
  have hgapLe : (path (j + 1)).2 - (path j).2 ≤ time - (path j).2 :=
    sub_le_sub_right hnext _
  unfold ageCouplingStoppedDriftSegment
  rw [if_pos ⟨hstate0, hjtime⟩, max_eq_left hgap, min_eq_left hgapLe]
  let qLocal : ℝ → ℝ := fun u => nonlinearAgeCouplingDrift η hazard
    (cμ ((path j).2 + u)) (cν ((path j).2 + u))
    (ageCouplingFlow (path j).1 u).1 (ageCouplingFlow (path j).1 u).2
  let shifted : ℝ → ℝ := fun s => nonlinearAgeCouplingDrift η hazard
    (cμ s) (cν s)
    (ageCouplingFlow (path j).1 (s - (path j).2)).1
    (ageCouplingFlow (path j).1 (s - (path j).2)).2
  have hshift : (∫ u in (0 : ℝ)..(path (j + 1)).2 - (path j).2, qLocal u) =
      ∫ s in (path j).2..(path (j + 1)).2, shifted s := by
    have h := intervalIntegral.integral_comp_add_right shifted (path j).2
      (a := (0 : ℝ)) (b := (path (j + 1)).2 - (path j).2)
    simpa [qLocal, shifted, sub_eq_add_neg, add_assoc, add_comm] using h
  rw [hshift]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    Measure.ae_ne (volume.restrict (Set.uIoc (path j).2 (path (j + 1)).2))
      (path (j + 1)).2] with s hs hne
  have hjle : (path j).2 ≤ (path (j + 1)).2 :=
    hstrict.monotone (Nat.le_succ j)
  rw [Set.uIoc_of_le hjle] at hs
  have hslt : s < (path (j + 1)).2 := lt_of_le_of_ne hs.2 hne
  unfold ageCouplingRealTimeDrift
  rw [ageCouplingRealTimeAges_eq_between path hstrict j s hs.1.le hslt]

theorem ageCouplingStoppedDriftSegment_eq_finalIntegral
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (time : ℝ)
    (path : ℕ → TimedState (ℝ × ℝ))
    (hstrict : StrictMono (fun n => (path n).2)) (n : ℕ)
    (hstate0 : 0 ≤ (path n).2) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    ageCouplingStoppedDriftSegment η cμ cν hazard time
        (path n) (path (n + 1)) =
      ∫ s in (path n).2..time,
        ageCouplingRealTimeDrift η cμ cν hazard path s := by
  have hgap : 0 ≤ (path (n + 1)).2 - (path n).2 :=
    sub_nonneg.mpr (hstrict.monotone (Nat.le_succ n))
  have hpartial : time - (path n).2 ≤ (path (n + 1)).2 - (path n).2 :=
    sub_le_sub_right hupper.le _
  unfold ageCouplingStoppedDriftSegment
  rw [if_pos ⟨hstate0, hlower⟩, max_eq_left hgap, min_eq_right hpartial]
  let qLocal : ℝ → ℝ := fun u => nonlinearAgeCouplingDrift η hazard
    (cμ ((path n).2 + u)) (cν ((path n).2 + u))
    (ageCouplingFlow (path n).1 u).1 (ageCouplingFlow (path n).1 u).2
  let shifted : ℝ → ℝ := fun s => nonlinearAgeCouplingDrift η hazard
    (cμ s) (cν s)
    (ageCouplingFlow (path n).1 (s - (path n).2)).1
    (ageCouplingFlow (path n).1 (s - (path n).2)).2
  have hshift : (∫ u in (0 : ℝ)..time - (path n).2, qLocal u) =
      ∫ s in (path n).2..time, shifted s := by
    have h := intervalIntegral.integral_comp_add_right shifted (path n).2
      (a := (0 : ℝ)) (b := time - (path n).2)
    simpa [qLocal, shifted, sub_eq_add_neg, add_assoc, add_comm] using h
  rw [hshift]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Set.Icc (path n).2 time := by
    simpa [Set.uIcc_of_le hlower] using hs
  unfold ageCouplingRealTimeDrift
  rw [ageCouplingRealTimeAges_eq_between path hstrict n s hs'.1
    (hs'.2.trans_lt hupper)]

set_option maxHeartbeats 2400000 in
theorem sum_ageCouplingStoppedDriftSegment_eq_integral
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H time : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (path : ℕ → TimedState (ℝ × ℝ)) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    (∑ j ∈ Finset.range (n + 1),
      ageCouplingStoppedDriftSegment η cμ cν hazard time
        (path j) (path (j + 1))) =
      ∫ s in (0 : ℝ)..time,
        ageCouplingRealTimeDrift η cμ cν hazard path s := by
  let drift := ageCouplingRealTimeDrift η cμ cν hazard path
  have hstate0 (j : ℕ) : 0 ≤ (path j).2 := by
    rw [← hzero]
    exact hstrict.monotone (Nat.zero_le j)
  have hint (a b : ℝ) : IntervalIntegrable drift volume a b :=
    ageCouplingRealTimeDrift_intervalIntegrable η cμ cν hazard C H hη hC
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard path a b
  have hsum : (∑ j ∈ Finset.range n,
      ∫ s in (path j).2..(path (j + 1)).2, drift s) =
      ∫ s in (path 0).2..(path n).2, drift s := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := drift) (μ := volume) (a := fun j => (path j).2)
      (Nat.zero_le n) (fun j _hj => hint _ _)
  rw [Finset.sum_range_succ]
  calc
    (∑ j ∈ Finset.range n,
        ageCouplingStoppedDriftSegment η cμ cν hazard time
          (path j) (path (j + 1))) +
        ageCouplingStoppedDriftSegment η cμ cν hazard time
          (path n) (path (n + 1)) =
      (∑ j ∈ Finset.range n,
        ∫ s in (path j).2..(path (j + 1)).2, drift s) +
        ∫ s in (path n).2..time, drift s := by
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        exact ageCouplingStoppedDriftSegment_eq_candidateIntegral η cμ cν
          hazard time path hstrict j (hstate0 j)
            ((hstrict.monotone (Nat.succ_le_iff.mpr
              (Finset.mem_range.mp hj))).trans hlower)
      · exact ageCouplingStoppedDriftSegment_eq_finalIntegral η cμ cν hazard
          time path hstrict n (hstate0 n) hlower hupper
    _ = (∫ s in (path 0).2..(path n).2, drift s) +
        ∫ s in (path n).2..time, drift s := by rw [hsum]
    _ = ∫ s in (path 0).2..time, drift s :=
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
    _ = ∫ s in (0 : ℝ)..time,
        ageCouplingRealTimeDrift η cμ cν hazard path s := by simp [drift, hzero]

theorem sum_range_ageCouplingCost_sub
    (η : ℝ) (path : ℕ → TimedState (ℝ × ℝ)) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      (boundedAgeCost η (path (j + 1)).1.1 (path (j + 1)).1.2 -
        boundedAgeCost η (path j).1.1 (path j).1.2)) =
      boundedAgeCost η (path N).1.1 (path N).1.2 -
        boundedAgeCost η (path 0).1.1 (path 0).1.2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem sum_ageCouplingStoppedCostIncrement_eq_prefix
    (η time : ℝ) (path : ℕ → TimedState (ℝ × ℝ))
    (hzero : (path 0).2 = 0) (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (_htime : 0 ≤ time) (hlower : (path n).2 ≤ time)
    (hN : N ≤ n) :
    (∑ j ∈ Finset.range N,
      ageCouplingStoppedCostIncrement η time (path j) (path (j + 1))) =
      boundedAgeCost η (path N).1.1 (path N).1.2 -
        boundedAgeCost η (path 0).1.1 (path 0).1.2 := by
  rw [← sum_range_ageCouplingCost_sub η path N]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j < N := Finset.mem_range.mp hj
  have hjnext : (path (j + 1)).2 ≤ time :=
    (hstrict.monotone ((Nat.succ_le_iff.mpr hjN).trans hN)).trans hlower
  have hjtime : (path j).2 ≤ time :=
    (hstrict.monotone (Nat.le_succ j)).trans hjnext
  have hj0 : 0 ≤ (path j).2 := by
    rw [← hzero]
    exact hstrict.monotone (Nat.zero_le j)
  simp [ageCouplingStoppedCostIncrement, hj0, hjtime, hjnext]

theorem sum_ageCouplingStoppedCostIncrement_eq_cutoff
    (η time : ℝ) (path : ℕ → TimedState (ℝ × ℝ))
    (hzero : (path 0).2 = 0) (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (htime : 0 ≤ time) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) (hN : n ≤ N) :
    (∑ j ∈ Finset.range N,
      ageCouplingStoppedCostIncrement η time (path j) (path (j + 1))) =
      boundedAgeCost η (path n).1.1 (path n).1.2 -
        boundedAgeCost η (path 0).1.1 (path 0).1.2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero =>
      exact sum_ageCouplingStoppedCostIncrement_eq_prefix η time path hzero
        hstrict n n htime hlower le_rfl
  | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih (by omega)]
      have hpast : time < (path (n + k + 1)).2 :=
        hupper.trans_le (hstrict.monotone (by omega))
      simp [ageCouplingStoppedCostIncrement, not_le.mpr hpast]

theorem norm_sum_ageCouplingStoppedCostIncrement_le
    (η time : ℝ) (hη : 0 ≤ η)
    (path : ℕ → TimedState (ℝ × ℝ))
    (hzero : (path 0).2 = 0) (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (htime : 0 ≤ time) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    ‖∑ j ∈ Finset.range N,
      ageCouplingStoppedCostIncrement η time (path j) (path (j + 1))‖ ≤ 1 := by
  by_cases hN : N ≤ n
  · rw [sum_ageCouplingStoppedCostIncrement_eq_prefix η time path hzero hstrict
      n N htime hlower hN, Real.norm_eq_abs, abs_le]
    constructor
    · linarith [boundedAgeCost_nonneg (a := (path N).1.1)
        (b := (path N).1.2) hη,
        boundedAgeCost_le_one η (path 0).1.1 (path 0).1.2]
    · linarith [boundedAgeCost_nonneg (a := (path 0).1.1)
        (b := (path 0).1.2) hη,
        boundedAgeCost_le_one η (path N).1.1 (path N).1.2]
  · rw [sum_ageCouplingStoppedCostIncrement_eq_cutoff η time path hzero hstrict
      n N htime hlower hupper (Nat.le_of_lt (lt_of_not_ge hN)),
      Real.norm_eq_abs, abs_le]
    constructor
    · linarith [boundedAgeCost_nonneg (a := (path n).1.1)
        (b := (path n).1.2) hη,
        boundedAgeCost_le_one η (path 0).1.1 (path 0).1.2]
    · linarith [boundedAgeCost_nonneg (a := (path 0).1.1)
        (b := (path 0).1.2) hη,
        boundedAgeCost_le_one η (path n).1.1 (path n).1.2]

theorem sum_ageCouplingStoppedDriftSegment_prefix_eq_integral
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H time : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (path : ℕ → TimedState (ℝ × ℝ)) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (N : ℕ) (hNtime : (path N).2 ≤ time) :
    (∑ j ∈ Finset.range N,
      ageCouplingStoppedDriftSegment η cμ cν hazard time
        (path j) (path (j + 1))) =
      ∫ s in (0 : ℝ)..(path N).2,
        ageCouplingRealTimeDrift η cμ cν hazard path s := by
  let drift := ageCouplingRealTimeDrift η cμ cν hazard path
  have hstate0 (j : ℕ) : 0 ≤ (path j).2 := by
    rw [← hzero]
    exact hstrict.monotone (Nat.zero_le j)
  have hint (a b : ℝ) : IntervalIntegrable drift volume a b :=
    ageCouplingRealTimeDrift_intervalIntegrable η cμ cν hazard C H hη hC
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard path a b
  have hsum : (∑ j ∈ Finset.range N,
      ∫ s in (path j).2..(path (j + 1)).2, drift s) =
      ∫ s in (path 0).2..(path N).2, drift s := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := drift) (μ := volume) (a := fun j => (path j).2)
      (Nat.zero_le N) (fun j _hj => hint _ _)
  calc
    (∑ j ∈ Finset.range N,
      ageCouplingStoppedDriftSegment η cμ cν hazard time
        (path j) (path (j + 1))) =
      ∑ j ∈ Finset.range N,
        ∫ s in (path j).2..(path (j + 1)).2, drift s := by
      apply Finset.sum_congr rfl
      intro j hj
      exact ageCouplingStoppedDriftSegment_eq_candidateIntegral η cμ cν hazard
        time path hstrict j (hstate0 j)
          ((hstrict.monotone (Nat.succ_le_iff.mpr
            (Finset.mem_range.mp hj))).trans hNtime)
    _ = ∫ s in (path 0).2..(path N).2, drift s := hsum
    _ = ∫ s in (0 : ℝ)..(path N).2,
        ageCouplingRealTimeDrift η cμ cν hazard path s := by simp [drift, hzero]

theorem sum_ageCouplingStoppedDriftSegment_eq_integral_of_cutoff_le
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H time : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (path : ℕ → TimedState (ℝ × ℝ)) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) (hN : n + 1 ≤ N) :
    (∑ j ∈ Finset.range N,
      ageCouplingStoppedDriftSegment η cμ cν hazard time
        (path j) (path (j + 1))) =
      ∫ s in (0 : ℝ)..time,
        ageCouplingRealTimeDrift η cμ cν hazard path s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero =>
      exact sum_ageCouplingStoppedDriftSegment_eq_integral η cμ cν hazard C H
        time hη hC hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard path
        hzero hstrict n hlower hupper
  | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih (by omega)]
      have hpast : time < (path (n + 1 + k)).2 :=
        hupper.trans_le (hstrict.monotone (by omega))
      simp [ageCouplingStoppedDriftSegment, not_le.mpr hpast]

theorem norm_sum_ageCouplingStoppedDriftSegment_le
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H time : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (htime : 0 ≤ time)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (path : ℕ → TimedState (ℝ × ℝ)) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    ‖∑ j ∈ Finset.range N,
      ageCouplingStoppedDriftSegment η cμ cν hazard time
        (path j) (path (j + 1))‖ ≤ ageCouplingDominatingRate C H * time := by
  have hΛ0 : 0 ≤ ageCouplingDominatingRate C H :=
    (ageCouplingDominatingRate_pos C H hC
      ((hhazardBounds 0).1.trans (hhazardBounds 0).2)).le
  by_cases hN : N ≤ n
  · rw [sum_ageCouplingStoppedDriftSegment_prefix_eq_integral η cμ cν hazard
      C H time hη hC hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard
      path hzero hstrict N ((hstrict.monotone hN).trans hlower)]
    have hN0 : 0 ≤ (path N).2 := by
      rw [← hzero]
      exact hstrict.monotone (Nat.zero_le N)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (path N).2)
      (C := ageCouplingDominatingRate C H)
      (fun s _hs => norm_ageCouplingRealTimeDrift_le η cμ cν hazard C H hη
        hC hcμBounds hcνBounds hhazardBounds path s)
    rw [sub_zero, abs_of_nonneg hN0] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left
      ((hstrict.monotone hN).trans hlower) hΛ0)
  · rw [sum_ageCouplingStoppedDriftSegment_eq_integral_of_cutoff_le η cμ cν
      hazard C H time hη hC hcμBounds hcνBounds hhazardBounds hcμ hcν
      hhazard path hzero hstrict n N hlower hupper
        (Nat.succ_le_iff.mpr (lt_of_not_ge hN))]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := time) (C := ageCouplingDominatingRate C H)
      (fun s _hs => norm_ageCouplingRealTimeDrift_le η cμ cν hazard C H hη
        hC hcμBounds hcνBounds hhazardBounds path s)
    rw [sub_zero, abs_of_nonneg htime] at hnorm
    exact hnorm

theorem measurable_ageCouplingRealTime_intervalIntegral
    (field : TimedState (ℝ × ℝ) → ℝ) (hfield : Measurable field)
    (time : ℝ) (htime : 0 ≤ time) :
    Measurable (fun path : ℕ → TimedState (ℝ × ℝ) =>
      ∫ s in (0 : ℝ)..time,
        field (ageCouplingRealTimeAges path s, s)) := by
  let g : ((ℕ → TimedState (ℝ × ℝ)) × ℝ) → ℝ := fun z =>
    field (ageCouplingRealTimeAges z.1 z.2, z.2)
  have hg : Measurable g := hfield.comp
    (measurable_ageCouplingRealTimeAges.prodMk measurable_snd)
  let integrand : ((ℕ → TimedState (ℝ × ℝ)) × ℝ) → ℝ := fun z =>
    Set.indicator (Prod.snd ⁻¹' Set.Ioc (0 : ℝ) time) g z
  have hintegrand : StronglyMeasurable integrand :=
    hg.stronglyMeasurable.indicator (measurableSet_Ioc.preimage measurable_snd)
  have hint : StronglyMeasurable (fun path => ∫ s, integrand (path, s)) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := volume)
      hintegrand
  have heq : (fun path : ℕ → TimedState (ℝ × ℝ) =>
      ∫ s in (0 : ℝ)..time, field (ageCouplingRealTimeAges path s, s)) =
      fun path => ∫ s, integrand (path, s) := by
    funext path
    rw [intervalIntegral.integral_of_le htime,
      ← integral_indicator measurableSet_Ioc]
    rfl
  rw [heq]
  exact hint.measurable

set_option maxHeartbeats 6000000 in
/-- Expected physical-time Dynkin identity for the constructed bounded
common/excess coupling, before rewriting expectations as marginal integrals. -/
theorem integral_ageCouplingRealTime_cost_sub_eq_drift
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H time : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ] :
    (∫ path,
        boundedAgeCost η (ageCouplingRealTimeAges path time).1
            (ageCouplingRealTimeAges path time).2 -
          boundedAgeCost η (path 0).1.1 (path 0).1.2
      ∂ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
        hcνBounds hhazardBounds hcμ hcν hhazard Γ) =
      ∫ path, (∫ s in (0 : ℝ)..time,
        ageCouplingRealTimeDrift η cμ cν hazard path s)
      ∂ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
        hcνBounds hhazardBounds hcμ hcν hhazard Γ := by
  let P := ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  let jumpSum : ℕ → (ℕ → TimedState (ℝ × ℝ)) → ℝ := fun N path =>
    ∑ j ∈ Finset.range N,
      ageCouplingStoppedCostIncrement η time (path j) (path (j + 1))
  let driftSum : ℕ → (ℕ → TimedState (ℝ × ℝ)) → ℝ := fun N path =>
    ∑ j ∈ Finset.range N,
      ageCouplingStoppedDriftSegment η cμ cν hazard time
        (path j) (path (j + 1))
  let jumpLimit : (ℕ → TimedState (ℝ × ℝ)) → ℝ := fun path =>
    boundedAgeCost η (ageCouplingRealTimeAges path time).1
        (ageCouplingRealTimeAges path time).2 -
      boundedAgeCost η (path 0).1.1 (path 0).1.2
  let driftLimit : (ℕ → TimedState (ℝ × ℝ)) → ℝ := fun path =>
    ∫ s in (0 : ℝ)..time,
      ageCouplingRealTimeDrift η cμ cν hazard path s
  letI : IsProbabilityMeasure P :=
    ageCouplingTrajectoryMeasureFrom_isProbability cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  have hjumpMeasurable (N : ℕ) : Measurable (jumpSum N) := by
    dsimp [jumpSum]
    apply Finset.measurable_sum
    intro j _hj
    exact (measurable_ageCouplingStoppedCostIncrement η time).comp
      ((measurable_pi_apply j : Measurable
        (fun path : ℕ → TimedState (ℝ × ℝ) => path j)).prodMk
          (measurable_pi_apply (j + 1)))
  have hdriftMeasurable (N : ℕ) : Measurable (driftSum N) := by
    dsimp [driftSum]
    apply Finset.measurable_sum
    intro j _hj
    exact (measurable_ageCouplingStoppedDriftSegment η cμ cν hazard hcμ hcν
      hhazard time).comp
        ((measurable_pi_apply j : Measurable
          (fun path : ℕ → TimedState (ℝ × ℝ) => path j)).prodMk
            (measurable_pi_apply (j + 1)))
  have hjumpLimitMeasurable : Measurable jumpLimit := by
    dsimp [jumpLimit]
    exact ((continuous_boundedAgeCost_pair η).measurable.comp
      (measurable_ageCouplingRealTimeAges_fixed time)).sub
        ((continuous_boundedAgeCost_pair η).measurable.comp
          ((measurable_pi_apply 0 : Measurable
            (fun path : ℕ → TimedState (ℝ × ℝ) => path 0)).fst)
          )
  have hdriftLimitMeasurable : Measurable driftLimit := by
    dsimp [driftLimit, ageCouplingRealTimeDrift]
    exact measurable_ageCouplingRealTime_intervalIntegral
      (fun state : TimedState (ℝ × ℝ) =>
        nonlinearAgeCouplingDrift η hazard (cμ state.2) (cν state.2)
          state.1.1 state.1.2)
      (by
        unfold nonlinearAgeCouplingDrift multiplierMismatchDrift
          scalarCouplingDrift firstResetChange secondResetChange boundedAgeCost
        fun_prop) time htime
  have hzeroMap : P.map (fun path => path 0) =
      Γ.map (fun ages => (ages, (0 : ℝ))) := by
    simpa [P] using ageCouplingTrajectoryMeasureFrom_map_zero cμ cν hazard C H
      hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  have hzero : ∀ᵐ path ∂P, (path 0).2 = 0 := by
    have hset : MeasurableSet {state : TimedState (ℝ × ℝ) | state.2 = 0} :=
      measurableSet_eq_fun measurable_snd measurable_const
    change ∀ᵐ path ∂P, path 0 ∈ {state : TimedState (ℝ × ℝ) | state.2 = 0}
    apply (ae_map_iff (μ := P)
      ((measurable_pi_apply 0 : Measurable
        (fun path : ℕ → TimedState (ℝ × ℝ) => path 0)).aemeasurable) hset).1
    rw [hzeroMap]
    apply (ae_map_iff (by fun_prop) hset).2
    exact ae_of_all _ fun _ages => rfl
  have hstrict : ∀ᵐ path ∂P, StrictMono (fun n => (path n).2) := by
    simpa [P] using ae_ageCouplingTrajectoryMeasureFrom_time_strictMono cμ cν
      hazard C H hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  have hfinite : ∀ᵐ path ∂P,
      ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite := by
    simpa [P] using ae_ageCouplingTrajectoryMeasureFrom_nonexplosive cμ cν
      hazard C H hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  have hcutoff : ∀ᵐ path ∂P, ∃ n : ℕ,
      (path 0).2 = 0 ∧ StrictMono (fun k => (path k).2) ∧
        (path n).2 ≤ time ∧ time < (path (n + 1)).2 := by
    filter_upwards [hzero, hstrict, hfinite] with path hz hs hf
    obtain ⟨n, hlower, hupper⟩ := exists_timed_candidateInterval path time
      (by simpa [hz] using htime) (hf time)
    exact ⟨n, hz, hs, hlower, hupper⟩
  have hjumpTendsto : ∀ᵐ path ∂P,
      Tendsto (fun N => jumpSum N path) atTop (𝓝 (jumpLimit path)) := by
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    apply tendsto_atTop_of_eventually_const (i₀ := n)
    intro N hN
    rw [show jumpSum N path = ∑ j ∈ Finset.range N,
      ageCouplingStoppedCostIncrement η time (path j) (path (j + 1)) by rfl]
    rw [sum_ageCouplingStoppedCostIncrement_eq_cutoff η time path hz hs n N
      htime hlower hupper hN]
    have hcost := boundedAgeCost_realTime_eq_between η path hs n time
      hlower hupper
    dsimp [jumpLimit]
    linarith
  have hdriftTendsto : ∀ᵐ path ∂P,
      Tendsto (fun N => driftSum N path) atTop (𝓝 (driftLimit path)) := by
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    apply tendsto_atTop_of_eventually_const (i₀ := n + 1)
    intro N hN
    dsimp [driftSum, driftLimit]
    exact sum_ageCouplingStoppedDriftSegment_eq_integral_of_cutoff_le η cμ cν
      hazard C H time hη hC hcμBounds hcνBounds hhazardBounds hcμ hcν
      hhazard path hz hs n N hlower hupper hN
  have hjumpBound : ∀ᶠ N in atTop, ∀ᵐ path ∂P, ‖jumpSum N path‖ ≤ 1 := by
    filter_upwards with N
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    exact norm_sum_ageCouplingStoppedCostIncrement_le η time hη path hz hs n N
      htime hlower hupper
  have hdriftBound : ∀ᶠ N in atTop, ∀ᵐ path ∂P,
      ‖driftSum N path‖ ≤ ageCouplingDominatingRate C H * time := by
    filter_upwards with N
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    exact norm_sum_ageCouplingStoppedDriftSegment_le η cμ cν hazard C H time
      hη hC htime hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard path hz
      hs n N hlower hupper
  have hjumpIntegralTendsto : Tendsto
      (fun N => ∫ path, jumpSum N path ∂P) atTop
      (𝓝 (∫ path, jumpLimit path ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _path : ℕ → TimedState (ℝ × ℝ) => (1 : ℝ))
    · filter_upwards with N
      exact (hjumpMeasurable N).aestronglyMeasurable
    · exact hjumpBound
    · exact integrable_const _
    · exact hjumpTendsto
  have hdriftIntegralTendsto : Tendsto
      (fun N => ∫ path, driftSum N path ∂P) atTop
      (𝓝 (∫ path, driftLimit path ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _path : ℕ → TimedState (ℝ × ℝ) =>
        ageCouplingDominatingRate C H * time)
    · filter_upwards with N
      exact (hdriftMeasurable N).aestronglyMeasurable
    · exact hdriftBound
    · exact integrable_const _
    · exact hdriftTendsto
  have heq (N : ℕ) : (∫ path, jumpSum N path ∂P) =
      ∫ path, driftSum N path ∂P := by
    simpa [jumpSum, driftSum, P] using
      integral_sum_ageCouplingStoppedCost_eq_driftSegment η cμ cν hazard C H
        time hη hC hH htime hcμBounds hcνBounds hhazardBounds hcμ hcν
        hhazard Γ N
  have hseq : (fun N => ∫ path, jumpSum N path ∂P) =
      fun N => ∫ path, driftSum N path ∂P := funext heq
  rw [hseq] at hjumpIntegralTendsto
  have hlimits := tendsto_nhds_unique hjumpIntegralTendsto hdriftIntegralTendsto
  simpa [P, jumpLimit, driftLimit] using hlimits

theorem integral_intervalIntegral_ageCouplingRealTime_swap
    (P : Measure (ℕ → TimedState (ℝ × ℝ))) [IsProbabilityMeasure P]
    (field : TimedState (ℝ × ℝ) → ℝ) (M time : ℝ)
    (htime : 0 ≤ time) (hfield : Measurable field)
    (hbound : ∀ state, ‖field state‖ ≤ M) :
    (∫ path, (∫ s in (0 : ℝ)..time,
        field (ageCouplingRealTimeAges path s, s)) ∂P) =
      ∫ s in (0 : ℝ)..time,
        (∫ path, field (ageCouplingRealTimeAges path s, s) ∂P) := by
  let f : ℝ → (ℕ → TimedState (ℝ × ℝ)) → ℝ := fun s path =>
    field (ageCouplingRealTimeAges path s, s)
  have hfMeasurable : Measurable (Function.uncurry f) := by
    exact hfield.comp
      (measurable_ageCouplingRealTimeAges.comp measurable_swap |>.prodMk
        measurable_fst)
  have hfIntegrable : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (0 : ℝ) time)).prod P) := by
    apply Integrable.of_bound hfMeasurable.aestronglyMeasurable M
    exact ae_of_all _ fun z => hbound (ageCouplingRealTimeAges z.2 z.1, z.1)
  have hfIntegrable' : Integrable (Function.uncurry f)
      ((volume.restrict (Set.uIoc (0 : ℝ) time)).prod P) := by
    simpa [Set.uIoc_of_le htime] using hfIntegrable
  simpa [Set.uIoc_of_le htime, f] using
    (intervalIntegral_integral_swap (μ := P) (f := f) hfIntegrable').symm

theorem integral_ageCouplingRealTime_eq_integral_marginal
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ]
    (observable : (ℝ × ℝ) → ℝ) (hobservable : Measurable observable)
    (time : ℝ) :
    (∫ path, observable (ageCouplingRealTimeAges path time)
      ∂ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
        hcνBounds hhazardBounds hcμ hcν hhazard Γ) =
      ∫ ages, observable ages
        ∂ageCouplingRealTimeMarginal
          (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
            hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ) time := by
  let P := ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard Γ
  calc
    (∫ path, observable (ageCouplingRealTimeAges path time) ∂P) =
        ∫ ages, observable ages
          ∂P.map (fun path => ageCouplingRealTimeAges path time) := by
      rw [integral_map (measurable_ageCouplingRealTimeAges_fixed time).aemeasurable
        hobservable.aestronglyMeasurable]
    _ = _ := by
      congr 1
      unfold ageCouplingRealTimeMarginal
        ageCouplingRealTimeTrajectoryMeasureFrom
      rw [Measure.map_map (measurable_pi_apply time)
        measurable_ageCouplingRealTimeTrajectory]
      rfl

/-- The marginal coupling generator is interval integrable in physical time.
This is the regularity needed to apply the integral (rather than
pointwise-derivative) form of Grönwall's inequality. -/
theorem intervalIntegrable_ageCouplingMarginalDrift
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H time : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ] :
    IntervalIntegrable
      (fun s =>
        ∫ ages, nonlinearAgeCouplingDrift η hazard (cμ s) (cν s)
            ages.1 ages.2
          ∂ageCouplingRealTimeMarginal
            (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
              hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ) s)
      volume 0 time := by
  let P := ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard Γ
  let Q := ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  letI : IsProbabilityMeasure P :=
    ageCouplingTrajectoryMeasureFrom_isProbability cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  letI : IsProbabilityMeasure Q :=
    ageCouplingRealTimeTrajectoryMeasureFrom_isProbability cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  let pathDrift : ℝ → ℝ := fun s =>
    ∫ path, ageCouplingRealTimeDrift η cμ cν hazard path s ∂P
  let marginalDrift : ℝ → ℝ := fun s =>
    ∫ ages, nonlinearAgeCouplingDrift η hazard (cμ s) (cν s)
        ages.1 ages.2 ∂ageCouplingRealTimeMarginal Q s
  have heq (s : ℝ) : pathDrift s = marginalDrift s := by
    dsimp [pathDrift, marginalDrift, ageCouplingRealTimeDrift, P, Q]
    exact integral_ageCouplingRealTime_eq_integral_marginal cμ cν hazard C H
      hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
      (fun ages => nonlinearAgeCouplingDrift η hazard (cμ s) (cν s)
        ages.1 ages.2)
      (continuous_nonlinearAgeCouplingDrift_pair η (cμ s) (cν s) hazard
        hhazard).measurable s
  have hpathMeasurable : StronglyMeasurable pathDrift := by
    dsimp [pathDrift]
    exact MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := P)
      ((measurable_ageCouplingRealTimeDrift η cμ cν hazard hcμ hcν hhazard).comp
        measurable_swap).stronglyMeasurable
  have hmarginalMeasurable : StronglyMeasurable marginalDrift := by
    rw [← funext heq]
    exact hpathMeasurable
  have hnorm (s : ℝ) : ‖marginalDrift s‖ ≤ ageCouplingDominatingRate C H := by
    rw [← heq]
    dsimp [pathDrift]
    calc
      ‖∫ path, ageCouplingRealTimeDrift η cμ cν hazard path s ∂P‖ ≤
          ageCouplingDominatingRate C H * P.real Set.univ := by
        apply MeasureTheory.norm_integral_le_of_norm_le_const
        exact ae_of_all _ fun path =>
          norm_ageCouplingRealTimeDrift_le η cμ cν hazard C H hη hC
            hcμBounds hcνBounds hhazardBounds path s
      _ = ageCouplingDominatingRate C H := by simp
  change IntervalIntegrable marginalDrift volume 0 time
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound (by simp [Real.volume_uIoc])
    hmarginalMeasurable.aestronglyMeasurable.restrict
    (ageCouplingDominatingRate C H)
  exact ae_restrict_of_forall_mem measurableSet_uIoc fun s _hs => hnorm s

theorem integral_ageCouplingSkeleton_zero_eq_initial
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ]
    (observable : (ℝ × ℝ) → ℝ) (hobservable : Measurable observable) :
    (∫ path, observable (path 0).1
      ∂ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
        hcνBounds hhazardBounds hcμ hcν hhazard Γ) =
      ∫ ages, observable ages ∂Γ := by
  let P := ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard Γ
  have hzero : P.map (fun path => path 0) =
      Γ.map (fun ages => (ages, (0 : ℝ))) := by
    simpa [P] using ageCouplingTrajectoryMeasureFrom_map_zero cμ cν hazard C H
      hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  calc
    (∫ path, observable (path 0).1 ∂P) =
        ∫ state, observable state.1 ∂P.map (fun path => path 0) := by
      rw [integral_map (measurable_pi_apply 0).aemeasurable
        (hobservable.comp measurable_fst).aestronglyMeasurable]
    _ = ∫ state, observable state.1
          ∂Γ.map (fun ages => (ages, (0 : ℝ))) := by rw [hzero]
    _ = ∫ ages, observable ages ∂Γ := by
      exact integral_map_of_stronglyMeasurable (by fun_prop)
        (hobservable.comp measurable_fst).stronglyMeasurable

set_option maxHeartbeats 3200000 in
/-- Fully marginal physical-time Dynkin identity for the constructed bounded
common/excess coupling. -/
theorem ageCouplingExpectedCost_integral_dynkin
    (η : ℝ) (cμ cν hazard : ℝ → ℝ) (C H time : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ] :
    ageCouplingExpectedCost η
        (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
          hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ) time =
      ageCouplingCost η Γ +
        ∫ s in (0 : ℝ)..time,
          ∫ ages, nonlinearAgeCouplingDrift η hazard (cμ s) (cν s)
              ages.1 ages.2
            ∂ageCouplingRealTimeMarginal
              (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
                hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ) s := by
  let P := ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard Γ
  let Q := ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  letI : IsProbabilityMeasure P :=
    ageCouplingTrajectoryMeasureFrom_isProbability cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  have hcostMeasurable : Measurable (fun ages : ℝ × ℝ =>
      boundedAgeCost η ages.1 ages.2) :=
    continuous_boundedAgeCost_pair η |>.measurable
  have hleft :
      (∫ path, boundedAgeCost η (ageCouplingRealTimeAges path time).1
          (ageCouplingRealTimeAges path time).2 -
        boundedAgeCost η (path 0).1.1 (path 0).1.2 ∂P) =
        ageCouplingExpectedCost η Q time - ageCouplingCost η Γ := by
    rw [integral_sub]
    · rw [integral_ageCouplingRealTime_eq_integral_marginal cμ cν hazard C H
        hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
        _ hcostMeasurable time]
      rw [integral_ageCouplingSkeleton_zero_eq_initial cμ cν hazard C H hC hH
        hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ _ hcostMeasurable]
      rfl
    · apply Integrable.of_bound
        (hcostMeasurable.comp
          (measurable_ageCouplingRealTimeAges_fixed time)).aestronglyMeasurable 1
      exact ae_of_all _ fun path => by
        simp only [Function.comp_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (boundedAgeCost_nonneg hη)]
        exact boundedAgeCost_le_one _ _ _
    · apply Integrable.of_bound
        (hcostMeasurable.comp
          ((measurable_pi_apply 0 : Measurable
            (fun path : ℕ → TimedState (ℝ × ℝ) => path 0)).fst)
          ).aestronglyMeasurable 1
      exact ae_of_all _ fun path => by
        simp only [Function.comp_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (boundedAgeCost_nonneg hη)]
        exact boundedAgeCost_le_one _ _ _
  let field : TimedState (ℝ × ℝ) → ℝ := fun state =>
    nonlinearAgeCouplingDrift η hazard (cμ state.2) (cν state.2)
      state.1.1 state.1.2
  have hfield : Measurable field := by
    dsimp [field]
    unfold nonlinearAgeCouplingDrift multiplierMismatchDrift scalarCouplingDrift
      firstResetChange secondResetChange boundedAgeCost
    fun_prop
  have hswap :
      (∫ path, (∫ s in (0 : ℝ)..time,
        ageCouplingRealTimeDrift η cμ cν hazard path s) ∂P) =
      ∫ s in (0 : ℝ)..time,
        ∫ path, ageCouplingRealTimeDrift η cμ cν hazard path s ∂P := by
    simpa [field, ageCouplingRealTimeDrift] using
      integral_intervalIntegral_ageCouplingRealTime_swap P field
        (ageCouplingDominatingRate C H) time htime hfield
        (norm_ageCouplingDrift_le_dominatingRate η cμ cν hazard C H hη hC
          hcμBounds hcνBounds hhazardBounds)
  have hmarginal (s : ℝ) :
      (∫ path, ageCouplingRealTimeDrift η cμ cν hazard path s ∂P) =
        ∫ ages, nonlinearAgeCouplingDrift η hazard (cμ s) (cν s)
            ages.1 ages.2 ∂ageCouplingRealTimeMarginal Q s := by
    simpa [P, Q, ageCouplingRealTimeDrift] using
      integral_ageCouplingRealTime_eq_integral_marginal cμ cν hazard C H hC hH
        hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
        (fun ages => nonlinearAgeCouplingDrift η hazard (cμ s) (cν s)
          ages.1 ages.2)
        (continuous_nonlinearAgeCouplingDrift_pair η (cμ s) (cν s) hazard
          hhazard).measurable s
  have hdynkin := integral_ageCouplingRealTime_cost_sub_eq_drift η cμ cν hazard
    C H time hη hC hH htime hcμBounds hcνBounds hhazardBounds hcμ hcν
      hhazard Γ
  rw [show ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ = P by rfl]
    at hdynkin
  rw [hleft, hswap] at hdynkin
  simp_rw [hmarginal] at hdynkin
  linarith

end

end Renewal.AgePDE
