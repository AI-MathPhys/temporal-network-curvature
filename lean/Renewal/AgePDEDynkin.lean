import Renewal.AgePDEProcess
import Renewal.ExponentialCompensator

/-!
# Pathwise Dynkin decomposition for scalar renewal trajectories

This module proves the deterministic finite-jump identity underneath the
continuous-time Dynkin formula.  It separates transport along age
characteristics from the jump in a test observable at each candidate time.
No stochastic compensator or martingale assumption is used here.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Renewal.AgePDE

open GeneralFinitePDMP

noncomputable section

local instance : MeasurableSpace (Option AgeEventMark) := ⊤

/-- Local finiteness and an initial timestamp not later than `time` place the
horizon in one of the half-open candidate intervals. -/
theorem exists_scalar_candidateInterval
    (path : ℕ → TimedState ℝ) (time : ℝ)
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
  have hnmem : n ∈ s := by
    simpa [candidates] using hnmemCandidates
  have hnextNot : n + 1 ∉ s := by
    intro hnext
    have hnextCandidates : n + 1 ∈ candidates := by
      simpa [candidates] using hnext
    have hle : n + 1 ≤ n := Finset.le_max' candidates (n + 1) hnextCandidates
    omega
  refine ⟨n, ?_, ?_⟩
  · simpa [s, timedCandidateIndicesUpTo] using hnmem
  · simpa [s, timedCandidateIndicesUpTo, not_le] using hnextNot

/-- Change of a scalar test observable at candidate `j`, comparing the
post-candidate age with the age obtained by flowing the preceding state up to
the same physical timestamp.  Rejected candidates have zero change. -/
def scalarAgeCandidateJumpChange
    (test : ℝ → ℝ) (path : ℕ → TimedState ℝ) (j : ℕ) : ℝ :=
  test (path (j + 1)).1 -
    test (scalarAgeFlow (path j).1 ((path (j + 1)).2 - (path j).2))

/-- Transport contribution of a smooth test observable along candidate
segment `j`. -/
def scalarAgeCandidateTransportIntegral
    (test' : ℝ → ℝ) (path : ℕ → TimedState ℝ) (j : ℕ) : ℝ :=
  ∫ time in (path j).2..(path (j + 1)).2,
    test' (scalarAgeFlow (path j).1 (time - (path j).2))

/-- Transport contribution along the last, possibly incomplete, segment. -/
def scalarAgeFinalTransportIntegral
    (test' : ℝ → ℝ) (path : ℕ → TimedState ℝ) (n : ℕ) (time : ℝ) : ℝ :=
  ∫ s in (path n).2..time,
    test' (scalarAgeFlow (path n).1 (s - (path n).2))

/-- Fundamental theorem of calculus along one scalar age characteristic. -/
theorem scalarAge_segment_transport_identity
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test') (age start finish : ℝ) :
    scalarAgeFinalTransportIntegral test'
        (fun _ : ℕ => (age, start)) 0 finish =
      test (scalarAgeFlow age (finish - start)) - test age := by
  have hinner (s : ℝ) : HasDerivAt
      (fun u : ℝ => scalarAgeFlow age (u - start)) 1 s := by
    unfold scalarAgeFlow
    convert (hasDerivAt_const s age).add ((hasDerivAt_id s).sub_const start) using 1;
      ring
  have hderiv (s : ℝ) : HasDerivAt
      (fun u : ℝ => test (scalarAgeFlow age (u - start)))
      (test' (scalarAgeFlow age (s - start))) s :=
    by simpa [Function.comp_def] using (htest _).comp s (hinner s)
  have hintegrable : IntervalIntegrable
      (fun s : ℝ => test' (scalarAgeFlow age (s - start))) volume start finish := by
    exact (htest'.comp
      (continuous_const.add (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) hintegrable
  simpa [scalarAgeFinalTransportIntegral, scalarAgeFlow] using hfund

/-- Each complete candidate segment contributes exactly the observable
increment from the preceding post-state to the following post-state after its
transport and jump pieces are added. -/
theorem scalarAge_transport_add_jump
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test') (path : ℕ → TimedState ℝ) (j : ℕ) :
    scalarAgeCandidateTransportIntegral test' path j +
        scalarAgeCandidateJumpChange test path j =
      test (path (j + 1)).1 - test (path j).1 := by
  have hsegment := scalarAge_segment_transport_identity test test' htest htest'
    (path j).1 (path j).2 (path (j + 1)).2
  change
    (∫ time in (path j).2..(path (j + 1)).2,
        test' (scalarAgeFlow (path j).1 (time - (path j).2))) +
      (test (path (j + 1)).1 -
        test (scalarAgeFlow (path j).1
          ((path (j + 1)).2 - (path j).2))) =
      test (path (j + 1)).1 - test (path j).1
  have hsegment' :
      (∫ time in (path j).2..(path (j + 1)).2,
        test' (scalarAgeFlow (path j).1 (time - (path j).2))) =
      test (scalarAgeFlow (path j).1
          ((path (j + 1)).2 - (path j).2)) - test (path j).1 := by
    simpa [scalarAgeFinalTransportIntegral] using hsegment
  rw [hsegment']
  ring

/-- Exact finite-candidate pathwise Dynkin decomposition.  The left side is
the test-observable change at a horizon lying on segment `n`; the right side
is the sum of characteristic transport and candidate jump changes. -/
theorem scalarAge_pathwise_dynkin_finite
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test') (path : ℕ → TimedState ℝ)
    (n : ℕ) (time : ℝ) :
    test (scalarAgeFlow (path n).1 (time - (path n).2)) - test (path 0).1 =
      (∑ j ∈ Finset.range n,
        (scalarAgeCandidateTransportIntegral test' path j +
          scalarAgeCandidateJumpChange test path j)) +
        scalarAgeFinalTransportIntegral test' path n time := by
  have hcomplete :
      (∑ j ∈ Finset.range n,
        (scalarAgeCandidateTransportIntegral test' path j +
          scalarAgeCandidateJumpChange test path j)) =
        test (path n).1 - test (path 0).1 := by
    calc
      (∑ j ∈ Finset.range n,
          (scalarAgeCandidateTransportIntegral test' path j +
            scalarAgeCandidateJumpChange test path j)) =
          ∑ j ∈ Finset.range n,
            (test (path (j + 1)).1 - test (path j).1) := by
              apply Finset.sum_congr rfl
              intro j _hj
              exact scalarAge_transport_add_jump test test' htest htest' path j
      _ = test (path n).1 - test (path 0).1 := by
        exact Finset.sum_range_sub (fun j => test (path j).1) n
  have hfinal := scalarAge_segment_transport_identity test test' htest htest'
    (path n).1 (path n).2 time
  rw [hcomplete]
  have hfinal' : scalarAgeFinalTransportIntegral test' path n time =
      test (scalarAgeFlow (path n).1 (time - (path n).2)) -
        test (path n).1 := by
    simpa [scalarAgeFinalTransportIntegral] using hfinal
  rw [hfinal']
  ring

/-- The same decomposition with transport and jump sums separated, matching
the two terms that become the drift integral and compensated jump integral
after expectation. -/
theorem scalarAge_pathwise_dynkin_finite_split
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test') (path : ℕ → TimedState ℝ)
    (n : ℕ) (time : ℝ) :
    test (scalarAgeFlow (path n).1 (time - (path n).2)) - test (path 0).1 =
      (∑ j ∈ Finset.range n,
        scalarAgeCandidateTransportIntegral test' path j) +
      (∑ j ∈ Finset.range n,
        scalarAgeCandidateJumpChange test path j) +
      scalarAgeFinalTransportIntegral test' path n time := by
  rw [← Finset.sum_add_distrib]
  exact scalarAge_pathwise_dynkin_finite test test' htest htest' path n time

/-- On a regular timed skeleton, the preceding algebraic decomposition is
literally the observable change of the repository's real-time interpolation
at every horizon strictly between candidates `n` and `n+1`. -/
theorem scalarAgeRealTime_pathwise_dynkin_between
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test') (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (time : ℝ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    test (scalarAgeRealTime path time) - test (path 0).1 =
      (∑ j ∈ Finset.range n,
        scalarAgeCandidateTransportIntegral test' path j) +
      (∑ j ∈ Finset.range n,
        scalarAgeCandidateJumpChange test path j) +
      scalarAgeFinalTransportIntegral test' path n time := by
  rw [scalarAgeRealTime_eq_between path hstrict n time hlower hupper]
  exact scalarAge_pathwise_dynkin_finite_split
    test test' htest htest' path n time

/-- Away from the single right endpoint, the real-time interpolation on a
complete candidate interval is the deterministic scalar age flow from that
interval's post-candidate state. -/
theorem ae_scalarAgeRealTime_eq_flow_on_candidateInterval
    (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2)) (j : ℕ) :
    ∀ᵐ time ∂volume.restrict (Set.uIoc (path j).2 (path (j + 1)).2),
      scalarAgeRealTime path time =
        scalarAgeFlow (path j).1 (time - (path j).2) := by
  have htimes : (path j).2 < (path (j + 1)).2 :=
    hstrict (Nat.lt_succ_self j)
  rw [Set.uIoc_of_le htimes.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne volume (path (j + 1)).2)] with time htime hne
  exact scalarAgeRealTime_eq_between path hstrict j time htime.1.le
    (lt_of_le_of_ne htime.2 hne)

/-- Hence the transport integral on a complete candidate interval is exactly
the ordinary time integral of the real-time path's transport drift. -/
theorem scalarAgeRealTime_transportIntegral_candidateInterval
    (test' : ℝ → ℝ)
    (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2)) (j : ℕ) :
    (∫ time in (path j).2..(path (j + 1)).2,
        test' (scalarAgeRealTime path time)) =
      scalarAgeCandidateTransportIntegral test' path j := by
  unfold scalarAgeCandidateTransportIntegral
  apply intervalIntegral.integral_congr_ae_restrict
  have hae :
      (fun time => scalarAgeRealTime path time) =ᵐ[
        volume.restrict (Set.uIoc (path j).2 (path (j + 1)).2)]
        (fun time => scalarAgeFlow (path j).1 (time - (path j).2)) :=
    ae_scalarAgeRealTime_eq_flow_on_candidateInterval path hstrict j
  exact hae.fun_comp test'

/-- The real-time transport drift is interval-integrable on every complete
candidate segment. -/
theorem scalarAgeRealTime_transport_intervalIntegrable_candidateInterval
    (test' : ℝ → ℝ) (htest' : Continuous test')
    (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2)) (j : ℕ) :
    IntervalIntegrable (fun time => test' (scalarAgeRealTime path time)) volume
      (path j).2 (path (j + 1)).2 := by
  have hbase : IntervalIntegrable
      (fun time => test' (scalarAgeFlow (path j).1 (time - (path j).2))) volume
      (path j).2 (path (j + 1)).2 :=
    (htest'.comp
      (continuous_const.add (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hae :
      (fun time => scalarAgeRealTime path time) =ᵐ[
        volume.restrict (Set.uIoc (path j).2 (path (j + 1)).2)]
        (fun time => scalarAgeFlow (path j).1 (time - (path j).2)) :=
    ae_scalarAgeRealTime_eq_flow_on_candidateInterval path hstrict j
  exact hbase.congr_ae (hae.symm.fun_comp test')

/-- On the last partial segment, every point of the integration interval is
strictly before the next candidate, so the real-time interpolation agrees
almost everywhere with the final deterministic flow. -/
theorem ae_scalarAgeRealTime_eq_flow_on_finalInterval
    (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (time : ℝ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    ∀ᵐ s ∂volume.restrict (Set.uIoc (path n).2 time),
      scalarAgeRealTime path s =
        scalarAgeFlow (path n).1 (s - (path n).2) := by
  rw [Set.uIoc_of_le hlower]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact scalarAgeRealTime_eq_between path hstrict n s hs.1.le
    (hs.2.trans_lt hupper)

theorem scalarAgeRealTime_transportIntegral_finalInterval
    (test' : ℝ → ℝ) (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (time : ℝ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    (∫ s in (path n).2..time, test' (scalarAgeRealTime path s)) =
      scalarAgeFinalTransportIntegral test' path n time := by
  unfold scalarAgeFinalTransportIntegral
  apply intervalIntegral.integral_congr_ae_restrict
  have hae :
      (fun s => scalarAgeRealTime path s) =ᵐ[
        volume.restrict (Set.uIoc (path n).2 time)]
        (fun s => scalarAgeFlow (path n).1 (s - (path n).2)) :=
    ae_scalarAgeRealTime_eq_flow_on_finalInterval
      path hstrict n time hlower hupper
  exact hae.fun_comp test'

theorem scalarAgeRealTime_transport_intervalIntegrable_finalInterval
    (test' : ℝ → ℝ) (htest' : Continuous test')
    (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (time : ℝ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    IntervalIntegrable (fun s => test' (scalarAgeRealTime path s)) volume
      (path n).2 time := by
  have hbase : IntervalIntegrable
      (fun s => test' (scalarAgeFlow (path n).1 (s - (path n).2))) volume
      (path n).2 time :=
    (htest'.comp
      (continuous_const.add (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hae :
      (fun s => scalarAgeRealTime path s) =ᵐ[
        volume.restrict (Set.uIoc (path n).2 time)]
        (fun s => scalarAgeFlow (path n).1 (s - (path n).2)) :=
    ae_scalarAgeRealTime_eq_flow_on_finalInterval
      path hstrict n time hlower hupper
  exact hbase.congr_ae (hae.symm.fun_comp test')

/-- All segment transport terms in the finite pathwise decomposition assemble
into the single physical-time integral of the transport generator. -/
theorem scalarAgeRealTime_transport_sum_eq_integral
    (test' : ℝ → ℝ) (htest' : Continuous test')
    (path : ℕ → TimedState ℝ)
    (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (time : ℝ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    (∑ j ∈ Finset.range n,
        scalarAgeCandidateTransportIntegral test' path j) +
      scalarAgeFinalTransportIntegral test' path n time =
        ∫ s in (0 : ℝ)..time, test' (scalarAgeRealTime path s) := by
  let drift : ℝ → ℝ := fun s => test' (scalarAgeRealTime path s)
  have hsegment (j : ℕ) : IntervalIntegrable drift volume
      (path j).2 (path (j + 1)).2 :=
    scalarAgeRealTime_transport_intervalIntegrable_candidateInterval
      test' htest' path hstrict j
  have hprefix : IntervalIntegrable drift volume (path 0).2 (path n).2 := by
    exact IntervalIntegrable.trans_iterate_Ico (Nat.zero_le n)
      (fun j _hj => hsegment j)
  have hfinal : IntervalIntegrable drift volume (path n).2 time :=
    scalarAgeRealTime_transport_intervalIntegrable_finalInterval
      test' htest' path hstrict n time hlower hupper
  have hsum :
      (∑ j ∈ Finset.range n,
        ∫ s in (path j).2..(path (j + 1)).2, drift s) =
          ∫ s in (path 0).2..(path n).2, drift s := by
    simpa using
      (intervalIntegral.sum_integral_adjacent_intervals_Ico
        (f := drift) (μ := volume) (a := fun j => (path j).2)
        (Nat.zero_le n) (fun j _hj => hsegment j))
  calc
    (∑ j ∈ Finset.range n,
        scalarAgeCandidateTransportIntegral test' path j) +
        scalarAgeFinalTransportIntegral test' path n time =
      (∑ j ∈ Finset.range n,
        ∫ s in (path j).2..(path (j + 1)).2, drift s) +
        ∫ s in (path n).2..time, drift s := by
          congr 1
          · apply Finset.sum_congr rfl
            intro j _hj
            exact (scalarAgeRealTime_transportIntegral_candidateInterval
              test' path hstrict j).symm
          · exact (scalarAgeRealTime_transportIntegral_finalInterval
              test' path hstrict n time hlower hupper).symm
    _ = (∫ s in (path 0).2..(path n).2, drift s) +
        ∫ s in (path n).2..time, drift s := by rw [hsum]
    _ = ∫ s in (path 0).2..time, drift s :=
      intervalIntegral.integral_add_adjacent_intervals hprefix hfinal
    _ = ∫ s in (0 : ℝ)..time, test' (scalarAgeRealTime path s) := by
      simp [drift, hzero]

/-- Canonical pathwise finite-horizon Dynkin formula for the constructed
real-time scalar age interpolation.  It is valid at every horizon strictly
between two candidate times and contains no probabilistic hypothesis. -/
theorem scalarAgeRealTime_pathwise_dynkin
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test') (path : ℕ → TimedState ℝ)
    (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (time : ℝ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    test (scalarAgeRealTime path time) - test (path 0).1 =
      (∫ s in (0 : ℝ)..time, test' (scalarAgeRealTime path s)) +
        ∑ j ∈ Finset.range n,
          scalarAgeCandidateJumpChange test path j := by
  have hsplit := scalarAgeRealTime_pathwise_dynkin_between
    test test' htest htest' path hstrict n time hlower hupper
  have htransport := scalarAgeRealTime_transport_sum_eq_integral
    test' htest' path hzero hstrict n time hlower hupper
  rw [hsplit]
  linarith

/-- Exact jump-resolvent identity for one scalar candidate step.  Conditional
on the exponentially flowed pre-candidate state, the expected observable
increment is the scalar reset generator divided by the dominating rate. -/
theorem integral_scalarAgeCandidate_reward_eq_jump_resolvent
    (multiplier hazard reward : ℝ → ℝ) (C H R : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (hrewardMeasurable : Measurable reward)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (state : TimedState ℝ) :
    ∫ next, reward next.1
        ∂(scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
          hhazard hmultiplierMeasurable hhazardMeasurable state) =
      ∫ flowed,
        (reward flowed.1 +
          scalarAgeJumpGenerator multiplier hazard reward flowed /
            scalarAgeDominatingRate C H)
        ∂(exponentialFlowKernel (timedFlow scalarAgeFlow)
          (scalarAgeDominatingRate C H)
          (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow) state) := by
  let Λ := scalarAgeDominatingRate C H
  have hΛ : 0 < Λ := scalarAgeDominatingRate_pos C H hC hH
  let rate := scalarAgeEventRate multiplier hazard
  let rewardTimed : TimedState ℝ → ℝ := fun timed => reward timed.1
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
    hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  letI : IsProbabilityMeasure (K state) := inferInstance
  have hrewardTimed : Measurable rewardTimed :=
    hrewardMeasurable.comp measurable_fst
  have hintegrable : Integrable rewardTimed (K state) := by
    apply Integrable.of_bound hrewardTimed.aestronglyMeasurable R
    exact ae_of_all _ fun timed => hrewardBound timed.1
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
          (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow) state) by
    exact integral_timedCandidateKernel_eq_integral_markStepExpectation rate
      scalarAgeReset scalarAgeFlow Λ hΛ hrate hbound hrateMeasurable
      measurable_scalarAgeApplyMark measurable_scalarAgeFlow rewardTimed
      hrewardTimed state hintegrable]
  apply integral_congr_ae
  filter_upwards [] with flowed
  have hgen := scalarAge_markStepExpectation_generator
    multiplier hazard reward Λ flowed hΛ.ne'
  have hdiv :
      markStepExpectation rate (timedReset scalarAgeReset) Λ
          flowed rewardTimed - rewardTimed flowed =
        scalarAgeJumpGenerator multiplier hazard reward flowed / Λ := by
    apply (eq_div_iff hΛ.ne').2
    simpa [rate, rewardTimed, mul_comm] using hgen
  change markStepExpectation rate (timedReset scalarAgeReset) Λ
      flowed rewardTimed = _
  dsimp [rewardTimed, Λ] at hdiv ⊢
  linarith

/-- Expected observable change at one actual scalar candidate equals the
difference between the full jump resolvent and its no-reset flow part.  This
is the exact one-step compensated increment; rejected candidates cancel
without any path-space martingale assumption. -/
theorem integral_scalarAgeCandidate_jumpChange_eq_resolventDifference
    (multiplier hazard reward : ℝ → ℝ) (C H R : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (hrewardMeasurable : Measurable reward)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (state : TimedState ℝ) :
    ∫ next,
        (reward next.1 - reward (scalarAgeFlow state.1 (next.2 - state.2)))
        ∂(scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
          hhazard hmultiplierMeasurable hhazardMeasurable state) =
      (∫ flowed,
          (reward flowed.1 +
            scalarAgeJumpGenerator multiplier hazard reward flowed /
              scalarAgeDominatingRate C H)
          ∂(exponentialFlowKernel (timedFlow scalarAgeFlow)
            (scalarAgeDominatingRate C H)
            (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow) state)) -
        ∫ flowed, reward flowed.1
          ∂(exponentialFlowKernel (timedFlow scalarAgeFlow)
            (scalarAgeDominatingRate C H)
            (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow) state) := by
  let Λ := scalarAgeDominatingRate C H
  have hΛ : 0 < Λ := scalarAgeDominatingRate_pos C H hC hH
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
    hhazard hmultiplierMeasurable hhazardMeasurable
  let F := exponentialFlowKernel (timedFlow scalarAgeFlow) Λ
    (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow)
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  letI : IsProbabilityMeasure (K state) := inferInstance
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  letI : IsMarkovKernel F := exponentialFlowKernel_isMarkov
    (timedFlow scalarAgeFlow) Λ hΛ
      (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow)
  let rewardNext : TimedState ℝ → ℝ := fun next => reward next.1
  let preReward : TimedState ℝ → ℝ := fun next =>
    reward (scalarAgeFlow state.1 (next.2 - state.2))
  have hrewardNext : Measurable rewardNext :=
    hrewardMeasurable.comp measurable_fst
  have hpreReward : Measurable preReward := by
    exact hrewardMeasurable.comp
      (measurable_const.add (measurable_snd.sub measurable_const))
  have hnextIntegrable : Integrable rewardNext (K state) := by
    apply Integrable.of_bound hrewardNext.aestronglyMeasurable R
    exact ae_of_all _ fun next => hrewardBound next.1
  have hpreIntegrable : Integrable preReward (K state) := by
    apply Integrable.of_bound hpreReward.aestronglyMeasurable R
    exact ae_of_all _ fun next =>
      hrewardBound (scalarAgeFlow state.1 (next.2 - state.2))
  have hpreExpectation :
      (∫ next, preReward next ∂(K state)) =
        ∫ flowed, reward flowed.1 ∂(F state) := by
    let gap : TimedState ℝ → ℝ := fun next => next.2 - state.2
    let flowedReward : ℝ → ℝ := fun dt =>
      reward (scalarAgeFlow state.1 dt)
    have hgap : Measurable gap := by
      dsimp [gap]
      fun_prop
    have hflowedReward : Measurable flowedReward := by
      exact hrewardMeasurable.comp (measurable_const.add measurable_id)
    have hgapLaw : (K state).map gap = expMeasure Λ := by
      simpa [K, Λ, scalarAgeCandidateKernel, gap] using
        (timedCandidateKernel_gap_map
          (scalarAgeEventRate multiplier hazard) scalarAgeReset scalarAgeFlow
          Λ hΛ
          (scalarAgeEventRate_nonneg multiplier hazard
            (fun t => (hmultiplier t).1) (fun age => (hhazard age).1))
          (scalarAgeEventRate_total_le multiplier hazard C H hC hH
            hmultiplier hhazard)
          (measurable_scalarAgeEventRate multiplier hazard
            hmultiplierMeasurable hhazardMeasurable)
          measurable_scalarAgeApplyMark measurable_scalarAgeFlow state)
    calc
      (∫ next, preReward next ∂(K state)) =
          ∫ dt, flowedReward dt ∂((K state).map gap) := by
            rw [integral_map hgap.aemeasurable
              hflowedReward.aestronglyMeasurable]
      _ = ∫ dt, flowedReward dt ∂expMeasure Λ := by rw [hgapLaw]
      _ = ∫ flowed, reward flowed.1 ∂(F state) := by
        rw [show F state = (expMeasure Λ).map
            (timedFlow scalarAgeFlow state) by
          simpa [F] using exponentialFlowKernel_apply_eq_map
            (timedFlow scalarAgeFlow) Λ hΛ
              (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow) state]
        rw [integral_map]
        · rfl
        · exact
            ((measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow).comp
              (measurable_const.prodMk measurable_id)).aemeasurable
        · exact hrewardNext.aestronglyMeasurable
  rw [show (∫ next, rewardNext next - preReward next ∂(K state)) =
      (∫ next, rewardNext next ∂(K state)) -
        ∫ next, preReward next ∂(K state) by
    exact integral_sub hnextIntegrable hpreIntegrable]
  rw [show (∫ next, rewardNext next ∂(K state)) =
      ∫ flowed,
        (reward flowed.1 +
          scalarAgeJumpGenerator multiplier hazard reward flowed /
            scalarAgeDominatingRate C H) ∂(F state) by
    simpa [K, F] using
      integral_scalarAgeCandidate_reward_eq_jump_resolvent multiplier hazard
        reward C H R hC hH hmultiplier hhazard hmultiplierMeasurable
          hhazardMeasurable hrewardMeasurable hrewardBound state]
  rw [hpreExpectation]

set_option maxHeartbeats 2400000 in
/-- One-step physical-time compensator.  Conditional on the current timed
state, the expected candidate jump before a fixed horizon equals the reset
generator integrated continuously until the earlier of the exponential
candidate clock and that horizon. -/
theorem integral_scalarAgeCandidate_stoppedJumpChange_eq_stoppedGenerator
    (multiplier hazard reward : ℝ → ℝ) (C H R : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (hrewardMeasurable : Measurable reward)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (state : TimedState ℝ) (time : ℝ) (hstateTime : state.2 ≤ time) :
    (∫ next,
        (if next.2 ≤ time then
          reward next.1 -
            reward (scalarAgeFlow state.1 (next.2 - state.2))
        else 0)
        ∂(scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
          hhazard hmultiplierMeasurable hhazardMeasurable state)) =
      ∫ gap,
        (∫ s in (0 : ℝ)..min (max gap 0) (time - state.2),
          scalarAgeJumpGenerator multiplier hazard reward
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
      reward next.1 - reward (scalarAgeFlow state.1 (next.2 - state.2))
    else 0
  let q : ℝ → ℝ := fun gap =>
    scalarAgeJumpGenerator multiplier hazard reward
      (timedFlow scalarAgeFlow state gap)
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  letI : IsProbabilityMeasure (K state) := inferInstance
  have hobservedMeasurable : Measurable observed := by
    dsimp [observed]
    apply Measurable.ite (measurableSet_le measurable_snd measurable_const)
    · exact (hrewardMeasurable.comp measurable_fst).sub
        (hrewardMeasurable.comp
          (measurable_const.add (measurable_snd.sub measurable_const)))
    · exact measurable_const
  have hobservedBound : ∀ next, ‖observed next‖ ≤ 2 * R := by
    intro next
    dsimp [observed]
    split_ifs
    · calc
        ‖reward next.1 -
            reward (scalarAgeFlow state.1 (next.2 - state.2))‖ ≤
            ‖reward next.1‖ +
              ‖reward (scalarAgeFlow state.1 (next.2 - state.2))‖ :=
                norm_sub_le _ _
        _ ≤ R + R := add_le_add (hrewardBound _) (hrewardBound _)
        _ = 2 * R := by ring
    · simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        ((norm_nonneg (reward 0)).trans (hrewardBound 0)))
  have hobservedIntegrable : Integrable observed (K state) := by
    apply Integrable.of_bound hobservedMeasurable.aestronglyMeasurable (2 * R)
    exact ae_of_all _ hobservedBound
  have hqMeasurable : Measurable q := by
    dsimp [q, scalarAgeJumpGenerator]
    exact ((hmultiplierMeasurable.comp (measurable_const.add measurable_id)).mul
      (hhazardMeasurable.comp (measurable_const.add measurable_id))).mul
        (measurable_const.sub
          (hrewardMeasurable.comp (measurable_const.add measurable_id)))
  have hqBound : ∀ gap, ‖q gap‖ ≤ 2 * C * H * R := by
    intro gap
    have hm := hmultiplier (state.2 + gap)
    have hh := hhazard (scalarAgeFlow state.1 gap)
    have hR0 := hrewardBound 0
    have hRa := hrewardBound (scalarAgeFlow state.1 gap)
    dsimp [q, scalarAgeJumpGenerator, timedFlow]
    calc
      ‖multiplier (state.2 + gap) * hazard (scalarAgeFlow state.1 gap) *
          (reward 0 - reward (scalarAgeFlow state.1 gap))‖ =
          multiplier (state.2 + gap) * hazard (scalarAgeFlow state.1 gap) *
            ‖reward 0 - reward (scalarAgeFlow state.1 gap)‖ := by
              rw [norm_mul, norm_mul, Real.norm_of_nonneg hm.1,
                Real.norm_of_nonneg hh.1]
      _ ≤ C * H * (2 * R) := by
        apply mul_le_mul
        · exact mul_le_mul hm.2 hh.2 hh.1 hC
        · calc
            ‖reward 0 - reward (scalarAgeFlow state.1 gap)‖ ≤
                ‖reward 0‖ + ‖reward (scalarAgeFlow state.1 gap)‖ := norm_sub_le _ _
            _ ≤ R + R := add_le_add hR0 hRa
            _ = 2 * R := by ring
        · exact norm_nonneg _
        · exact mul_nonneg hC hH
      _ = 2 * C * H * R := by ring
  have hmarkExpectation (gap : ℝ) :
      markStepExpectation (scalarAgeEventRate multiplier hazard)
          (timedReset scalarAgeReset) Λ
            (timedFlow scalarAgeFlow state gap) observed =
        if state.2 + gap ≤ time then q gap / Λ
        else 0 := by
    let flowed := timedFlow scalarAgeFlow state gap
    have hflowedAge : flowed.1 = scalarAgeFlow state.1 gap := rfl
    have hflowedTime : flowed.2 = state.2 + gap := rfl
    by_cases ht : state.2 + gap ≤ time
    · rw [if_pos ht]
      have hgen := scalarAge_markStepExpectation_generator
        multiplier hazard reward Λ flowed hΛ.ne'
      have hsame : markStepExpectation (scalarAgeEventRate multiplier hazard)
          (timedReset scalarAgeReset) Λ flowed observed =
          markStepExpectation (scalarAgeEventRate multiplier hazard)
            (timedReset scalarAgeReset) Λ flowed
              (fun timed => reward timed.1) - reward flowed.1 := by
        simp only [markStepExpectation, totalMarkRate]
        simp [observed, ht, timedReset, scalarAgeReset, scalarAgeFlow, flowed]
        ring
      rw [hsame]
      exact (eq_div_iff hΛ.ne').2 (by simpa [q, flowed, mul_comm] using hgen)
    · rw [if_neg ht]
      simp only [markStepExpectation, totalMarkRate]
      simp [observed, ht, timedReset]
  rw [show (∫ next,
        (if next.2 ≤ time then reward next.1 -
          reward (scalarAgeFlow state.1 (next.2 - state.2)) else 0)
        ∂K state) = ∫ next, observed next ∂K state by rfl]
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
        timedReset scalarAgeReset PUnit.unit flowed) := by
      exact measurable_const.prodMk measurable_snd
    have hsingle : Measurable (fun flowed : TimedState ℝ =>
        (1 - scalarAgeEventRate multiplier hazard flowed PUnit.unit / Λ) *
            observed flowed +
          scalarAgeEventRate multiplier hazard flowed PUnit.unit / Λ *
            observed (timedReset scalarAgeReset PUnit.unit flowed)) :=
      ((measurable_const.sub
        ((hrateMeasurable PUnit.unit).div_const Λ)).mul hobservedMeasurable).add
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
            (fun t => (hmultiplier t).1) (fun age => (hhazard age).1))
          (scalarAgeEventRate_total_le multiplier hazard C H hC hH
            hmultiplier hhazard)
          (measurable_scalarAgeEventRate multiplier hazard
            hmultiplierMeasurable hhazardMeasurable)
          measurable_scalarAgeApplyMark measurable_scalarAgeFlow observed
          hobservedMeasurable state hobservedIntegrable
    _ = ∫ gap,
          markStepExpectation (scalarAgeEventRate multiplier hazard)
            (timedReset scalarAgeReset) Λ
              (timedFlow scalarAgeFlow state gap) observed ∂expMeasure Λ := by
      rw [hflowMap, integral_map]
      · exact
          ((measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow).comp
            (measurable_const.prodMk measurable_id)).aemeasurable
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
        change (gap ≤ time - state.2) ↔
          (0 < gap ∧ gap ≤ time - state.2)
        exact ⟨fun hg => ⟨hgap, hg⟩, fun hg => hg.2⟩
      rw [MeasureTheory.Measure.restrict_congr_set hsets]
      exact ExponentialCompensator.setIntegral_div_expMeasure_eq_integral_stopped
        Λ (time - state.2) (2 * C * H * R) hΛ (sub_nonneg.mpr hstateTime)
        q hqMeasurable hqBound

/-- A globally bounded stopped candidate increment.  The explicit
nonnegative-current-time guard is automatic on constructed trajectories and
makes the finite-index expectation argument independent of unreachable
states. -/
def scalarAgeStoppedJumpIncrement (reward : ℝ → ℝ) (time : ℝ)
    (state next : TimedState ℝ) : ℝ :=
  if (0 ≤ state.2 ∧ state.2 ≤ time) ∧ next.2 ≤ time then
    reward next.1 - reward (scalarAgeFlow state.1 (next.2 - state.2))
  else 0

/-- Reset-generator contribution on the physical-time part of one candidate
segment lying in `[0,time]`. -/
def scalarAgeStoppedGeneratorSegment
    (multiplier hazard reward : ℝ → ℝ) (time : ℝ)
    (state next : TimedState ℝ) : ℝ :=
  if 0 ≤ state.2 ∧ state.2 ≤ time then
    ∫ s in (0 : ℝ)..min (max (next.2 - state.2) 0) (time - state.2),
      scalarAgeJumpGenerator multiplier hazard reward
        (timedFlow scalarAgeFlow state s)
  else 0

theorem measurable_scalarAgeStoppedJumpIncrement
    (reward : ℝ → ℝ) (hreward : Measurable reward) (time : ℝ) :
    Measurable (fun pair : TimedState ℝ × TimedState ℝ =>
      scalarAgeStoppedJumpIncrement reward time pair.1 pair.2) := by
  unfold scalarAgeStoppedJumpIncrement
  apply Measurable.ite
  · have hzero : MeasurableSet {pair : TimedState ℝ × TimedState ℝ |
        (0 : ℝ) ≤ pair.1.2} :=
      measurableSet_le measurable_const
        (measurable_snd.comp measurable_fst)
    have htimeState : MeasurableSet {pair : TimedState ℝ × TimedState ℝ |
        pair.1.2 ≤ time} :=
      measurableSet_le (measurable_snd.comp measurable_fst) measurable_const
    have htimeNext : MeasurableSet {pair : TimedState ℝ × TimedState ℝ |
        pair.2.2 ≤ time} :=
      measurableSet_le (measurable_snd.comp measurable_snd) measurable_const
    exact (hzero.inter htimeState).inter htimeNext
  · exact (hreward.comp (measurable_fst.comp measurable_snd)).sub
      (hreward.comp
        ((measurable_fst.comp measurable_fst).add
          ((measurable_snd.comp measurable_snd).sub
            (measurable_snd.comp measurable_fst))))
  · exact measurable_const

theorem scalarAgeStoppedJumpIncrement_bound
    (reward : ℝ → ℝ) (R time : ℝ)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (state next : TimedState ℝ) :
    ‖scalarAgeStoppedJumpIncrement reward time state next‖ ≤ 2 * R := by
  unfold scalarAgeStoppedJumpIncrement
  split_ifs
  · exact (norm_sub_le _ _).trans
      (by simpa [two_mul] using add_le_add (hrewardBound _) (hrewardBound _))
  · simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      ((norm_nonneg (reward 0)).trans (hrewardBound 0)))

set_option maxHeartbeats 1600000 in
theorem measurable_scalarAgeStoppedGeneratorSegment
    (multiplier hazard reward : ℝ → ℝ)
    (hmultiplier : Measurable multiplier) (hhazard : Measurable hazard)
    (hreward : Measurable reward) (time : ℝ) :
    Measurable (fun pair : TimedState ℝ × TimedState ℝ =>
      scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        pair.1 pair.2) := by
  let upper : TimedState ℝ × TimedState ℝ → ℝ := fun pair =>
    min (max (pair.2.2 - pair.1.2) 0) (time - pair.1.2)
  let g : (TimedState ℝ × TimedState ℝ) × ℝ → ℝ := fun z =>
    scalarAgeJumpGenerator multiplier hazard reward
      (timedFlow scalarAgeFlow z.1.1 z.2)
  have hupper : Measurable upper := by
    dsimp [upper]
    fun_prop
  have hg : Measurable g := by
    dsimp [g, scalarAgeJumpGenerator, timedFlow, scalarAgeFlow]
    exact ((hmultiplier.comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).add
        measurable_snd)).mul
      (hhazard.comp
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).add
          measurable_snd))).mul
      (measurable_const.sub
        (hreward.comp
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).add
            measurable_snd)))
  let integrand : (TimedState ℝ × TimedState ℝ) × ℝ → ℝ := fun z =>
    Set.indicator
      {z : (TimedState ℝ × TimedState ℝ) × ℝ |
        z.2 ∈ Set.Ioc 0 (upper z.1)} g z
  have hset : MeasurableSet
      {z : (TimedState ℝ × TimedState ℝ) × ℝ |
        z.2 ∈ Set.Ioc 0 (upper z.1)} := by
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hupper.comp measurable_fst))
  have hintegrand : StronglyMeasurable integrand :=
    hg.stronglyMeasurable.indicator hset
  have hint : StronglyMeasurable (fun pair => ∫ s, integrand (pair, s)) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := volume)
      hintegrand
  have hguard : MeasurableSet {pair : TimedState ℝ × TimedState ℝ |
      0 ≤ pair.1.2 ∧ pair.1.2 ≤ time} :=
    (measurableSet_le measurable_const
      (measurable_snd.comp measurable_fst)).inter
        (measurableSet_le (measurable_snd.comp measurable_fst)
          measurable_const)
  have hrepr : (fun pair : TimedState ℝ × TimedState ℝ =>
      scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        pair.1 pair.2) =
      fun pair => if 0 ≤ pair.1.2 ∧ pair.1.2 ≤ time then
        ∫ s, integrand (pair, s) else 0 := by
    funext pair
    simp only [scalarAgeStoppedGeneratorSegment]
    by_cases hp : 0 ≤ pair.1.2 ∧ pair.1.2 ≤ time
    · rw [if_pos hp, if_pos hp]
      have hu : 0 ≤ upper pair := by
        exact le_min (le_max_right _ _) (sub_nonneg.mpr hp.2)
      rw [intervalIntegral.integral_of_le hu, ← integral_indicator measurableSet_Ioc]
      rfl
    · rw [if_neg hp, if_neg hp]
  rw [hrepr]
  exact Measurable.ite hguard hint.measurable measurable_const

theorem scalarAgeStoppedGeneratorSegment_bound
    (multiplier hazard reward : ℝ → ℝ) (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (state next : TimedState ℝ) :
    ‖scalarAgeStoppedGeneratorSegment multiplier hazard reward time state next‖ ≤
      (2 * C * H * R) * time := by
  have hR : 0 ≤ R := (norm_nonneg (reward 0)).trans (hrewardBound 0)
  unfold scalarAgeStoppedGeneratorSegment
  split_ifs with hs
  · have hupper0 : 0 ≤ min (max (next.2 - state.2) 0) (time - state.2) :=
      le_min (le_max_right _ _) (sub_nonneg.mpr hs.2)
    have hupperTime : min (max (next.2 - state.2) 0) (time - state.2) ≤ time :=
      (min_le_right _ _).trans (sub_le_self time hs.1)
    have hgen : ∀ s,
        ‖scalarAgeJumpGenerator multiplier hazard reward
          (timedFlow scalarAgeFlow state s)‖ ≤ 2 * C * H * R := by
      intro s
      have hm := hmultiplier (state.2 + s)
      have hh := hhazard (scalarAgeFlow state.1 s)
      dsimp [scalarAgeJumpGenerator, timedFlow]
      change ‖multiplier (state.2 + s) * hazard (scalarAgeFlow state.1 s) *
        (reward 0 - reward (scalarAgeFlow state.1 s))‖ ≤ 2 * C * H * R
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hm.1,
        Real.norm_of_nonneg hh.1]
      calc
        multiplier (state.2 + s) * hazard (scalarAgeFlow state.1 s) *
            ‖reward 0 - reward (scalarAgeFlow state.1 s)‖ ≤
            C * H * (2 * R) := by
          apply mul_le_mul
          · exact mul_le_mul hm.2 hh.2 hh.1 hC
          · exact (norm_sub_le _ _).trans
              (by simpa [two_mul] using add_le_add (hrewardBound _) (hrewardBound _))
          · exact norm_nonneg _
          · exact mul_nonneg hC hH
        _ = 2 * C * H * R := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ))
      (b := min (max (next.2 - state.2) 0) (time - state.2))
      (C := 2 * C * H * R)
      (fun s _hs => hgen s)
    rw [sub_zero, abs_of_nonneg hupper0] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left hupperTime
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hH) hR))
  · simpa using mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hH) hR) htime

set_option maxHeartbeats 2400000 in
/-- Kernel form of the one-step stopped compensator, valid on every timed
state because both sides are explicitly zero off physical times
`0 ≤ state.time ≤ time`. -/
theorem integral_scalarAgeCandidate_stoppedIncrement_eq_segment
    (multiplier hazard reward : ℝ → ℝ) (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (hrewardMeasurable : Measurable reward)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (state : TimedState ℝ) :
    (∫ next, scalarAgeStoppedJumpIncrement reward time state next
      ∂scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
        hhazard hmultiplierMeasurable hhazardMeasurable state) =
    ∫ next, scalarAgeStoppedGeneratorSegment multiplier hazard reward time
      state next
      ∂scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
        hhazard hmultiplierMeasurable hhazardMeasurable state := by
  by_cases hs : 0 ≤ state.2 ∧ state.2 ≤ time
  · rw [show (∫ next, scalarAgeStoppedJumpIncrement reward time state next
        ∂scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
          hhazard hmultiplierMeasurable hhazardMeasurable state) =
      ∫ next, (if next.2 ≤ time then reward next.1 -
        reward (scalarAgeFlow state.1 (next.2 - state.2)) else 0)
        ∂scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
          hhazard hmultiplierMeasurable hhazardMeasurable state by
      apply integral_congr_ae
      filter_upwards [] with next
      simp [scalarAgeStoppedJumpIncrement, hs]]
    rw [integral_scalarAgeCandidate_stoppedJumpChange_eq_stoppedGenerator
      multiplier hazard reward C H R hC hH hmultiplier hhazard
      hmultiplierMeasurable hhazardMeasurable hrewardMeasurable hrewardBound
      state time hs.2]
    let K := scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
      hhazard hmultiplierMeasurable hhazardMeasurable
    let Λ := scalarAgeDominatingRate C H
    have hΛ : 0 < Λ := scalarAgeDominatingRate_pos C H hC hH
    let gap : TimedState ℝ → ℝ := fun next => next.2 - state.2
    let segment : TimedState ℝ → ℝ := fun next =>
      scalarAgeStoppedGeneratorSegment multiplier hazard reward time state next
    let segmentGap : ℝ → ℝ := fun dt =>
      ∫ s in (0 : ℝ)..min (max dt 0) (time - state.2),
        scalarAgeJumpGenerator multiplier hazard reward
          (timedFlow scalarAgeFlow state s)
    have hgapMeasurable : Measurable gap := by
      dsimp [gap]
      fun_prop
    have hgapLaw : (K state).map gap = expMeasure Λ := by
      simpa [K, Λ, scalarAgeCandidateKernel, gap] using
        timedCandidateKernel_gap_map
          (scalarAgeEventRate multiplier hazard) scalarAgeReset scalarAgeFlow
          Λ hΛ
          (scalarAgeEventRate_nonneg multiplier hazard
            (fun t => (hmultiplier t).1) (fun age => (hhazard age).1))
          (scalarAgeEventRate_total_le multiplier hazard C H hC hH
            hmultiplier hhazard)
          (measurable_scalarAgeEventRate multiplier hazard
            hmultiplierMeasurable hhazardMeasurable)
          measurable_scalarAgeApplyMark measurable_scalarAgeFlow state
    have hsegmentMeasurable : Measurable segment := by
      exact (measurable_scalarAgeStoppedGeneratorSegment multiplier hazard reward
        hmultiplierMeasurable hhazardMeasurable hrewardMeasurable time).comp
          (measurable_const.prodMk measurable_id)
    have hsegmentGapMeasurable : Measurable segmentGap := by
      have hcanonical : Measurable (fun dt : ℝ =>
          ((0 : ℝ), state.2 + dt)) := measurable_const.prodMk
            (measurable_const.add measurable_id)
      have hcomp := hsegmentMeasurable.comp hcanonical
      have heq : (fun dt : ℝ => segment ((0 : ℝ), state.2 + dt)) =
          segmentGap := by
        funext dt
        simp [segment, segmentGap, scalarAgeStoppedGeneratorSegment, hs]
      rw [← heq]
      exact hcomp
    calc
      (∫ gap,
          (∫ s in (0 : ℝ)..min (max gap 0) (time - state.2),
            scalarAgeJumpGenerator multiplier hazard reward
              (timedFlow scalarAgeFlow state s)) ∂expMeasure Λ) =
          ∫ dt, segmentGap dt ∂(K state).map gap := by
            rw [hgapLaw]
      _ = ∫ next, segmentGap (gap next) ∂K state := by
        rw [integral_map hgapMeasurable.aemeasurable
          hsegmentGapMeasurable.aestronglyMeasurable]
      _ = ∫ next, segment next ∂K state := by
        apply integral_congr_ae
        filter_upwards [] with next
        simp [segment, segmentGap, gap, scalarAgeStoppedGeneratorSegment, hs]
  · apply integral_congr_ae
    filter_upwards [] with next
    simp [scalarAgeStoppedJumpIncrement,
      scalarAgeStoppedGeneratorSegment, hs]

set_option maxHeartbeats 3200000 in
/-- Finite deterministic truncations may be summed under expectation: every
stopped candidate increment is replaced by its compensated physical-time
generator segment. -/
theorem integral_sum_scalarAgeStoppedJump_eq_generatorSegment
    (multiplier hazard reward : ℝ → ℝ) (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (hrewardMeasurable : Measurable reward)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] (N : ℕ) :
    (∫ path,
        ∑ j ∈ Finset.range N,
          scalarAgeStoppedJumpIncrement reward time (path j) (path (j + 1))
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) =
      ∫ path,
        ∑ j ∈ Finset.range N,
          scalarAgeStoppedGeneratorSegment multiplier hazard reward time
            (path j) (path (j + 1))
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ := by
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
    hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  let initial : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  letI : IsProbabilityMeasure initial :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  let P := FinitePDMP.homogeneousTrajectoryMeasureFrom K initial
  letI : IsProbabilityMeasure P := inferInstance
  have hjumpMeasurable (j : ℕ) : Measurable (fun path : ℕ → TimedState ℝ =>
      scalarAgeStoppedJumpIncrement reward time (path j) (path (j + 1))) :=
    (measurable_scalarAgeStoppedJumpIncrement reward hrewardMeasurable time).comp
      ((measurable_pi_apply j : Measurable
        (fun path : ℕ → TimedState ℝ => path j)).prodMk
          (measurable_pi_apply (j + 1)))
  have hsegmentMeasurable (j : ℕ) : Measurable (fun path : ℕ → TimedState ℝ =>
      scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        (path j) (path (j + 1))) :=
    (measurable_scalarAgeStoppedGeneratorSegment multiplier hazard reward
      hmultiplierMeasurable hhazardMeasurable hrewardMeasurable time).comp
        ((measurable_pi_apply j : Measurable
          (fun path : ℕ → TimedState ℝ => path j)).prodMk
            (measurable_pi_apply (j + 1)))
  have hjumpIntegrable (j : ℕ) : Integrable (fun path : ℕ → TimedState ℝ =>
      scalarAgeStoppedJumpIncrement reward time (path j) (path (j + 1))) P := by
    apply Integrable.of_bound (hjumpMeasurable j).aestronglyMeasurable (2 * R)
    exact ae_of_all _ fun path =>
      scalarAgeStoppedJumpIncrement_bound reward R time hrewardBound
        (path j) (path (j + 1))
  have hsegmentIntegrable (j : ℕ) : Integrable
      (fun path : ℕ → TimedState ℝ =>
        scalarAgeStoppedGeneratorSegment multiplier hazard reward time
          (path j) (path (j + 1))) P := by
    apply Integrable.of_bound (hsegmentMeasurable j).aestronglyMeasurable
      ((2 * C * H * R) * time)
    exact ae_of_all _ fun path =>
      scalarAgeStoppedGeneratorSegment_bound multiplier hazard reward
        C H R time hC hH htime hmultiplier hhazard hrewardBound
          (path j) (path (j + 1))
  have hone (j : ℕ) :
      (∫ path, scalarAgeStoppedJumpIncrement reward time
          (path j) (path (j + 1)) ∂P) =
        ∫ path, scalarAgeStoppedGeneratorSegment multiplier hazard reward time
          (path j) (path (j + 1)) ∂P := by
    let lastIndex : Finset.Iic j := ⟨j, Finset.mem_Iic.mpr le_rfl⟩
    let fJump : (((i : Finset.Iic j) → TimedState ℝ) × TimedState ℝ) → ℝ :=
      fun pair => scalarAgeStoppedJumpIncrement reward time
        (pair.1 lastIndex) pair.2
    let fSegment : (((i : Finset.Iic j) → TimedState ℝ) × TimedState ℝ) → ℝ :=
      fun pair => scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        (pair.1 lastIndex) pair.2
    have hcurrent : Measurable
        (fun pair : (((i : Finset.Iic j) → TimedState ℝ) × TimedState ℝ) =>
          pair.1 lastIndex) :=
      (measurable_pi_apply lastIndex).comp measurable_fst
    have hfJump : Measurable fJump := by
      exact (measurable_scalarAgeStoppedJumpIncrement reward
        hrewardMeasurable time).comp (hcurrent.prodMk measurable_snd)
    have hfSegment : Measurable fSegment := by
      exact (measurable_scalarAgeStoppedGeneratorSegment multiplier hazard reward
        hmultiplierMeasurable hhazardMeasurable hrewardMeasurable time).comp
          (hcurrent.prodMk measurable_snd)
    have hleft := FinitePDMP.integral_homogeneousTrajectoryMeasureFrom_next
      K initial j fJump hfJump (2 * R)
        (fun pair => scalarAgeStoppedJumpIncrement_bound reward R time
          hrewardBound (pair.1 lastIndex) pair.2)
    have hright := FinitePDMP.integral_homogeneousTrajectoryMeasureFrom_next
      K initial j fSegment hfSegment ((2 * C * H * R) * time)
        (fun pair => scalarAgeStoppedGeneratorSegment_bound
          multiplier hazard reward C H R time hC hH htime hmultiplier
            hhazard hrewardBound (pair.1 lastIndex) pair.2)
    rw [show (∫ path, scalarAgeStoppedJumpIncrement reward time
        (path j) (path (j + 1)) ∂P) =
      ∫ path, fJump (Preorder.frestrictLe j path, path (j + 1)) ∂P by rfl]
    rw [hleft]
    rw [show (∫ path, scalarAgeStoppedGeneratorSegment multiplier hazard reward
        time (path j) (path (j + 1)) ∂P) =
      ∫ path, fSegment (Preorder.frestrictLe j path, path (j + 1)) ∂P by rfl]
    rw [hright]
    apply integral_congr_ae
    filter_upwards [] with path
    exact integral_scalarAgeCandidate_stoppedIncrement_eq_segment
      multiplier hazard reward C H R time hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable hrewardMeasurable hrewardBound
          (path j)
  change (∫ path, ∑ j ∈ Finset.range N,
      scalarAgeStoppedJumpIncrement reward time (path j) (path (j + 1)) ∂P) =
    ∫ path, ∑ j ∈ Finset.range N,
      scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        (path j) (path (j + 1)) ∂P
  rw [integral_finsetSum _ (fun j _hj => hjumpIntegrable j),
    integral_finsetSum _ (fun j _hj => hsegmentIntegrable j)]
  exact Finset.sum_congr rfl fun j _hj => hone j

theorem measurable_scalarAgeJumpGenerator
    (multiplier hazard reward : ℝ → ℝ)
    (hmultiplier : Measurable multiplier) (hhazard : Measurable hazard)
    (hreward : Measurable reward) :
    Measurable (scalarAgeJumpGenerator multiplier hazard reward) := by
  unfold scalarAgeJumpGenerator
  exact ((hmultiplier.comp measurable_snd).mul
    (hhazard.comp measurable_fst)).mul
      (measurable_const.sub (hreward.comp measurable_fst))

theorem scalarAgeJumpGenerator_bound
    (multiplier hazard reward : ℝ → ℝ) (C H R : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (state : TimedState ℝ) :
    ‖scalarAgeJumpGenerator multiplier hazard reward state‖ ≤
      2 * C * H * R := by
  have hm := hmultiplier state.2
  have hh := hhazard state.1
  dsimp [scalarAgeJumpGenerator]
  change ‖multiplier state.2 * hazard state.1 *
    (reward 0 - reward state.1)‖ ≤ 2 * C * H * R
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hm.1,
    Real.norm_of_nonneg hh.1]
  calc
    multiplier state.2 * hazard state.1 * ‖reward 0 - reward state.1‖ ≤
        C * H * (2 * R) := by
      apply mul_le_mul
      · exact mul_le_mul hm.2 hh.2 hh.1 hC
      · exact (norm_sub_le _ _).trans
          (by simpa [two_mul] using add_le_add (hrewardBound _) (hrewardBound _))
      · exact norm_nonneg _
      · exact mul_nonneg hC hH
    _ = 2 * C * H * R := by ring

/-- Once a strict candidate path has crossed the horizon, the stopped jump
sum has stabilized at the random last-candidate index. -/
theorem sum_scalarAgeStoppedJumpIncrement_eq_cutoff
    (reward : ℝ → ℝ) (time : ℝ)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) (hN : n ≤ N) :
    (∑ j ∈ Finset.range N,
      scalarAgeStoppedJumpIncrement reward time (path j) (path (j + 1))) =
      ∑ j ∈ Finset.range n, scalarAgeCandidateJumpChange reward path j := by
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
      simp [scalarAgeStoppedJumpIncrement, hj0, hjTime, hjnTime,
        scalarAgeCandidateJumpChange]
  | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih (by omega)]
      have hcross : time < (path (n + k + 1)).2 :=
        hupper.trans_le (hstrict.monotone (by omega))
      simp [scalarAgeStoppedJumpIncrement, not_le.mpr hcross]

/-- The reset generator evaluated on the real-time interpolation. -/
def scalarAgeRealTimeJumpGenerator
    (multiplier hazard reward : ℝ → ℝ)
    (path : ℕ → TimedState ℝ) (time : ℝ) : ℝ :=
  scalarAgeJumpGenerator multiplier hazard reward
    (scalarAgeRealTime path time, time)

theorem scalarAgeStoppedGeneratorSegment_eq_candidateIntegral
    (multiplier hazard reward : ℝ → ℝ) (time : ℝ)
    (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2)) (j : ℕ)
    (hstate0 : 0 ≤ (path j).2) (hnext : (path (j + 1)).2 ≤ time) :
    scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        (path j) (path (j + 1)) =
      ∫ s in (path j).2..(path (j + 1)).2,
        scalarAgeRealTimeJumpGenerator multiplier hazard reward path s := by
  have hgap : 0 ≤ (path (j + 1)).2 - (path j).2 :=
    sub_nonneg.mpr (hstrict.monotone (Nat.le_succ j))
  have hstateTime : (path j).2 ≤ time :=
    (hstrict.monotone (Nat.le_succ j)).trans hnext
  have hgapLe : (path (j + 1)).2 - (path j).2 ≤ time - (path j).2 :=
    sub_le_sub_right hnext _
  unfold scalarAgeStoppedGeneratorSegment
  rw [if_pos ⟨hstate0, hstateTime⟩]
  rw [max_eq_left hgap, min_eq_left hgapLe]
  let qLocal : ℝ → ℝ := fun u =>
    scalarAgeJumpGenerator multiplier hazard reward
      (timedFlow scalarAgeFlow (path j) u)
  let flowed : ℝ → ℝ := fun s =>
    scalarAgeJumpGenerator multiplier hazard reward
      (timedFlow scalarAgeFlow (path j) (s - (path j).2))
  have hshift : (∫ u in (0 : ℝ)..(path (j + 1)).2 - (path j).2, qLocal u) =
      ∫ s in (path j).2..(path (j + 1)).2, flowed s := by
    have h := intervalIntegral.integral_comp_add_right flowed (path j).2
      (a := (0 : ℝ)) (b := (path (j + 1)).2 - (path j).2)
    simpa [qLocal, flowed, sub_eq_add_neg, add_assoc] using h
  rw [hshift]
  apply intervalIntegral.integral_congr_ae_restrict
  have hae := ae_scalarAgeRealTime_eq_flow_on_candidateInterval path hstrict j
  filter_upwards [hae] with s hs
  simp [flowed, scalarAgeRealTimeJumpGenerator, hs, timedFlow]

theorem scalarAgeStoppedGeneratorSegment_eq_finalIntegral
    (multiplier hazard reward : ℝ → ℝ) (time : ℝ)
    (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2)) (n : ℕ)
    (hstate0 : 0 ≤ (path n).2) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        (path n) (path (n + 1)) =
      ∫ s in (path n).2..time,
        scalarAgeRealTimeJumpGenerator multiplier hazard reward path s := by
  have hgap : 0 ≤ (path (n + 1)).2 - (path n).2 :=
    sub_nonneg.mpr (hstrict.monotone (Nat.le_succ n))
  have hpartial : time - (path n).2 ≤ (path (n + 1)).2 - (path n).2 :=
    sub_le_sub_right hupper.le _
  unfold scalarAgeStoppedGeneratorSegment
  rw [if_pos ⟨hstate0, hlower⟩]
  rw [max_eq_left hgap, min_eq_right hpartial]
  let qLocal : ℝ → ℝ := fun u =>
    scalarAgeJumpGenerator multiplier hazard reward
      (timedFlow scalarAgeFlow (path n) u)
  let flowed : ℝ → ℝ := fun s =>
    scalarAgeJumpGenerator multiplier hazard reward
      (timedFlow scalarAgeFlow (path n) (s - (path n).2))
  have hshift : (∫ u in (0 : ℝ)..time - (path n).2, qLocal u) =
      ∫ s in (path n).2..time, flowed s := by
    have h := intervalIntegral.integral_comp_add_right flowed (path n).2
      (a := (0 : ℝ)) (b := time - (path n).2)
    simpa [qLocal, flowed, sub_eq_add_neg, add_assoc] using h
  rw [hshift]
  apply intervalIntegral.integral_congr_ae_restrict
  have hae := ae_scalarAgeRealTime_eq_flow_on_finalInterval
    path hstrict n time hlower hupper
  filter_upwards [hae] with s hs
  simp [flowed, scalarAgeRealTimeJumpGenerator, hs, timedFlow]

theorem scalarAgeRealTimeJumpGenerator_intervalIntegrable_candidate
    (multiplier hazard reward : ℝ → ℝ) (C H R : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (hrewardMeasurable : Measurable reward)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2)) (j : ℕ) :
    IntervalIntegrable
      (scalarAgeRealTimeJumpGenerator multiplier hazard reward path) volume
      (path j).2 (path (j + 1)).2 := by
  let flowed : ℝ → ℝ := fun s =>
    scalarAgeJumpGenerator multiplier hazard reward
      (timedFlow scalarAgeFlow (path j) (s - (path j).2))
  have hflowedMeasurable : Measurable flowed :=
    (measurable_scalarAgeJumpGenerator multiplier hazard reward
      hmultiplierMeasurable hhazardMeasurable hrewardMeasurable).comp
        ((measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow).comp
          (measurable_const.prodMk (measurable_id.sub measurable_const)))
  have hflowedInterval : IntervalIntegrable flowed volume
      (path j).2 (path (j + 1)).2 := by
    rw [intervalIntegrable_iff]
    apply IntegrableOn.of_bound (by simp [Real.volume_uIoc])
      hflowedMeasurable.aestronglyMeasurable.restrict (2 * C * H * R)
    exact ae_restrict_of_forall_mem measurableSet_uIoc fun s _hs =>
      scalarAgeJumpGenerator_bound multiplier hazard reward C H R hC hH
        hmultiplier hhazard hrewardBound
          (timedFlow scalarAgeFlow (path j) (s - (path j).2))
  have hae := ae_scalarAgeRealTime_eq_flow_on_candidateInterval path hstrict j
  apply hflowedInterval.congr_ae
  filter_upwards [hae] with s hs
  simp [flowed, scalarAgeRealTimeJumpGenerator, hs, timedFlow]

theorem scalarAgeRealTimeJumpGenerator_intervalIntegrable_final
    (multiplier hazard reward : ℝ → ℝ) (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (hrewardMeasurable : Measurable reward)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (path : ℕ → TimedState ℝ)
    (hstrict : StrictMono (fun n => (path n).2)) (n : ℕ)
    (hlower : (path n).2 ≤ time) (hupper : time < (path (n + 1)).2) :
    IntervalIntegrable
      (scalarAgeRealTimeJumpGenerator multiplier hazard reward path) volume
      (path n).2 time := by
  let flowed : ℝ → ℝ := fun s =>
    scalarAgeJumpGenerator multiplier hazard reward
      (timedFlow scalarAgeFlow (path n) (s - (path n).2))
  have hflowedMeasurable : Measurable flowed :=
    (measurable_scalarAgeJumpGenerator multiplier hazard reward
      hmultiplierMeasurable hhazardMeasurable hrewardMeasurable).comp
        ((measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow).comp
          (measurable_const.prodMk (measurable_id.sub measurable_const)))
  have hflowedInterval : IntervalIntegrable flowed volume (path n).2 time := by
    rw [intervalIntegrable_iff]
    apply IntegrableOn.of_bound (by simp [Real.volume_uIoc])
      hflowedMeasurable.aestronglyMeasurable.restrict (2 * C * H * R)
    exact ae_restrict_of_forall_mem measurableSet_uIoc fun s _hs =>
      scalarAgeJumpGenerator_bound multiplier hazard reward C H R hC hH
        hmultiplier hhazard hrewardBound
          (timedFlow scalarAgeFlow (path n) (s - (path n).2))
  have hae := ae_scalarAgeRealTime_eq_flow_on_finalInterval
    path hstrict n time hlower hupper
  apply hflowedInterval.congr_ae
  filter_upwards [hae] with s hs
  simp [flowed, scalarAgeRealTimeJumpGenerator, hs, timedFlow]

set_option maxHeartbeats 2400000 in
/-- At the first deterministic truncation past the random cutoff, the sum of
stopped generator segments is exactly the single physical-time generator
integral. -/
theorem sum_scalarAgeStoppedGeneratorSegment_eq_integral
    (multiplier hazard reward : ℝ → ℝ) (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (hrewardMeasurable : Measurable reward)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    (∑ j ∈ Finset.range (n + 1),
      scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        (path j) (path (j + 1))) =
      ∫ s in (0 : ℝ)..time,
        scalarAgeRealTimeJumpGenerator multiplier hazard reward path s := by
  let drift := scalarAgeRealTimeJumpGenerator multiplier hazard reward path
  have hstate0 (j : ℕ) : 0 ≤ (path j).2 := by
    rw [← hzero]
    exact hstrict.monotone (Nat.zero_le j)
  have hsegment (j : ℕ) : IntervalIntegrable drift volume
      (path j).2 (path (j + 1)).2 :=
    scalarAgeRealTimeJumpGenerator_intervalIntegrable_candidate
      multiplier hazard reward C H R hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable hrewardMeasurable hrewardBound
          path hstrict j
  have hprefix : IntervalIntegrable drift volume (path 0).2 (path n).2 :=
    IntervalIntegrable.trans_iterate_Ico (Nat.zero_le n)
      (fun j _hj => hsegment j)
  have hfinal : IntervalIntegrable drift volume (path n).2 time :=
    scalarAgeRealTimeJumpGenerator_intervalIntegrable_final
      multiplier hazard reward C H R time hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable hrewardMeasurable hrewardBound
          path hstrict n hlower hupper
  have hsum : (∑ j ∈ Finset.range n,
      ∫ s in (path j).2..(path (j + 1)).2, drift s) =
      ∫ s in (path 0).2..(path n).2, drift s := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := drift) (μ := volume) (a := fun j => (path j).2)
      (Nat.zero_le n) (fun j _hj => hsegment j)
  rw [Finset.sum_range_succ]
  calc
    (∑ j ∈ Finset.range n,
        scalarAgeStoppedGeneratorSegment multiplier hazard reward time
          (path j) (path (j + 1))) +
        scalarAgeStoppedGeneratorSegment multiplier hazard reward time
          (path n) (path (n + 1)) =
      (∑ j ∈ Finset.range n,
        ∫ s in (path j).2..(path (j + 1)).2, drift s) +
        ∫ s in (path n).2..time, drift s := by
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            have hjn := Finset.mem_range.mp hj
            exact scalarAgeStoppedGeneratorSegment_eq_candidateIntegral
              multiplier hazard reward time path hstrict j (hstate0 j)
                ((hstrict.monotone (Nat.succ_le_iff.mpr hjn)).trans hlower)
          · exact scalarAgeStoppedGeneratorSegment_eq_finalIntegral
              multiplier hazard reward time path hstrict n (hstate0 n)
                hlower hupper
    _ = (∫ s in (path 0).2..(path n).2, drift s) +
        ∫ s in (path n).2..time, drift s := by rw [hsum]
    _ = ∫ s in (path 0).2..time, drift s :=
      intervalIntegral.integral_add_adjacent_intervals hprefix hfinal
    _ = ∫ s in (0 : ℝ)..time,
        scalarAgeRealTimeJumpGenerator multiplier hazard reward path s := by
      simp [drift, hzero]

theorem sum_scalarAgeStoppedGeneratorSegment_eq_integral_of_cutoff_le
    (multiplier hazard reward : ℝ → ℝ) (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (hrewardMeasurable : Measurable reward)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) (hN : n + 1 ≤ N) :
    (∑ j ∈ Finset.range N,
      scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        (path j) (path (j + 1))) =
      ∫ s in (0 : ℝ)..time,
        scalarAgeRealTimeJumpGenerator multiplier hazard reward path s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero =>
      exact sum_scalarAgeStoppedGeneratorSegment_eq_integral
        multiplier hazard reward C H R time hC hH hmultiplier hhazard
          hmultiplierMeasurable hhazardMeasurable hrewardMeasurable hrewardBound
            path hzero hstrict n hlower hupper
  | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih (by omega)]
      have hpast : time < (path (n + 1 + k)).2 :=
        hupper.trans_le (hstrict.monotone (by omega))
      simp [scalarAgeStoppedGeneratorSegment, not_le.mpr hpast]

theorem norm_sum_scalarAgeCandidateJumpChange_le
    (test test' : ℝ → ℝ) (R D time : ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test')
    (htestBound : ∀ age, ‖test age‖ ≤ R)
    (htest'Bound : ∀ age, ‖test' age‖ ≤ D)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (htime : 0 ≤ time) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    ‖∑ j ∈ Finset.range n, scalarAgeCandidateJumpChange test path j‖ ≤
      2 * R + D * time := by
  have hD : 0 ≤ D := (norm_nonneg (test' 0)).trans (htest'Bound 0)
  have hdynkin := scalarAgeRealTime_pathwise_dynkin test test' htest htest'
    path hzero hstrict n time hlower hupper
  have hint : ‖∫ s in (0 : ℝ)..time,
      test' (scalarAgeRealTime path s)‖ ≤ D * time := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := time) (C := D)
      (fun s _hs => htest'Bound (scalarAgeRealTime path s))
    rw [sub_zero, abs_of_nonneg htime] at hnorm
    exact hnorm
  have hrewards : ‖test (scalarAgeRealTime path time) - test (path 0).1‖ ≤
      2 * R :=
    (norm_sub_le _ _).trans
      (by simpa [two_mul] using add_le_add (htestBound _) (htestBound _))
  have hsum : (∑ j ∈ Finset.range n,
      scalarAgeCandidateJumpChange test path j) =
      (test (scalarAgeRealTime path time) - test (path 0).1) -
        ∫ s in (0 : ℝ)..time, test' (scalarAgeRealTime path s) := by
    linarith
  rw [hsum]
  exact (norm_sub_le _ _).trans (add_le_add hrewards hint)

theorem norm_sum_scalarAgeStoppedJumpIncrement_le
    (test test' : ℝ → ℝ) (R D time : ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test')
    (htestBound : ∀ age, ‖test age‖ ≤ R)
    (htest'Bound : ∀ age, ‖test' age‖ ≤ D)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (htime : 0 ≤ time) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    ‖∑ j ∈ Finset.range N,
      scalarAgeStoppedJumpIncrement test time (path j) (path (j + 1))‖ ≤
      2 * R + D * time := by
  by_cases hN : N ≤ n
  · have hprefix : (∑ j ∈ Finset.range N,
        scalarAgeStoppedJumpIncrement test time (path j) (path (j + 1))) =
        ∑ j ∈ Finset.range N, scalarAgeCandidateJumpChange test path j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have h0j : (path 0).2 ≤ (path j).2 :=
        hstrict.monotone (Nat.zero_le j)
      have hjnext : (path (j + 1)).2 ≤ time :=
        (hstrict.monotone ((Nat.succ_le_iff.mpr hjN).trans hN)).trans hlower
      have hjtime : (path j).2 ≤ time :=
        (hstrict.monotone (Nat.le_succ j)).trans hjnext
      have hj0 : 0 ≤ (path j).2 := by simpa [hzero] using h0j
      simp [scalarAgeStoppedJumpIncrement, hj0, hjtime, hjnext,
        scalarAgeCandidateJumpChange]
    rw [hprefix]
    have hNtime : (path N).2 ≤ time :=
      (hstrict.monotone hN).trans hlower
    have hN0 : 0 ≤ (path N).2 := by
      rw [← hzero]
      exact hstrict.monotone (Nat.zero_le N)
    have hbound := norm_sum_scalarAgeCandidateJumpChange_le
      test test' R D (path N).2 htest htest' htestBound htest'Bound
        path hzero hstrict N hN0 le_rfl
          (hstrict (Nat.lt_succ_self N))
    exact hbound.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hNtime
        ((norm_nonneg (test' 0)).trans (htest'Bound 0))) _)
  · have hnN : n ≤ N := Nat.le_of_lt (lt_of_not_ge hN)
    rw [sum_scalarAgeStoppedJumpIncrement_eq_cutoff test time path hzero
      hstrict n N hlower hupper hnN]
    exact norm_sum_scalarAgeCandidateJumpChange_le test test' R D time
      htest htest' htestBound htest'Bound path hzero hstrict n htime
        hlower hupper

set_option maxHeartbeats 2400000 in
theorem sum_scalarAgeStoppedGeneratorSegment_prefix_eq_integral
    (multiplier hazard reward : ℝ → ℝ) (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (hrewardMeasurable : Measurable reward)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (N : ℕ) (hNtime : (path N).2 ≤ time) :
    (∑ j ∈ Finset.range N,
      scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        (path j) (path (j + 1))) =
      ∫ s in (0 : ℝ)..(path N).2,
        scalarAgeRealTimeJumpGenerator multiplier hazard reward path s := by
  let drift := scalarAgeRealTimeJumpGenerator multiplier hazard reward path
  have hstate0 (j : ℕ) : 0 ≤ (path j).2 := by
    rw [← hzero]
    exact hstrict.monotone (Nat.zero_le j)
  have hsegment (j : ℕ) : IntervalIntegrable drift volume
      (path j).2 (path (j + 1)).2 :=
    scalarAgeRealTimeJumpGenerator_intervalIntegrable_candidate
      multiplier hazard reward C H R hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable hrewardMeasurable hrewardBound
          path hstrict j
  have hsum : (∑ j ∈ Finset.range N,
      ∫ s in (path j).2..(path (j + 1)).2, drift s) =
      ∫ s in (path 0).2..(path N).2, drift s := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := drift) (μ := volume) (a := fun j => (path j).2)
      (Nat.zero_le N) (fun j _hj => hsegment j)
  calc
    (∑ j ∈ Finset.range N,
      scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        (path j) (path (j + 1))) =
      ∑ j ∈ Finset.range N,
        ∫ s in (path j).2..(path (j + 1)).2, drift s := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjN := Finset.mem_range.mp hj
          exact scalarAgeStoppedGeneratorSegment_eq_candidateIntegral
            multiplier hazard reward time path hstrict j (hstate0 j)
              ((hstrict.monotone (Nat.succ_le_iff.mpr hjN)).trans hNtime)
    _ = ∫ s in (path 0).2..(path N).2, drift s := hsum
    _ = ∫ s in (0 : ℝ)..(path N).2,
        scalarAgeRealTimeJumpGenerator multiplier hazard reward path s := by
      simp [drift, hzero]

theorem norm_sum_scalarAgeStoppedGeneratorSegment_le
    (multiplier hazard reward : ℝ → ℝ) (C H R time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (hrewardMeasurable : Measurable reward)
    (hrewardBound : ∀ age, ‖reward age‖ ≤ R)
    (path : ℕ → TimedState ℝ) (hzero : (path 0).2 = 0)
    (hstrict : StrictMono (fun n => (path n).2))
    (n N : ℕ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    ‖∑ j ∈ Finset.range N,
      scalarAgeStoppedGeneratorSegment multiplier hazard reward time
        (path j) (path (j + 1))‖ ≤ (2 * C * H * R) * time := by
  have hG : 0 ≤ 2 * C * H * R := by
    have hR : 0 ≤ R := (norm_nonneg (reward 0)).trans (hrewardBound 0)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hH) hR
  by_cases hN : N ≤ n
  · rw [sum_scalarAgeStoppedGeneratorSegment_prefix_eq_integral
      multiplier hazard reward C H R time hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable hrewardMeasurable hrewardBound
          path hzero hstrict N ((hstrict.monotone hN).trans hlower)]
    have hN0 : 0 ≤ (path N).2 := by
      rw [← hzero]
      exact hstrict.monotone (Nat.zero_le N)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (path N).2) (C := 2 * C * H * R)
      (fun s _hs => scalarAgeJumpGenerator_bound multiplier hazard reward
        C H R hC hH hmultiplier hhazard hrewardBound
          (scalarAgeRealTime path s, s))
    rw [sub_zero, abs_of_nonneg hN0] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left
      ((hstrict.monotone hN).trans hlower) hG)
  · have hnN : n + 1 ≤ N := Nat.succ_le_iff.mpr (lt_of_not_ge hN)
    rw [sum_scalarAgeStoppedGeneratorSegment_eq_integral_of_cutoff_le
      multiplier hazard reward C H R time hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable hrewardMeasurable hrewardBound
          path hzero hstrict n N hlower hupper hnN]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := time) (C := 2 * C * H * R)
      (fun s _hs => scalarAgeJumpGenerator_bound multiplier hazard reward
        C H R hC hH hmultiplier hhazard hrewardBound
          (scalarAgeRealTime path s, s))
    rw [sub_zero, abs_of_nonneg htime] at hnorm
    exact hnorm

/-- Measurability of a fixed-horizon physical-time integral of any
measurable observable of `(age,time)` along the real-time interpolation. -/
theorem measurable_scalarAgeRealTime_intervalIntegral
    (field : TimedState ℝ → ℝ) (hfield : Measurable field)
    (time : ℝ) (htime : 0 ≤ time) :
    Measurable (fun path : ℕ → TimedState ℝ =>
      ∫ s in (0 : ℝ)..time, field (scalarAgeRealTime path s, s)) := by
  let g : ((ℕ → TimedState ℝ) × ℝ) → ℝ := fun z =>
    field (scalarAgeRealTime z.1 z.2, z.2)
  have hg : Measurable g := hfield.comp
    (measurable_scalarAgeRealTime.prodMk measurable_snd)
  let integrand : ((ℕ → TimedState ℝ) × ℝ) → ℝ := fun z =>
    Set.indicator (Prod.snd ⁻¹' Set.Ioc (0 : ℝ) time) g z
  have hintegrand : StronglyMeasurable integrand :=
    hg.stronglyMeasurable.indicator (measurableSet_Ioc.preimage measurable_snd)
  have hint : StronglyMeasurable (fun path => ∫ s, integrand (path, s)) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := volume)
      hintegrand
  have heq : (fun path : ℕ → TimedState ℝ =>
      ∫ s in (0 : ℝ)..time, field (scalarAgeRealTime path s, s)) =
      fun path => ∫ s, integrand (path, s) := by
    funext path
    rw [intervalIntegral.integral_of_le htime, ← integral_indicator measurableSet_Ioc]
    rfl
  rw [heq]
  exact hint.measurable

set_option maxHeartbeats 4800000 in
/-- Expected physical-time Dynkin identity for the constructed bounded
scalar renewal PDMP, initialized from an arbitrary probability age law.  The
proof sums the exact one-step compensators, uses local finiteness to identify
the random cutoff, and justifies passage to expectation by dominated
convergence with explicit finite-horizon bounds. -/
theorem integral_scalarAgeRealTime_dynkin_residual_eq_jumpGenerator
    (multiplier hazard test test' : ℝ → ℝ) (C H R D time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test')
    (htestBound : ∀ age, ‖test age‖ ≤ R)
    (htest'Bound : ∀ age, ‖test' age‖ ≤ D)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    (∫ path,
        ((test (scalarAgeRealTime path time) - test (path 0).1) -
          ∫ s in (0 : ℝ)..time, test' (scalarAgeRealTime path s))
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) =
      ∫ path,
        (∫ s in (0 : ℝ)..time,
          scalarAgeRealTimeJumpGenerator multiplier hazard test path s)
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  let jumpSum : ℕ → (ℕ → TimedState ℝ) → ℝ := fun N path =>
    ∑ j ∈ Finset.range N,
      scalarAgeStoppedJumpIncrement test time (path j) (path (j + 1))
  let generatorSum : ℕ → (ℕ → TimedState ℝ) → ℝ := fun N path =>
    ∑ j ∈ Finset.range N,
      scalarAgeStoppedGeneratorSegment multiplier hazard test time
        (path j) (path (j + 1))
  let jumpLimit : (ℕ → TimedState ℝ) → ℝ := fun path =>
    (test (scalarAgeRealTime path time) - test (path 0).1) -
      ∫ s in (0 : ℝ)..time, test' (scalarAgeRealTime path s)
  let generatorLimit : (ℕ → TimedState ℝ) → ℝ := fun path =>
    ∫ s in (0 : ℝ)..time,
      scalarAgeRealTimeJumpGenerator multiplier hazard test path s
  letI : IsProbabilityMeasure P := inferInstance
  have htestContinuous : Continuous test := continuous_iff_continuousAt.mpr
    (fun age => (htest age).continuousAt)
  have htestMeasurable : Measurable test := htestContinuous.measurable
  have hjumpSumMeasurable (N : ℕ) : Measurable (jumpSum N) := by
    dsimp [jumpSum]
    apply Finset.measurable_sum
    intro j _hj
    exact (measurable_scalarAgeStoppedJumpIncrement test htestMeasurable time).comp
      ((measurable_pi_apply j : Measurable
        (fun path : ℕ → TimedState ℝ => path j)).prodMk
          (measurable_pi_apply (j + 1)))
  have hgeneratorSumMeasurable (N : ℕ) : Measurable (generatorSum N) := by
    dsimp [generatorSum]
    apply Finset.measurable_sum
    intro j _hj
    exact (measurable_scalarAgeStoppedGeneratorSegment multiplier hazard test
      hmultiplierMeasurable hhazardMeasurable htestMeasurable time).comp
        ((measurable_pi_apply j : Measurable
          (fun path : ℕ → TimedState ℝ => path j)).prodMk
            (measurable_pi_apply (j + 1)))
  have htransportMeasurable : Measurable (fun path : ℕ → TimedState ℝ =>
      ∫ s in (0 : ℝ)..time, test' (scalarAgeRealTime path s)) := by
    simpa using measurable_scalarAgeRealTime_intervalIntegral
      (fun state : TimedState ℝ => test' state.1)
      (htest'.measurable.comp measurable_fst) time htime
  have hjumpLimitMeasurable : Measurable jumpLimit := by
    dsimp [jumpLimit]
    exact ((htestMeasurable.comp (measurable_scalarAgeRealTime_fixed time)).sub
      (htestMeasurable.comp
        ((measurable_pi_apply 0 : Measurable
          (fun path : ℕ → TimedState ℝ => path 0)).fst))).sub
            htransportMeasurable
  have hgeneratorLimitMeasurable : Measurable generatorLimit := by
    dsimp [generatorLimit, scalarAgeRealTimeJumpGenerator]
    exact measurable_scalarAgeRealTime_intervalIntegral
      (scalarAgeJumpGenerator multiplier hazard test)
      (measurable_scalarAgeJumpGenerator multiplier hazard test
        hmultiplierMeasurable hhazardMeasurable htestMeasurable) time htime
  have hzeroMap : P.map (fun path => path 0) =
      Γ.map (fun age => (age, 0)) := by
    let K := scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
      hhazard hmultiplierMeasurable hhazardMeasurable
    letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
      hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
        hhazardMeasurable
    let initial : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
    letI : IsProbabilityMeasure initial :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    simpa [P, scalarAgeTrajectoryMeasureFrom, K, initial] using
      FinitePDMP.homogeneousTrajectoryMeasureFrom_map_zero K initial
  have hzero : ∀ᵐ path ∂P, (path 0).2 = 0 := by
    have hzeroSet : MeasurableSet {state : TimedState ℝ | state.2 = 0} :=
      measurableSet_eq_fun measurable_snd measurable_const
    change ∀ᵐ path ∂P, path 0 ∈ {state : TimedState ℝ | state.2 = 0}
    apply (ae_map_iff (μ := P)
      ((measurable_pi_apply 0 : Measurable
        (fun path : ℕ → TimedState ℝ => path 0)).aemeasurable) hzeroSet).1
    rw [hzeroMap]
    apply (ae_map_iff (μ := Γ) (by fun_prop) hzeroSet).2
    exact Filter.Eventually.of_forall fun _age => rfl
  have hstrict : ∀ᵐ path ∂P, StrictMono (fun n => (path n).2) := by
    simpa [P] using ae_scalarAgeTrajectoryMeasureFrom_time_strictMono
      multiplier hazard C H hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable Γ
  have hfinite : ∀ᵐ path ∂P,
      ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite := by
    simpa [P] using ae_scalarAgeTrajectoryMeasureFrom_nonexplosive multiplier
      hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
        hhazardMeasurable Γ
  have hcutoff : ∀ᵐ path ∂P, ∃ n : ℕ,
      (path 0).2 = 0 ∧ StrictMono (fun k => (path k).2) ∧
        (path n).2 ≤ time ∧ time < (path (n + 1)).2 := by
    filter_upwards [hzero, hstrict, hfinite] with path hz hs hf
    obtain ⟨n, hlower, hupper⟩ :=
      exists_scalar_candidateInterval path time (by simpa [hz] using htime)
        (hf time)
    exact ⟨n, hz, hs, hlower, hupper⟩
  have hjumpTendsto : ∀ᵐ path ∂P,
      Tendsto (fun N => jumpSum N path) atTop (𝓝 (jumpLimit path)) := by
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    apply tendsto_atTop_of_eventually_const (i₀ := n)
    intro N hN
    rw [show jumpSum N path =
        ∑ j ∈ Finset.range N,
          scalarAgeStoppedJumpIncrement test time (path j) (path (j + 1)) by rfl]
    rw [sum_scalarAgeStoppedJumpIncrement_eq_cutoff test time path hz hs
      n N hlower hupper hN]
    have hdynkin := scalarAgeRealTime_pathwise_dynkin test test' htest htest'
      path hz hs n time hlower hupper
    dsimp [jumpLimit]
    linarith
  have hgeneratorTendsto : ∀ᵐ path ∂P,
      Tendsto (fun N => generatorSum N path) atTop
        (𝓝 (generatorLimit path)) := by
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    apply tendsto_atTop_of_eventually_const (i₀ := n + 1)
    intro N hN
    dsimp [generatorSum, generatorLimit]
    exact sum_scalarAgeStoppedGeneratorSegment_eq_integral_of_cutoff_le
      multiplier hazard test C H R time hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable htestMeasurable htestBound
          path hz hs n N hlower hupper hN
  have hjumpBound : ∀ᶠ N in atTop, ∀ᵐ path ∂P,
      ‖jumpSum N path‖ ≤ 2 * R + D * time := by
    filter_upwards with N
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    exact norm_sum_scalarAgeStoppedJumpIncrement_le test test' R D time
      htest htest' htestBound htest'Bound path hz hs n N htime hlower hupper
  have hgeneratorBound : ∀ᶠ N in atTop, ∀ᵐ path ∂P,
      ‖generatorSum N path‖ ≤ (2 * C * H * R) * time := by
    filter_upwards with N
    filter_upwards [hcutoff] with path hpath
    obtain ⟨n, hz, hs, hlower, hupper⟩ := hpath
    exact norm_sum_scalarAgeStoppedGeneratorSegment_le
      multiplier hazard test C H R time hC hH htime hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable htestMeasurable htestBound
          path hz hs n N hlower hupper
  have hjumpBoundIntegrable : Integrable
      (fun _path : ℕ → TimedState ℝ => 2 * R + D * time) P :=
    integrable_const _
  have hgeneratorBoundIntegrable : Integrable
      (fun _path : ℕ → TimedState ℝ => (2 * C * H * R) * time) P :=
    integrable_const _
  have hjumpIntegralTendsto : Tendsto
      (fun N => ∫ path, jumpSum N path ∂P) atTop
      (𝓝 (∫ path, jumpLimit path ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _path : ℕ → TimedState ℝ => 2 * R + D * time)
    · filter_upwards with N
      exact (hjumpSumMeasurable N).aestronglyMeasurable
    · exact hjumpBound
    · exact hjumpBoundIntegrable
    · exact hjumpTendsto
  have hgeneratorIntegralTendsto : Tendsto
      (fun N => ∫ path, generatorSum N path ∂P) atTop
      (𝓝 (∫ path, generatorLimit path ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _path : ℕ → TimedState ℝ => (2 * C * H * R) * time)
    · filter_upwards with N
      exact (hgeneratorSumMeasurable N).aestronglyMeasurable
    · exact hgeneratorBound
    · exact hgeneratorBoundIntegrable
    · exact hgeneratorTendsto
  have hintegralEq (N : ℕ) :
      (∫ path, jumpSum N path ∂P) = ∫ path, generatorSum N path ∂P := by
    simpa [jumpSum, generatorSum, P] using
      integral_sum_scalarAgeStoppedJump_eq_generatorSegment
        multiplier hazard test C H R time hC hH htime hmultiplier hhazard
          hmultiplierMeasurable hhazardMeasurable htestMeasurable htestBound Γ N
  have hsameSequence : (fun N => ∫ path, jumpSum N path ∂P) =
      fun N => ∫ path, generatorSum N path ∂P := funext hintegralEq
  rw [hsameSequence] at hjumpIntegralTendsto
  have hlimits := tendsto_nhds_unique hjumpIntegralTendsto
    hgeneratorIntegralTendsto
  simpa [P, jumpLimit, generatorLimit] using hlimits

/-- Standard expected Dynkin formula, with transport and reset-generator
contributions displayed separately. -/
theorem integral_scalarAgeRealTime_dynkin
    (multiplier hazard test test' : ℝ → ℝ) (C H R D time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test')
    (htestBound : ∀ age, ‖test age‖ ≤ R)
    (htest'Bound : ∀ age, ‖test' age‖ ≤ D)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    (∫ path, test (scalarAgeRealTime path time) - test (path 0).1
      ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) =
      (∫ path, (∫ s in (0 : ℝ)..time,
          test' (scalarAgeRealTime path s))
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) +
      ∫ path, (∫ s in (0 : ℝ)..time,
          scalarAgeRealTimeJumpGenerator multiplier hazard test path s)
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
          hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  let observable : (ℕ → TimedState ℝ) → ℝ := fun path =>
    test (scalarAgeRealTime path time) - test (path 0).1
  let transport : (ℕ → TimedState ℝ) → ℝ := fun path =>
    ∫ s in (0 : ℝ)..time, test' (scalarAgeRealTime path s)
  let resetDrift : (ℕ → TimedState ℝ) → ℝ := fun path =>
    ∫ s in (0 : ℝ)..time,
      scalarAgeRealTimeJumpGenerator multiplier hazard test path s
  letI : IsProbabilityMeasure P := inferInstance
  have htestContinuous : Continuous test := continuous_iff_continuousAt.mpr
    (fun age => (htest age).continuousAt)
  have htestMeasurable : Measurable test := htestContinuous.measurable
  have hobservableMeasurable : Measurable observable := by
    dsimp [observable]
    exact (htestMeasurable.comp (measurable_scalarAgeRealTime_fixed time)).sub
      (htestMeasurable.comp
        ((measurable_pi_apply 0 : Measurable
          (fun path : ℕ → TimedState ℝ => path 0)).fst))
  have htransportMeasurable : Measurable transport := by
    dsimp [transport]
    simpa using measurable_scalarAgeRealTime_intervalIntegral
      (fun state : TimedState ℝ => test' state.1)
      (htest'.measurable.comp measurable_fst) time htime
  have hresetMeasurable : Measurable resetDrift := by
    dsimp [resetDrift, scalarAgeRealTimeJumpGenerator]
    exact measurable_scalarAgeRealTime_intervalIntegral
      (scalarAgeJumpGenerator multiplier hazard test)
      (measurable_scalarAgeJumpGenerator multiplier hazard test
        hmultiplierMeasurable hhazardMeasurable htestMeasurable) time htime
  have hobservableIntegrable : Integrable observable P := by
    apply Integrable.of_bound hobservableMeasurable.aestronglyMeasurable (2 * R)
    exact ae_of_all _ fun path => (norm_sub_le _ _).trans
      (by simpa [two_mul] using add_le_add (htestBound _) (htestBound _))
  have htransportIntegrable : Integrable transport P := by
    apply Integrable.of_bound htransportMeasurable.aestronglyMeasurable (D * time)
    apply ae_of_all
    intro path
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := time) (C := D)
      (fun s _hs => htest'Bound (scalarAgeRealTime path s))
    rw [sub_zero, abs_of_nonneg htime] at hnorm
    exact hnorm
  have hresetIntegrable : Integrable resetDrift P := by
    apply Integrable.of_bound hresetMeasurable.aestronglyMeasurable
      ((2 * C * H * R) * time)
    apply ae_of_all
    intro path
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := time) (C := 2 * C * H * R)
      (fun s _hs => scalarAgeJumpGenerator_bound multiplier hazard test
        C H R hC hH hmultiplier hhazard htestBound
          (scalarAgeRealTime path s, s))
    rw [sub_zero, abs_of_nonneg htime] at hnorm
    exact hnorm
  have hresidual :=
    integral_scalarAgeRealTime_dynkin_residual_eq_jumpGenerator
      multiplier hazard test test' C H R D time hC hH htime hmultiplier
        hhazard hmultiplierMeasurable hhazardMeasurable htest htest'
          htestBound htest'Bound Γ
  change (∫ path, observable path ∂P) =
    (∫ path, transport path ∂P) + ∫ path, resetDrift path ∂P
  have hsub : (∫ path, observable path - transport path ∂P) =
      (∫ path, observable path ∂P) - ∫ path, transport path ∂P :=
    integral_sub hobservableIntegrable htransportIntegrable
  change (∫ path, observable path - transport path ∂P) =
    ∫ path, resetDrift path ∂P at hresidual
  rw [hsub] at hresidual
  linarith

/-- Exact Chapman--Kolmogorov formula for every candidate-state marginal of
the scalar process initialized from an arbitrary probability age law. -/
theorem scalarAgeTrajectoryMeasureFrom_map_eq_pow
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] (n : ℕ) :
    (scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH hmultiplier
      hhazard hmultiplierMeasurable hhazardMeasurable Γ).map
        (fun path => path n) =
      ((scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
        hhazard hmultiplierMeasurable hhazardMeasurable) ^ n) ∘ₘ
          Γ.map (fun age => (age, 0)) := by
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
    hhazard hmultiplierMeasurable hhazardMeasurable
  let initialTimed : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  letI : IsProbabilityMeasure initialTimed :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  simpa [scalarAgeTrajectoryMeasureFrom, K, initialTimed] using
    (FinitePDMP.homogeneousTrajectoryMeasureFrom_map_eq_pow
      K initialTimed n)

set_option maxHeartbeats 1600000 in
/-- Under the constructed scalar trajectory law, the finite-horizon
pathwise Dynkin identity holds almost surely at every fixed nonnegative
physical time.  Local finiteness chooses the (random) last candidate before
the horizon; no deterministic truncation of the candidate chain is assumed. -/
theorem ae_scalarAgeRealTime_pathwise_dynkin
    (multiplier hazard test test' : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test') (initialAge time : ℝ) (htime : 0 ≤ time) :
    ∀ᵐ path ∂scalarAgeTrajectoryMeasure multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable initialAge,
      ∃ n : ℕ,
        (path n).2 ≤ time ∧ time < (path (n + 1)).2 ∧
          test (scalarAgeRealTime path time) - test (path 0).1 =
            (∫ s in (0 : ℝ)..time, test' (scalarAgeRealTime path s)) +
              ∑ j ∈ Finset.range n,
                scalarAgeCandidateJumpChange test path j := by
  let P := scalarAgeTrajectoryMeasure multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable initialAge
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
    hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  have hzeroMap : P.map (fun path => path 0) = Measure.dirac (initialAge, 0) := by
    simpa [P, scalarAgeTrajectoryMeasure, K, timedTrajectoryMeasure,
      FinitePDMP.homogeneousTrajectoryMeasure] using
      (FinitePDMP.homogeneousTrajectoryMeasure_map_zero K (initialAge, 0))
  have hzeroSet : MeasurableSet {state : TimedState ℝ | state.2 = 0} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hzero : ∀ᵐ path ∂P, (path 0).2 = 0 := by
    change ∀ᵐ path ∂P, path 0 ∈ {state : TimedState ℝ | state.2 = 0}
    apply (ae_map_iff (μ := P)
      ((measurable_pi_apply 0 : Measurable
        (fun path : ℕ → TimedState ℝ => path 0)).aemeasurable) hzeroSet).1
    rw [hzeroMap]
    simp
  have hstrict : ∀ᵐ path ∂P, StrictMono (fun n => (path n).2) := by
    simpa [P, scalarAgeTrajectoryMeasure] using
      (ae_timedTrajectoryMeasure_time_strictMono
        (scalarAgeEventRate multiplier hazard) scalarAgeReset scalarAgeFlow
        (scalarAgeDominatingRate C H)
        (scalarAgeDominatingRate_pos C H hC hH)
        (scalarAgeEventRate_nonneg multiplier hazard
          (fun t => (hmultiplier t).1) (fun age => (hhazard age).1))
        (scalarAgeEventRate_total_le multiplier hazard C H hC hH
          hmultiplier hhazard)
        (measurable_scalarAgeEventRate multiplier hazard
          hmultiplierMeasurable hhazardMeasurable)
        measurable_scalarAgeApplyMark measurable_scalarAgeFlow (initialAge, 0))
  have hfinite : ∀ᵐ path ∂P,
      ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite := by
    simpa [P] using ae_scalarAgeTrajectoryMeasure_nonexplosive multiplier
      hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
        hhazardMeasurable initialAge
  filter_upwards [hzero, hstrict, hfinite] with path hz hs hf
  obtain ⟨n, hlower, hupper⟩ :=
    exists_scalar_candidateInterval path time (by simpa [hz] using htime) (hf time)
  refine ⟨n, hlower, hupper, ?_⟩
  exact scalarAgeRealTime_pathwise_dynkin test test' htest htest' path hz hs
    n time hlower hupper

set_option maxHeartbeats 1600000 in
/-- The same almost-sure physical-time Dynkin decomposition for the process
initialized from a complete probability distribution of ages.  In
particular, this applies to the density-valued initial data used by the
nonlinear age-PDE construction. -/
theorem ae_scalarAgeRealTime_pathwise_dynkin_from
    (multiplier hazard test test' : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test')
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ]
    (time : ℝ) (htime : 0 ≤ time) :
    ∀ᵐ path ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ,
      ∃ n : ℕ,
        (path n).2 ≤ time ∧ time < (path (n + 1)).2 ∧
          test (scalarAgeRealTime path time) - test (path 0).1 =
            (∫ s in (0 : ℝ)..time, test' (scalarAgeRealTime path s)) +
              ∑ j ∈ Finset.range n,
                scalarAgeCandidateJumpChange test path j := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
    hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  let initialTimed : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  have hzeroMap : P.map (fun path => path 0) = initialTimed := by
    simpa [P, scalarAgeTrajectoryMeasureFrom, K, initialTimed] using
      (FinitePDMP.homogeneousTrajectoryMeasureFrom_map_zero K initialTimed)
  have hzeroSet : MeasurableSet {state : TimedState ℝ | state.2 = 0} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hzero : ∀ᵐ path ∂P, (path 0).2 = 0 := by
    change ∀ᵐ path ∂P, path 0 ∈ {state : TimedState ℝ | state.2 = 0}
    apply (ae_map_iff (μ := P)
      ((measurable_pi_apply 0 : Measurable
        (fun path : ℕ → TimedState ℝ => path 0)).aemeasurable) hzeroSet).1
    rw [hzeroMap]
    apply (ae_map_iff (μ := Γ) (by fun_prop) hzeroSet).2
    exact Filter.Eventually.of_forall fun _age => rfl
  have hstrict : ∀ᵐ path ∂P, StrictMono (fun n => (path n).2) := by
    simpa [P] using ae_scalarAgeTrajectoryMeasureFrom_time_strictMono
      multiplier hazard C H hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable Γ
  have hfinite : ∀ᵐ path ∂P,
      ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite := by
    simpa [P] using ae_scalarAgeTrajectoryMeasureFrom_nonexplosive multiplier
      hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
        hhazardMeasurable Γ
  filter_upwards [hzero, hstrict, hfinite] with path hz hs hf
  obtain ⟨n, hlower, hupper⟩ :=
    exists_scalar_candidateInterval path time (by simpa [hz] using htime) (hf time)
  refine ⟨n, hlower, hupper, ?_⟩
  exact scalarAgeRealTime_pathwise_dynkin test test' htest htest' path hz hs
    n time hlower hupper

end

end Renewal.AgePDE
