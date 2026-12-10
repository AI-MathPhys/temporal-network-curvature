import Renewal.FinitePDMPResidualClock
import Renewal.GeneralFinitePDMP

/-!
# Restarting a bounded candidate step inside its exponential-flow segment

Exponential memorylessness is lifted from the scalar gap to the complete
timed physical state.  Binding the same state-dependent mark/reset kernel then
gives an exact candidate-step restart identity.
-/

open Set MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

/-- Conditioning commutes with a Markov bind when a measurable observable is
preserved exactly by the bound kernel. -/
theorem cond_bind_eq_bind_cond_of_kernel_map_eq_dirac
    {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace U]
    (mu : Measure S) [SFinite mu] (K : Kernel S T) [IsMarkovKernel K]
    (output : T → U) (input : S → U)
    (houtput : Measurable output) (hinput : Measurable input)
    (hmap : ∀ state, (K state).map output = Measure.dirac (input state))
    (event : Set U) (hevent : MeasurableSet event) :
    ProbabilityTheory.cond (mu.bind K) (output ⁻¹' event) =
      (ProbabilityTheory.cond mu (input ⁻¹' event)).bind K := by
  let sourceEvent : Set S := input ⁻¹' event
  let targetEvent : Set T := output ⁻¹' event
  have hsource : MeasurableSet sourceEvent := hevent.preimage hinput
  have htarget : MeasurableSet targetEvent := hevent.preimage houtput
  have hkernelEvent (state : S) :
      K state targetEvent = sourceEvent.indicator 1 state := by
    calc
      K state targetEvent = ((K state).map output) event :=
        (Measure.map_apply houtput hevent).symm
      _ = (Measure.dirac (input state)) event := by rw [hmap state]
      _ = sourceEvent.indicator 1 state := by
        rw [Measure.dirac_apply' _ hevent]
        rfl
  have hmass : (mu.bind K) targetEvent = mu sourceEvent := by
    calc
      (mu.bind K) targetEvent = ((mu.bind K).map output) event :=
        (Measure.map_apply houtput hevent).symm
      _ = (mu.map input) event := by
        rw [map_bind_eq_map_of_kernel_map_eq_dirac mu K output input
          houtput hinput hmap]
      _ = mu sourceEvent := Measure.map_apply hinput hevent
  have hrestrict :
      (mu.bind K).restrict targetEvent = (mu.restrict sourceEvent).bind K := by
    ext test htest
    rw [Measure.restrict_apply htest]
    rw [Measure.bind_apply (htest.inter htarget) (Kernel.aemeasurable K)]
    rw [Measure.bind_apply htest (Kernel.aemeasurable K)]
    rw [← lintegral_indicator hsource]
    apply lintegral_congr
    intro state
    by_cases hstate : state ∈ sourceEvent
    · rw [Set.indicator_of_mem hstate]
      have hfull : K state targetEvent = K state Set.univ := by
        rw [hkernelEvent state, measure_univ]
        simp [hstate]
      have hinter := Measure.measure_inter_eq_of_measure_eq
        (μ := K state) htest hfull (Set.subset_univ targetEvent)
          (measure_ne_top _ _)
      simpa [Set.inter_comm] using hinter
    · have hindicator :
          sourceEvent.indicator (fun state => K state test) state = 0 := by
        simp [hstate]
      rw [hindicator]
      apply measure_mono_null Set.inter_subset_right
      rw [hkernelEvent state]
      simp [hstate]
  unfold ProbabilityTheory.cond
  rw [Measure.bind_smul, hmass, hrestrict]

end

end Renewal.FinitePDMP

namespace Renewal.GeneralFinitePDMP

noncomputable section

variable {Mark A : Type*} [Fintype Mark] [MeasurableSpace A]
  [MeasurableSingletonClass A]
  [MeasurableSpace (Option Mark)] [MeasurableSingletonClass (Option Mark)]

/-- Semigroup property needed to restart a deterministic physical flow. -/
def IsFlowSemigroup (flow : A → ℝ → A) : Prop :=
  ∀ state s u, flow (flow state s) u = flow state (s + u)

/-- Restarting the complete timed exponential-flow law after survival for
`s` units gives the original flow law from the deterministically flowed
state. -/
theorem cond_exponentialTimedFlowKernel_eq_restart
    (flow : A → ℝ → A) (Lambda : ℝ) (hLambda : 0 < Lambda)
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (hsemigroup : IsFlowSemigroup flow)
    (state : TimedState A) (s : ℝ) (hs : 0 ≤ s) :
    ProbabilityTheory.cond
        (exponentialFlowKernel (timedFlow flow) Lambda
          (measurable_timedFlow flow hflow) state)
        {flowed | state.2 + s < flowed.2} =
      exponentialFlowKernel (timedFlow flow) Lambda
        (measurable_timedFlow flow hflow) (timedFlow flow state s) := by
  let advance : ℝ → TimedState A := fun gap => timedFlow flow state gap
  have hadvance : Measurable advance :=
    (measurable_timedFlow flow hflow).comp (measurable_const.prodMk measurable_id)
  have hevent : MeasurableSet {flowed : TimedState A | state.2 + s < flowed.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hpreimage :
      advance ⁻¹' {flowed : TimedState A | state.2 + s < flowed.2} =
        Set.Ioi s := by
    ext gap
    simp [advance, timedFlow]
  have hcompose :
      (fun residual => advance (s + residual)) ∘ (fun gap : ℝ => gap - s) =
        advance := by
    funext gap
    simp
  have hrestart :
      (fun residual => advance (s + residual)) =
        timedFlow flow (timedFlow flow state s) := by
    funext residual
    apply Prod.ext
    · exact (hsemigroup state.1 s residual).symm
    · simp [advance, timedFlow, add_assoc]
  rw [exponentialFlowKernel_apply_eq_map (timedFlow flow) Lambda hLambda
    (measurable_timedFlow flow hflow) state]
  rw [← Renewal.FinitePDMP.cond_map_preimage
    (expMeasure Lambda) advance hadvance
    {flowed : TimedState A | state.2 + s < flowed.2} hevent]
  rw [hpreimage]
  calc
    (ProbabilityTheory.cond (expMeasure Lambda) (Set.Ioi s)).map advance =
        ((ProbabilityTheory.cond (expMeasure Lambda) (Set.Ioi s)).map
          (fun gap => gap - s)).map
            (fun residual => advance (s + residual)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop), hcompose]
    _ = (expMeasure Lambda).map (fun residual => advance (s + residual)) := by
      rw [Renewal.ExponentialMemoryless.expMeasure_cond_map_sub_eq
        Lambda s hLambda hs]
    _ = (expMeasure Lambda).map
        (timedFlow flow (timedFlow flow state s)) := by
      rw [hrestart]
    _ = exponentialFlowKernel (timedFlow flow) Lambda
        (measurable_timedFlow flow hflow) (timedFlow flow state s) := by
      rw [exponentialFlowKernel_apply_eq_map (timedFlow flow) Lambda hLambda
        (measurable_timedFlow flow hflow) (timedFlow flow state s)]

/-- After conditioning the deterministic-flow stage to survive `s`, applying
the usual state-dependent mark/reset kernel is exactly one complete candidate
step restarted from the flowed state at time `s`. -/
theorem bind_cond_exponentialTimedFlowKernel_reset_eq_restart
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Lambda : ℝ) (hLambda : 0 < Lambda)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Lambda)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (hsemigroup : IsFlowSemigroup flow)
    (state : TimedState A) (s : ℝ) (hs : 0 ≤ s) :
    (ProbabilityTheory.cond
        (exponentialFlowKernel (timedFlow flow) Lambda
          (measurable_timedFlow flow hflow) state)
        {flowed | state.2 + s < flowed.2}).bind
          (resetKernel rate (timedReset reset) Lambda hLambda hrate hbound
            hrateMeasurable (measurable_timedApplyMark reset happly)) =
      timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
        hrateMeasurable happly hflow (timedFlow flow state s) := by
  rw [cond_exponentialTimedFlowKernel_eq_restart flow Lambda hLambda hflow
    hsemigroup state s hs]
  rfl

/-- The full post-reset candidate law has the exact deterministic-time
restart property.  This is the complete one-step strong-Markov identity
inside a candidate interval. -/
theorem cond_timedCandidateKernel_eq_restart
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Lambda : ℝ) (hLambda : 0 < Lambda)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Lambda)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (hsemigroup : IsFlowSemigroup flow)
    (state : TimedState A) (s : ℝ) (hs : 0 ≤ s) :
    ProbabilityTheory.cond
        (timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
          hrateMeasurable happly hflow state)
        {next | state.2 + s < next.2} =
      timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
        hrateMeasurable happly hflow (timedFlow flow state s) := by
  let flowK := exponentialFlowKernel (timedFlow flow) Lambda
    (measurable_timedFlow flow hflow)
  let resetK := resetKernel rate (timedReset reset) Lambda hLambda hrate hbound
    hrateMeasurable (measurable_timedApplyMark reset happly)
  letI : IsMarkovKernel flowK := exponentialFlowKernel_isMarkov
    (timedFlow flow) Lambda hLambda (measurable_timedFlow flow hflow)
  letI : IsMarkovKernel resetK := resetKernel_isMarkov rate
    (timedReset reset) Lambda hLambda hrate hbound hrateMeasurable
    (measurable_timedApplyMark reset happly)
  change ProbabilityTheory.cond ((flowK state).bind resetK)
      (Prod.snd ⁻¹' Set.Ioi (state.2 + s)) = _
  calc
    ProbabilityTheory.cond ((flowK state).bind resetK)
        (Prod.snd ⁻¹' Set.Ioi (state.2 + s)) =
      (ProbabilityTheory.cond (flowK state)
        (Prod.snd ⁻¹' Set.Ioi (state.2 + s))).bind resetK := by
          exact Renewal.FinitePDMP.cond_bind_eq_bind_cond_of_kernel_map_eq_dirac
            (flowK state) resetK Prod.snd Prod.snd measurable_snd measurable_snd
            (timedResetKernel_time_map rate reset Lambda hLambda hrate hbound
              hrateMeasurable happly)
            (Set.Ioi (state.2 + s)) measurableSet_Ioi
    _ = timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
        hrateMeasurable happly hflow (timedFlow flow state s) :=
      bind_cond_exponentialTimedFlowKernel_reset_eq_restart rate reset flow
        Lambda hLambda hrate hbound hrateMeasurable happly hflow hsemigroup
        state s hs

/-- Physical-time form of the complete candidate restart identity: if the
current candidate state has timestamp at most `time`, conditioning its next
candidate to lie after `time` restarts the candidate kernel from the state
flowed up to `time`. -/
theorem cond_timedCandidateKernel_after_time_eq_restart
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Lambda : ℝ) (hLambda : 0 < Lambda)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Lambda)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (hsemigroup : IsFlowSemigroup flow)
    (state : TimedState A) (time : ℝ) (htime : state.2 ≤ time) :
    ProbabilityTheory.cond
        (timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
          hrateMeasurable happly hflow state)
        {next | time < next.2} =
      timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
        hrateMeasurable happly hflow
        (timedFlow flow state (time - state.2)) := by
  have hs : 0 ≤ time - state.2 := sub_nonneg.mpr htime
  have hsum : state.2 + (time - state.2) = time := by ring
  simpa only [hsum] using
    cond_timedCandidateKernel_eq_restart rate reset flow Lambda hLambda hrate
      hbound hrateMeasurable happly hflow hsemigroup state
      (time - state.2) hs

/-- The physical-time restart identity remains exact after binding any
state-dependent continuation law.  In particular the continuation can be the
complete Ionescu--Tulcea future trajectory kernel. -/
theorem bind_cond_timedCandidateKernel_after_time_eq_restart
    {Future : Type*} [MeasurableSpace Future]
    (rate : TimedState A → Mark → ℝ) (reset : Mark → A → A)
    (flow : A → ℝ → A) (Lambda : ℝ) (hLambda : 0 < Lambda)
    (hrate : ∀ state mark, 0 ≤ rate state mark)
    (hbound : ∀ state, totalMarkRate rate state ≤ Lambda)
    (hrateMeasurable : ∀ mark, Measurable (fun state => rate state mark))
    (happly : Measurable (fun pair : A × Option Mark =>
      applyMark reset pair.2 pair.1))
    (hflow : Measurable (fun pair : A × ℝ => flow pair.1 pair.2))
    (hsemigroup : IsFlowSemigroup flow)
    (state : TimedState A) (time : ℝ) (htime : state.2 ≤ time)
    (future : TimedState A → Measure Future) :
    (ProbabilityTheory.cond
        (timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
          hrateMeasurable happly hflow state)
        {next | time < next.2}).bind future =
      (timedCandidateKernel rate reset flow Lambda hLambda hrate hbound
        hrateMeasurable happly hflow
        (timedFlow flow state (time - state.2))).bind future := by
  rw [cond_timedCandidateKernel_after_time_eq_restart rate reset flow Lambda
    hLambda hrate hbound hrateMeasurable happly hflow hsemigroup state time
    htime]

end

end Renewal.GeneralFinitePDMP
