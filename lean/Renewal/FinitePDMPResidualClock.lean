import Renewal.ExponentialMemoryless
import Renewal.FinitePDMPClock

/-!
# Residual clocks inside a finite-PDMP candidate interval

This file transports exponential memorylessness through the measurable gap
observable of an arbitrary Markov candidate kernel.  It is the deterministic
physical-time ingredient in the real stopping-time restart theorem.
-/

open Set MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

/-- Conditioning on the preimage of a measurable event commutes with
pushforward. -/
theorem cond_map_preimage
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (mu : Measure S) (observable : S → T) (hobservable : Measurable observable)
    (event : Set T) (hevent : MeasurableSet event) :
    (ProbabilityTheory.cond mu (observable ⁻¹' event)).map observable =
      ProbabilityTheory.cond (mu.map observable) event := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul, ← Measure.restrict_map hobservable hevent,
    Measure.map_apply hobservable hevent]

/-- If the gap observable of a candidate transition has an exponential law,
then, conditionally on having survived `s` units into the interval, its
remaining gap has the original exponential upper tail. -/
theorem candidateKernel_conditional_residual_gap
    {S : Type*} [MeasurableSpace S]
    (K : Kernel S S) (state : S) (gap : S → ℝ)
    (hgapMeasurable : Measurable gap) (rate s t : ℝ)
    (hrate : 0 < rate) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hgapLaw : (K state).map gap = expMeasure rate) :
    (K state).real {next | s < gap next ∧ t < gap next - s} /
        (K state).real {next | s < gap next} =
      (expMeasure rate).real (Set.Ioi t) := by
  have hresidualSet : MeasurableSet
      {clock : ℝ | s < clock ∧ t < clock - s} := by
    exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const (measurable_id.sub measurable_const))
  have hsurvivalSet : MeasurableSet (Set.Ioi s) := measurableSet_Ioi
  have hnum :
      (K state).real {next | s < gap next ∧ t < gap next - s} =
        (expMeasure rate).real
          {clock : ℝ | s < clock ∧ t < clock - s} := by
    rw [← hgapLaw, map_measureReal_apply hgapMeasurable hresidualSet]
    rfl
  have hden :
      (K state).real {next | s < gap next} =
        (expMeasure rate).real (Set.Ioi s) := by
    rw [← hgapLaw, map_measureReal_apply hgapMeasurable hsurvivalSet]
    rfl
  rw [hnum, hden]
  exact Renewal.ExponentialMemoryless.expMeasure_memoryless
    rate s t hrate hs ht

/-- Measure-valued candidate-clock restart law.  After conditioning a
candidate transition to have survived `s` time units, the complete residual
gap observable again has the original exponential distribution. -/
theorem candidateKernel_residual_gap_map
    {S : Type*} [MeasurableSpace S]
    (K : Kernel S S) (state : S) (gap : S → ℝ)
    (hgapMeasurable : Measurable gap) (rate s : ℝ)
    (hrate : 0 < rate) (hs : 0 ≤ s)
    (hgapLaw : (K state).map gap = expMeasure rate) :
    (ProbabilityTheory.cond (K state) (gap ⁻¹' Set.Ioi s)).map
        (fun next => gap next - s) =
      expMeasure rate := by
  calc
    (ProbabilityTheory.cond (K state) (gap ⁻¹' Set.Ioi s)).map
        (fun next => gap next - s) =
      ((ProbabilityTheory.cond (K state) (gap ⁻¹' Set.Ioi s)).map gap).map
        (fun clock => clock - s) := by
          rw [Measure.map_map]
          · rfl
          · fun_prop
          · exact hgapMeasurable
    _ = (ProbabilityTheory.cond ((K state).map gap) (Set.Ioi s)).map
        (fun clock => clock - s) := by
          rw [cond_map_preimage (K state) gap hgapMeasurable
            (Set.Ioi s) measurableSet_Ioi]
    _ = (ProbabilityTheory.cond (expMeasure rate) (Set.Ioi s)).map
        (fun clock => clock - s) := by rw [hgapLaw]
    _ = expMeasure rate :=
      Renewal.ExponentialMemoryless.expMeasure_cond_map_sub_eq
        rate s hrate hs

end

end Renewal.FinitePDMP
