import Renewal.AgePDEBackwardDominating
import Renewal.AgePDEGlobalContraction
import Renewal.AgePDEContinuation

/-!
# Coordinate semantics of the common/excess age coupling

This file begins the remaining bridge from the constructed two-age coupling
to the scalar nonlinear age process.  The common/excess reset kernel has the
correct scalar reset kernel in each coordinate, even though its third mark is
an idle event for that coordinate.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.AgePDE

open GeneralFinitePDMP

noncomputable section

local instance : MeasurableSpace (Option AgeCouplingMark) := ⊤
local instance : MeasurableSpace (Option AgeEventMark) := ⊤

/-- First age and the unchanged physical timestamp. -/
def firstTimedAgeCoordinate :
    TimedState (ℝ × ℝ) → TimedState ℝ :=
  fun state => (state.1.1, state.2)

/-- Second age and the unchanged physical timestamp. -/
def secondTimedAgeCoordinate :
    TimedState (ℝ × ℝ) → TimedState ℝ :=
  fun state => (state.1.2, state.2)

theorem measurable_firstTimedAgeCoordinate :
    Measurable firstTimedAgeCoordinate :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

theorem measurable_secondTimedAgeCoordinate :
    Measurable secondTimedAgeCoordinate :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

theorem continuous_firstTimedAgeCoordinate :
    Continuous firstTimedAgeCoordinate :=
  (continuous_fst.comp continuous_fst).prodMk continuous_snd

theorem continuous_secondTimedAgeCoordinate :
    Continuous secondTimedAgeCoordinate :=
  (continuous_snd.comp continuous_fst).prodMk continuous_snd

/-- Either scalar reset rate is bounded by the common dominating clock. -/
theorem scalarAgeEventRate_total_le_ageCouplingDominatingRate
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H) :
    ∀ state,
      totalMarkRate (scalarAgeEventRate multiplier hazard) state ≤
        ageCouplingDominatingRate C H := by
  intro state
  have hprod : multiplier state.2 * hazard state.1 ≤ C * H :=
    mul_le_mul (hmultiplier state.2).2 (hhazard state.1).2
      (hhazard state.1).1 hC
  have hH : 0 ≤ H := (hhazard 0).1.trans (hhazard 0).2
  have hCH : 0 ≤ C * H := mul_nonneg hC hH
  unfold ageCouplingDominatingRate
  simpa [totalMarkRate, scalarAgeEventRate] using
    hprod.trans (by nlinarith)

/-- The first-coordinate common/excess mark expectation is exactly the
one-mark scalar reset expectation at the same dominating rate. -/
theorem ageCoupling_markStepExpectation_first
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (state : TimedState (ℝ × ℝ))
    (reward : TimedState ℝ → ℝ) :
    markStepExpectation (ageCouplingRate cμ cν hazard)
        (timedReset ageCouplingReset) (ageCouplingDominatingRate C H)
        state (reward ∘ firstTimedAgeCoordinate) =
      markStepExpectation (scalarAgeEventRate cμ hazard)
        (timedReset scalarAgeReset) (ageCouplingDominatingRate C H)
        (firstTimedAgeCoordinate state) reward := by
  unfold markStepExpectation totalMarkRate
  simp_rw [Fin.sum_univ_three]
  simp [firstTimedAgeCoordinate, timedReset,
    ageCouplingReset, scalarAgeReset, scalarAgeEventRate]
  rw [← ageCouplingRate_first_marginal cμ cν hazard state]
  ring

/-- The second-coordinate common/excess mark expectation is exactly the
one-mark scalar reset expectation at the same dominating rate. -/
theorem ageCoupling_markStepExpectation_second
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (state : TimedState (ℝ × ℝ))
    (reward : TimedState ℝ → ℝ) :
    markStepExpectation (ageCouplingRate cμ cν hazard)
        (timedReset ageCouplingReset) (ageCouplingDominatingRate C H)
        state (reward ∘ secondTimedAgeCoordinate) =
      markStepExpectation (scalarAgeEventRate cν hazard)
        (timedReset scalarAgeReset) (ageCouplingDominatingRate C H)
        (secondTimedAgeCoordinate state) reward := by
  unfold markStepExpectation totalMarkRate
  simp_rw [Fin.sum_univ_three]
  simp [secondTimedAgeCoordinate, timedReset,
    ageCouplingReset, scalarAgeReset, scalarAgeEventRate]
  rw [← ageCouplingRate_second_marginal cμ cν hazard state]
  ring

/-- Reset kernel of the common/excess coupling, isolated from its
exponential-flow step. -/
noncomputable def ageCouplingResetKernel
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) :
    Kernel (TimedState (ℝ × ℝ)) (TimedState (ℝ × ℝ)) :=
  resetKernel (ageCouplingRate cμ cν hazard)
    (timedReset ageCouplingReset) (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (ageCouplingRate_nonneg cμ cν hazard
      (fun t => (hcμBounds t).1) (fun t => (hcνBounds t).1)
      (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    (measurable_timedApplyMark ageCouplingReset
      measurable_ageCouplingApplyMark)

/-- Scalar reset kernel using the coupling's (larger) dominating clock. -/
noncomputable def scalarAgeResetKernelWithCouplingClock
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBounds : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplier : Continuous multiplier)
    (hhazard : Continuous hazard) :
    Kernel (TimedState ℝ) (TimedState ℝ) :=
  resetKernel (scalarAgeEventRate multiplier hazard)
    (timedReset scalarAgeReset) (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (scalarAgeEventRate_nonneg multiplier hazard
      (fun t => (hmultiplierBounds t).1)
      (fun a => (hhazardBounds a).1))
    (scalarAgeEventRate_total_le_ageCouplingDominatingRate multiplier
      hazard C H hC hmultiplierBounds hhazardBounds)
    (measurable_scalarAgeEventRate multiplier hazard
      hmultiplier.measurable hhazard.measurable)
    (measurable_timedApplyMark scalarAgeReset
      measurable_scalarAgeApplyMark)

/-- The first-coordinate pushforward of the coupled reset kernel is exactly
the scalar reset kernel with multiplier `cμ`. -/
theorem ageCouplingResetKernel_map_first
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (state : TimedState (ℝ × ℝ)) :
    (ageCouplingResetKernel cμ cν hazard C H hC hH hcμBounds hcνBounds
      hhazardBounds hcμ hcν hhazard state).map firstTimedAgeCoordinate =
      scalarAgeResetKernelWithCouplingClock cμ hazard C H hC hH
        hcμBounds hhazardBounds hcμ hhazard (firstTimedAgeCoordinate state) := by
  let K := ageCouplingResetKernel cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard
  let L := scalarAgeResetKernelWithCouplingClock cμ hazard C H hC hH
    hcμBounds hhazardBounds hcμ hhazard
  letI : IsMarkovKernel K := by
    dsimp [K, ageCouplingResetKernel]
    exact resetKernel_isMarkov _ _ _ _ _ _ _ _
  letI : IsMarkovKernel L := by
    dsimp [L, scalarAgeResetKernelWithCouplingClock]
    exact resetKernel_isMarkov _ _ _ _ _ _ _ _
  change (K state).map firstTimedAgeCoordinate =
    L (firstTimedAgeCoordinate state)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro reward
  have hmap :
      (∫ y, (reward : TimedState ℝ → ℝ) y
          ∂(K state).map firstTimedAgeCoordinate) =
        ∫ x, reward (firstTimedAgeCoordinate x) ∂K state :=
    integral_map measurable_firstTimedAgeCoordinate.aemeasurable
      reward.continuous.aestronglyMeasurable
  rw [hmap]
  dsimp [K, L, ageCouplingResetKernel,
    scalarAgeResetKernelWithCouplingClock]
  rw [integral_resetKernel_eq_markStepExpectation,
    integral_resetKernel_eq_markStepExpectation]
  exact ageCoupling_markStepExpectation_first cμ cν hazard C H state reward
  · exact reward.continuous.measurable
  · exact reward.continuous.measurable.comp
      measurable_firstTimedAgeCoordinate

/-- The second-coordinate pushforward of the coupled reset kernel is exactly
the scalar reset kernel with multiplier `cν`. -/
theorem ageCouplingResetKernel_map_second
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (state : TimedState (ℝ × ℝ)) :
    (ageCouplingResetKernel cμ cν hazard C H hC hH hcμBounds hcνBounds
      hhazardBounds hcμ hcν hhazard state).map secondTimedAgeCoordinate =
      scalarAgeResetKernelWithCouplingClock cν hazard C H hC hH
        hcνBounds hhazardBounds hcν hhazard
          (secondTimedAgeCoordinate state) := by
  let K := ageCouplingResetKernel cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard
  let L := scalarAgeResetKernelWithCouplingClock cν hazard C H hC hH
    hcνBounds hhazardBounds hcν hhazard
  letI : IsMarkovKernel K := by
    dsimp [K, ageCouplingResetKernel]
    exact resetKernel_isMarkov _ _ _ _ _ _ _ _
  letI : IsMarkovKernel L := by
    dsimp [L, scalarAgeResetKernelWithCouplingClock]
    exact resetKernel_isMarkov _ _ _ _ _ _ _ _
  change (K state).map secondTimedAgeCoordinate =
    L (secondTimedAgeCoordinate state)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro reward
  have hmap :
      (∫ y, (reward : TimedState ℝ → ℝ) y
          ∂(K state).map secondTimedAgeCoordinate) =
        ∫ x, reward (secondTimedAgeCoordinate x) ∂K state :=
    integral_map measurable_secondTimedAgeCoordinate.aemeasurable
      reward.continuous.aestronglyMeasurable
  rw [hmap]
  dsimp [K, L, ageCouplingResetKernel,
    scalarAgeResetKernelWithCouplingClock]
  rw [integral_resetKernel_eq_markStepExpectation,
    integral_resetKernel_eq_markStepExpectation]
  exact ageCoupling_markStepExpectation_second cμ cν hazard C H state reward
  · exact reward.continuous.measurable
  · exact reward.continuous.measurable.comp
      measurable_secondTimedAgeCoordinate

/-- Mapping a kernel bind through an intertwining map commutes with binding
the mapped input measure against the quotient kernel. -/
theorem map_bind_eq_bind_map_of_kernel_map_eq
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ]
    (K : Kernel X X) [IsMarkovKernel K]
    (L : Kernel Y Y) [IsMarkovKernel L]
    (f : X → Y) (hf : Measurable f)
    (hmap : ∀ x, (K x).map f = L (f x)) :
    (μ.bind K).map f = (μ.map f).bind L := by
  ext s hs
  rw [Measure.map_apply hf hs,
    Measure.bind_apply (hs.preimage hf) (Kernel.aemeasurable K),
    Measure.bind_apply hs (Kernel.aemeasurable L),
    lintegral_map (Kernel.measurable_coe L hs) hf]
  apply lintegral_congr
  intro x
  have heval := congrArg (fun measure : Measure Y => measure s) (hmap x)
  change (Measure.map f (K x)) s = (L (f x)) s at heval
  rw [Measure.map_apply hf hs] at heval
  exact heval

/-- Mapping both coordinates of a one-step joint law through an
intertwining map gives the corresponding quotient one-step joint law. -/
theorem compProd_map_prod_of_intertwining
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (μY : Measure Y) [IsProbabilityMeasure μY]
    (K : Kernel X X) [IsMarkovKernel K]
    (L : Kernel Y Y) [IsMarkovKernel L]
    (f : X → Y) (hf : Measurable f)
    (hμ : μX.map f = μY)
    (hK : ∀ x, (K x).map f = L (f x)) :
    (μX ⊗ₘ K).map (Prod.map f f) = μY ⊗ₘ L := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply (hf.prodMap hf) (hs.prod ht)]
  change (μX ⊗ₘ K) ((f ⁻¹' s) ×ˢ (f ⁻¹' t)) =
    (μY ⊗ₘ L) (s ×ˢ t)
  rw [Measure.compProd_apply_prod (hs.preimage hf) (ht.preimage hf),
    Measure.compProd_apply_prod hs ht, ← hμ,
    setLIntegral_map hs (Kernel.measurable_coe L ht) hf]
  apply setLIntegral_congr_fun (hs.preimage hf)
  intro x _
  have heval := congrArg (fun measure : Measure Y => measure t) (hK x)
  dsimp only at heval
  rw [Measure.map_apply hf ht] at heval
  exact heval

/-- Two-map form of `compProd_map_prod_of_intertwining`, allowing the
history coordinate and the newly sampled coordinate to have different
types. -/
theorem compProd_map_prod_of_two_intertwinings
    {A B X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μA : Measure A) [IsProbabilityMeasure μA]
    (μB : Measure B) [IsProbabilityMeasure μB]
    (K : Kernel A X) [IsMarkovKernel K]
    (L : Kernel B Y) [IsMarkovKernel L]
    (f : A → B) (g : X → Y)
    (hf : Measurable f) (hg : Measurable g)
    (hμ : μA.map f = μB)
    (hK : ∀ a, (K a).map g = L (f a)) :
    (μA ⊗ₘ K).map (Prod.map f g) = μB ⊗ₘ L := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply (hf.prodMap hg) (hs.prod ht)]
  change (μA ⊗ₘ K) ((f ⁻¹' s) ×ˢ (g ⁻¹' t)) =
    (μB ⊗ₘ L) (s ×ˢ t)
  rw [Measure.compProd_apply_prod (hs.preimage hf) (ht.preimage hg),
    Measure.compProd_apply_prod hs ht, ← hμ,
    setLIntegral_map hs (Kernel.measurable_coe L ht) hf]
  apply setLIntegral_congr_fun (hs.preimage hf)
  intro a _
  have heval := congrArg (fun measure : Measure Y => measure t) (hK a)
  dsimp only at heval
  rw [Measure.map_apply hg ht] at heval
  exact heval

/-- The exponential age-flow step intertwines with the first coordinate. -/
theorem exponentialAgeCouplingFlowKernel_map_first
    (C H : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (state : TimedState (ℝ × ℝ)) :
    (exponentialFlowKernel (timedFlow ageCouplingFlow)
        (ageCouplingDominatingRate C H)
        (measurable_timedFlow ageCouplingFlow
          measurable_ageCouplingFlow) state).map firstTimedAgeCoordinate =
      exponentialFlowKernel (timedFlow scalarAgeFlow)
        (ageCouplingDominatingRate C H)
        (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow)
        (firstTimedAgeCoordinate state) := by
  let Λ := ageCouplingDominatingRate C H
  have hΛ : 0 < Λ := ageCouplingDominatingRate_pos C H hC hH
  have hcoupledFlow :
      Measurable (timedFlow ageCouplingFlow state) :=
    (measurable_timedFlow ageCouplingFlow
      measurable_ageCouplingFlow).comp
        (measurable_const.prodMk measurable_id)
  rw [exponentialFlowKernel_apply_eq_map
      (timedFlow ageCouplingFlow) Λ hΛ
      (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow),
    Measure.map_map measurable_firstTimedAgeCoordinate
      hcoupledFlow,
    exponentialFlowKernel_apply_eq_map
      (timedFlow scalarAgeFlow) Λ hΛ
      (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow)]
  congr 1

/-- The exponential age-flow step intertwines with the second coordinate. -/
theorem exponentialAgeCouplingFlowKernel_map_second
    (C H : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (state : TimedState (ℝ × ℝ)) :
    (exponentialFlowKernel (timedFlow ageCouplingFlow)
        (ageCouplingDominatingRate C H)
        (measurable_timedFlow ageCouplingFlow
          measurable_ageCouplingFlow) state).map secondTimedAgeCoordinate =
      exponentialFlowKernel (timedFlow scalarAgeFlow)
        (ageCouplingDominatingRate C H)
        (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow)
        (secondTimedAgeCoordinate state) := by
  let Λ := ageCouplingDominatingRate C H
  have hΛ : 0 < Λ := ageCouplingDominatingRate_pos C H hC hH
  have hcoupledFlow :
      Measurable (timedFlow ageCouplingFlow state) :=
    (measurable_timedFlow ageCouplingFlow
      measurable_ageCouplingFlow).comp
        (measurable_const.prodMk measurable_id)
  rw [exponentialFlowKernel_apply_eq_map
      (timedFlow ageCouplingFlow) Λ hΛ
      (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow),
    Measure.map_map measurable_secondTimedAgeCoordinate
      hcoupledFlow,
    exponentialFlowKernel_apply_eq_map
      (timedFlow scalarAgeFlow) Λ hΛ
      (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow)]
  congr 1

/-- Scalar timed candidate kernel driven by the coupling's common clock. -/
noncomputable def scalarAgeCandidateKernelWithCouplingClock
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBounds : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplier : Continuous multiplier)
    (hhazard : Continuous hazard) :
    Kernel (TimedState ℝ) (TimedState ℝ) :=
  timedCandidateKernel (scalarAgeEventRate multiplier hazard) scalarAgeReset
    scalarAgeFlow (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (scalarAgeEventRate_nonneg multiplier hazard
      (fun t => (hmultiplierBounds t).1)
      (fun a => (hhazardBounds a).1))
    (scalarAgeEventRate_total_le_ageCouplingDominatingRate multiplier hazard
      C H hC hmultiplierBounds hhazardBounds)
    (measurable_scalarAgeEventRate multiplier hazard
      hmultiplier.measurable hhazard.measurable)
    measurable_scalarAgeApplyMark measurable_scalarAgeFlow

/-- Coupled timed candidate kernel under the common dominating clock. -/
noncomputable def ageCouplingCandidateKernel
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) :
    Kernel (TimedState (ℝ × ℝ)) (TimedState (ℝ × ℝ)) :=
  timedCandidateKernel (ageCouplingRate cμ cν hazard) ageCouplingReset
    ageCouplingFlow (ageCouplingDominatingRate C H)
    (ageCouplingDominatingRate_pos C H hC hH)
    (ageCouplingRate_nonneg cμ cν hazard
      (fun t => (hcμBounds t).1) (fun t => (hcνBounds t).1)
      (fun a => (hhazardBounds a).1))
    (totalAgeCouplingRate_le cμ cν hazard C H hC hcμBounds hcνBounds
      hhazardBounds)
    (measurable_ageCouplingRate cμ cν hazard hcμ hcν hhazard)
    measurable_ageCouplingApplyMark measurable_ageCouplingFlow

/-- One complete coupled candidate step has the correct first-coordinate
scalar candidate law. -/
theorem ageCouplingCandidateKernel_map_first
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (state : TimedState (ℝ × ℝ)) :
    (ageCouplingCandidateKernel cμ cν hazard C H hC hH hcμBounds
      hcνBounds hhazardBounds hcμ hcν hhazard state).map
        firstTimedAgeCoordinate =
      scalarAgeCandidateKernelWithCouplingClock cμ hazard C H hC hH
        hcμBounds hhazardBounds hcμ hhazard
          (firstTimedAgeCoordinate state) := by
  let coupledReset := ageCouplingResetKernel cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard
  let scalarReset := scalarAgeResetKernelWithCouplingClock cμ hazard C H hC hH
    hcμBounds hhazardBounds hcμ hhazard
  let coupledFlow := exponentialFlowKernel (timedFlow ageCouplingFlow)
    (ageCouplingDominatingRate C H)
    (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow)
  let scalarFlow := exponentialFlowKernel (timedFlow scalarAgeFlow)
    (ageCouplingDominatingRate C H)
    (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow)
  letI : IsMarkovKernel coupledFlow := by
    dsimp [coupledFlow]
    exact exponentialFlowKernel_isMarkov _ _
      (ageCouplingDominatingRate_pos C H hC hH) _
  letI : IsMarkovKernel coupledReset := by
    dsimp [coupledReset, ageCouplingResetKernel]
    exact resetKernel_isMarkov _ _ _ _ _ _ _ _
  letI : IsMarkovKernel scalarReset := by
    dsimp [scalarReset, scalarAgeResetKernelWithCouplingClock]
    exact resetKernel_isMarkov _ _ _ _ _ _ _ _
  have hreset (flowed : TimedState (ℝ × ℝ)) :
      (coupledReset flowed).map firstTimedAgeCoordinate =
        scalarReset (firstTimedAgeCoordinate flowed) := by
    exact ageCouplingResetKernel_map_first cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard flowed
  have hflow :
      (coupledFlow state).map firstTimedAgeCoordinate =
        scalarFlow (firstTimedAgeCoordinate state) := by
    exact exponentialAgeCouplingFlowKernel_map_first C H hC hH state
  change ((coupledFlow state).bind coupledReset).map
      firstTimedAgeCoordinate =
    (scalarFlow (firstTimedAgeCoordinate state)).bind scalarReset
  calc
    ((coupledFlow state).bind coupledReset).map firstTimedAgeCoordinate =
        ((coupledFlow state).map firstTimedAgeCoordinate).bind scalarReset :=
      map_bind_eq_bind_map_of_kernel_map_eq (coupledFlow state)
        coupledReset scalarReset firstTimedAgeCoordinate
        measurable_firstTimedAgeCoordinate hreset
    _ = (scalarFlow (firstTimedAgeCoordinate state)).bind scalarReset := by
      rw [hflow]

/-- One complete coupled candidate step has the correct second-coordinate
scalar candidate law. -/
theorem ageCouplingCandidateKernel_map_second
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (state : TimedState (ℝ × ℝ)) :
    (ageCouplingCandidateKernel cμ cν hazard C H hC hH hcμBounds
      hcνBounds hhazardBounds hcμ hcν hhazard state).map
        secondTimedAgeCoordinate =
      scalarAgeCandidateKernelWithCouplingClock cν hazard C H hC hH
        hcνBounds hhazardBounds hcν hhazard
          (secondTimedAgeCoordinate state) := by
  let coupledReset := ageCouplingResetKernel cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard
  let scalarReset := scalarAgeResetKernelWithCouplingClock cν hazard C H hC hH
    hcνBounds hhazardBounds hcν hhazard
  let coupledFlow := exponentialFlowKernel (timedFlow ageCouplingFlow)
    (ageCouplingDominatingRate C H)
    (measurable_timedFlow ageCouplingFlow measurable_ageCouplingFlow)
  let scalarFlow := exponentialFlowKernel (timedFlow scalarAgeFlow)
    (ageCouplingDominatingRate C H)
    (measurable_timedFlow scalarAgeFlow measurable_scalarAgeFlow)
  letI : IsMarkovKernel coupledFlow := by
    dsimp [coupledFlow]
    exact exponentialFlowKernel_isMarkov _ _
      (ageCouplingDominatingRate_pos C H hC hH) _
  letI : IsMarkovKernel coupledReset := by
    dsimp [coupledReset, ageCouplingResetKernel]
    exact resetKernel_isMarkov _ _ _ _ _ _ _ _
  letI : IsMarkovKernel scalarReset := by
    dsimp [scalarReset, scalarAgeResetKernelWithCouplingClock]
    exact resetKernel_isMarkov _ _ _ _ _ _ _ _
  have hreset (flowed : TimedState (ℝ × ℝ)) :
      (coupledReset flowed).map secondTimedAgeCoordinate =
        scalarReset (secondTimedAgeCoordinate flowed) := by
    exact ageCouplingResetKernel_map_second cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard flowed
  have hflow :
      (coupledFlow state).map secondTimedAgeCoordinate =
        scalarFlow (secondTimedAgeCoordinate state) := by
    exact exponentialAgeCouplingFlowKernel_map_second C H hC hH state
  change ((coupledFlow state).bind coupledReset).map
      secondTimedAgeCoordinate =
    (scalarFlow (secondTimedAgeCoordinate state)).bind scalarReset
  calc
    ((coupledFlow state).bind coupledReset).map secondTimedAgeCoordinate =
        ((coupledFlow state).map secondTimedAgeCoordinate).bind scalarReset :=
      map_bind_eq_bind_map_of_kernel_map_eq (coupledFlow state)
        coupledReset scalarReset secondTimedAgeCoordinate
        measurable_secondTimedAgeCoordinate hreset
    _ = (scalarFlow (secondTimedAgeCoordinate state)).bind scalarReset := by
      rw [hflow]

/-- Coordinatewise mapping of a finite trajectory history. -/
def mapFiniteHistory
    {X Y : Type*} (f : X → Y) (n : ℕ)
    (history : (i : Finset.Iic n) → X) :
    (i : Finset.Iic n) → Y :=
  fun i => f (history i)

theorem measurable_mapFiniteHistory
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : Measurable f) (n : ℕ) :
    Measurable (mapFiniteHistory f n) := by
  apply measurable_pi_iff.2
  intro i
  exact hf.comp (measurable_pi_apply i)

/-- Append one new state to a history through index `n`. -/
def appendFiniteHistory
    {X : Type*} (n : ℕ)
    (pair : ((i : Finset.Iic n) → X) × X) :
    (i : Finset.Iic (n + 1)) → X :=
  fun i =>
    if h : i.1 ≤ n then pair.1 ⟨i.1, Finset.mem_Iic.mpr h⟩
    else pair.2

theorem measurable_appendFiniteHistory
    {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable (appendFiniteHistory (X := X) n) := by
  apply measurable_pi_iff.2
  intro i
  by_cases h : i.1 ≤ n
  · simpa [appendFiniteHistory, h] using
      (measurable_pi_apply
        (⟨i.1, Finset.mem_Iic.mpr h⟩ : Finset.Iic n)).comp measurable_fst
  · simpa [appendFiniteHistory, h] using
      (measurable_snd :
        Measurable (fun pair : ((i : Finset.Iic n) → X) × X => pair.2))

theorem appendFiniteHistory_frestrictLe
    {X : Type*} (n : ℕ) (path : ℕ → X) :
    appendFiniteHistory n
        (Preorder.frestrictLe n path, path (n + 1)) =
      Preorder.frestrictLe (n + 1) path := by
  funext i
  by_cases h : i.1 ≤ n
  · simp [appendFiniteHistory, h, Preorder.frestrictLe_apply]
  · have hi : i.1 = n + 1 := by
      have hi_le : i.1 ≤ n + 1 := Finset.mem_Iic.mp i.2
      omega
    simp [appendFiniteHistory, Preorder.frestrictLe_apply, hi]

theorem mapFiniteHistory_appendFiniteHistory
    {X Y : Type*} (f : X → Y) (n : ℕ)
    (pair : ((i : Finset.Iic n) → X) × X) :
    mapFiniteHistory f (n + 1) (appendFiniteHistory n pair) =
      appendFiniteHistory n (mapFiniteHistory f n pair.1, f pair.2) := by
  funext i
  by_cases h : i.1 ≤ n
  · simp [mapFiniteHistory, appendFiniteHistory, h]
  · simp [mapFiniteHistory, appendFiniteHistory, h]

/-- The finite history through time zero is the initial law transported to
the unique one-coordinate history space. -/
theorem homogeneousTrajectoryMeasureFrom_map_frestrictLe_zero
    {X : Type*} [MeasurableSpace X]
    (K : Kernel X X) [IsMarkovKernel K] (initial : Measure X)
    [IsProbabilityMeasure initial] :
    (FinitePDMP.homogeneousTrajectoryMeasureFrom K initial).map
        (Preorder.frestrictLe 0) =
      initial.map (MeasurableEquiv.piUnique
        (fun _ : Finset.Iic 0 => X)).symm := by
  let κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → X) X :=
    fun k => FinitePDMP.homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (κ k) := by
    dsimp [κ]
    exact FinitePDMP.homogeneousHistoryKernel_isMarkov K k
  unfold FinitePDMP.homogeneousTrajectoryMeasureFrom
  unfold Kernel.trajMeasure
  rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp]

/-- The history kernel inherits a one-step state-space intertwining. -/
theorem homogeneousHistoryKernel_map_of_intertwining
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X X) [IsMarkovKernel K]
    (L : Kernel Y Y) [IsMarkovKernel L]
    (f : X → Y)
    (hstep : ∀ x, (K x).map f = L (f x))
    (n : ℕ) (history : (i : Finset.Iic n) → X) :
    (FinitePDMP.homogeneousHistoryKernel K n history).map f =
      FinitePDMP.homogeneousHistoryKernel L n
        (mapFiniteHistory f n history) := by
  simpa [FinitePDMP.homogeneousHistoryKernel, mapFiniteHistory] using
    hstep (history ⟨n, by simp⟩)

/-- A one-step kernel intertwining propagates to every fixed candidate-index
marginal of the corresponding Ionescu--Tulcea trajectories. -/
theorem homogeneousTrajectoryMeasureFrom_map_state_of_intertwining
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X X) [IsMarkovKernel K]
    (L : Kernel Y Y) [IsMarkovKernel L]
    (f : X → Y) (hf : Measurable f)
    (initialX : Measure X) [IsProbabilityMeasure initialX]
    (initialY : Measure Y) [IsProbabilityMeasure initialY]
    (hinitial : initialX.map f = initialY)
    (hstep : ∀ x, (K x).map f = L (f x)) :
    ∀ n,
      (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
          (fun path : ℕ → X => f (path n)) =
        (FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY).map
          (fun path : ℕ → Y => path n) := by
  intro n
  induction n with
  | zero =>
      calc
        (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
            (fun path : ℕ → X => f (path 0)) =
          ((FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
            (fun path : ℕ → X => path 0)).map f := by
              simpa [Function.comp_def] using
                (Measure.map_map hf (measurable_pi_apply 0)).symm
        _ = initialX.map f := by
          rw [FinitePDMP.homogeneousTrajectoryMeasureFrom_map_zero]
        _ = initialY := hinitial
        _ = (FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY).map
            (fun path : ℕ → Y => path 0) := by
          rw [FinitePDMP.homogeneousTrajectoryMeasureFrom_map_zero]
  | succ n ih =>
      let μn :=
        (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
          (fun path : ℕ → X => path n)
      let νn :=
        (FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY).map
          (fun path : ℕ → Y => path n)
      have hμn : μn.map f = νn := by
        calc
          μn.map f =
              (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
                (fun path : ℕ → X => f (path n)) := by
            dsimp [μn]
            simpa [Function.comp_def] using
              (Measure.map_map hf (measurable_pi_apply n))
          _ = νn := by simpa [νn] using ih
      have hμnSFinite : SFinite μn := by
        letI : IsProbabilityMeasure μn :=
          Measure.isProbabilityMeasure_map
            (measurable_pi_apply n).aemeasurable
        infer_instance
      calc
        (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
            (fun path : ℕ → X => f (path (n + 1))) =
          ((FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
            (fun path : ℕ → X => path (n + 1))).map f := by
              simpa [Function.comp_def] using
                (Measure.map_map hf
                  (measurable_pi_apply (n + 1))).symm
        _ = (K ∘ₘ μn).map f := by
          rw [FinitePDMP.homogeneousTrajectoryMeasureFrom_map_succ]
        _ = (μn.map f).bind L := by
          letI : SFinite μn := hμnSFinite
          exact map_bind_eq_bind_map_of_kernel_map_eq μn K L f hf hstep
        _ = νn.bind L := by rw [hμn]
        _ = L ∘ₘ νn := rfl
        _ = (FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY).map
            (fun path : ℕ → Y => path (n + 1)) := by
          rw [FinitePDMP.homogeneousTrajectoryMeasureFrom_map_succ]

/-- A state-space intertwining propagates to the law of every complete
finite prefix, not just to its last coordinate. -/
theorem homogeneousTrajectoryMeasureFrom_map_frestrictLe_of_intertwining
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X X) [IsMarkovKernel K]
    (L : Kernel Y Y) [IsMarkovKernel L]
    (f : X → Y) (hf : Measurable f)
    (initialX : Measure X) [IsProbabilityMeasure initialX]
    (initialY : Measure Y) [IsProbabilityMeasure initialY]
    (hinitial : initialX.map f = initialY)
    (hstep : ∀ x, (K x).map f = L (f x)) :
    ∀ n,
      ((FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
        (Preorder.frestrictLe n)).map (mapFiniteHistory f n) =
      (FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY).map
        (Preorder.frestrictLe n) := by
  intro n
  induction n with
  | zero =>
      let eX := (MeasurableEquiv.piUnique
        (fun _ : Finset.Iic 0 => X)).symm
      let eY := (MeasurableEquiv.piUnique
        (fun _ : Finset.Iic 0 => Y)).symm
      have heX : Measurable eX := by fun_prop
      have heY : Measurable eY := by fun_prop
      have hmapHistory : Measurable (mapFiniteHistory f 0) :=
        measurable_mapFiniteHistory f hf 0
      have hcommute :
          mapFiniteHistory f 0 ∘ eX = eY ∘ f := by
        funext x
        apply funext
        intro i
        have hi : i = ⟨0, by simp⟩ := Subsingleton.elim _ _
        subst i
        rfl
      calc
        ((FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
            (Preorder.frestrictLe 0)).map (mapFiniteHistory f 0) =
          (initialX.map eX).map (mapFiniteHistory f 0) := by
            rw [homogeneousTrajectoryMeasureFrom_map_frestrictLe_zero]
        _ = initialX.map (mapFiniteHistory f 0 ∘ eX) :=
          Measure.map_map hmapHistory heX
        _ = initialX.map (eY ∘ f) := by rw [hcommute]
        _ = (initialX.map f).map eY :=
          (Measure.map_map heY hf).symm
        _ = initialY.map eY := by rw [hinitial]
        _ = (FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY).map
            (Preorder.frestrictLe 0) := by
          rw [homogeneousTrajectoryMeasureFrom_map_frestrictLe_zero]
  | succ n ih =>
      let PX := FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX
      let PY := FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY
      let μX := PX.map (Preorder.frestrictLe n)
      let μY := PY.map (Preorder.frestrictLe n)
      let κX := FinitePDMP.homogeneousHistoryKernel K n
      let κY := FinitePDMP.homogeneousHistoryKernel L n
      let mapH := mapFiniteHistory f n
      let pairX : (ℕ → X) →
          ((i : Finset.Iic n) → X) × X :=
        fun path => (Preorder.frestrictLe n path, path (n + 1))
      let pairY : (ℕ → Y) →
          ((i : Finset.Iic n) → Y) × Y :=
        fun path => (Preorder.frestrictLe n path, path (n + 1))
      haveI : IsProbabilityMeasure PX := inferInstance
      haveI : IsProbabilityMeasure PY := inferInstance
      haveI : IsProbabilityMeasure μX :=
        Measure.isProbabilityMeasure_map (by fun_prop)
      haveI : IsProbabilityMeasure μY :=
        Measure.isProbabilityMeasure_map (by fun_prop)
      letI (k : ℕ) :
          IsMarkovKernel (FinitePDMP.homogeneousHistoryKernel K k) :=
        FinitePDMP.homogeneousHistoryKernel_isMarkov K k
      letI (k : ℕ) :
          IsMarkovKernel (FinitePDMP.homogeneousHistoryKernel L k) :=
        FinitePDMP.homogeneousHistoryKernel_isMarkov L k
      letI : IsMarkovKernel κX := by
        dsimp [κX]
        exact FinitePDMP.homogeneousHistoryKernel_isMarkov K n
      letI : IsMarkovKernel κY := by
        dsimp [κY]
        exact FinitePDMP.homogeneousHistoryKernel_isMarkov L n
      have hμ : μX.map mapH = μY := by
        simpa [PX, PY, μX, μY, mapH] using ih
      have hκ : ∀ history, (κX history).map f =
          κY (mapH history) := by
        intro history
        exact homogeneousHistoryKernel_map_of_intertwining
          K L f hstep n history
      have hpairX : μX ⊗ₘ κX = PX.map pairX := by
        simpa [PX, μX, κX, pairX,
          FinitePDMP.homogeneousTrajectoryMeasureFrom] using
          (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            (X := fun _ : ℕ => X) (μ₀ := initialX)
            (κ := fun k => FinitePDMP.homogeneousHistoryKernel K k)
            (a := n))
      have hpairY : μY ⊗ₘ κY = PY.map pairY := by
        simpa [PY, μY, κY, pairY,
          FinitePDMP.homogeneousTrajectoryMeasureFrom] using
          (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            (X := fun _ : ℕ => Y) (μ₀ := initialY)
            (κ := fun k => FinitePDMP.homogeneousHistoryKernel L k)
            (a := n))
      have hpairMap :
          (μX ⊗ₘ κX).map (Prod.map mapH f) = μY ⊗ₘ κY :=
        compProd_map_prod_of_two_intertwinings
          μX μY κX κY mapH f
            (measurable_mapFiniteHistory f hf n) hf hμ hκ
      have hcommuteX :
          mapFiniteHistory f (n + 1) ∘ Preorder.frestrictLe (n + 1) =
            appendFiniteHistory n ∘ Prod.map mapH f ∘ pairX := by
        funext path
        dsimp [pairX, mapH, Function.comp_def, Prod.map]
        rw [← appendFiniteHistory_frestrictLe n path]
        exact mapFiniteHistory_appendFiniteHistory f n
          (Preorder.frestrictLe n path, path (n + 1))
      have happendY :
          appendFiniteHistory n ∘ pairY =
            Preorder.frestrictLe (n + 1) := by
        funext path
        exact appendFiniteHistory_frestrictLe n path
      have hprefixMeasX :
          Measurable (Preorder.frestrictLe (n + 1) :
            (ℕ → X) → ((i : Finset.Iic (n + 1)) → X)) := by fun_prop
      have hprefixMeasY :
          Measurable (Preorder.frestrictLe (n + 1) :
            (ℕ → Y) → ((i : Finset.Iic (n + 1)) → Y)) := by fun_prop
      have hpairMeasX : Measurable pairX := by
        exact (by fun_prop)
      have hpairMeasY : Measurable pairY := by
        exact (by fun_prop)
      have hmapHMeas : Measurable mapH :=
        measurable_mapFiniteHistory f hf n
      have hprodMapMeas : Measurable (Prod.map mapH f) :=
        hmapHMeas.prodMap hf
      have happendMeas :
          Measurable (appendFiniteHistory (X := Y) n) :=
        measurable_appendFiniteHistory n
      have hmapSuccMeas :
          Measurable (mapFiniteHistory f (n + 1)) :=
        measurable_mapFiniteHistory f hf (n + 1)
      calc
        (PX.map (Preorder.frestrictLe (n + 1))).map
            (mapFiniteHistory f (n + 1)) =
          PX.map (mapFiniteHistory f (n + 1) ∘
            Preorder.frestrictLe (n + 1)) :=
              Measure.map_map hmapSuccMeas hprefixMeasX
        _ = PX.map (appendFiniteHistory n ∘
            Prod.map mapH f ∘ pairX) := by rw [hcommuteX]
        _ = ((PX.map pairX).map (Prod.map mapH f)).map
            (appendFiniteHistory n) := by
          rw [Measure.map_map hprodMapMeas hpairMeasX,
            Measure.map_map happendMeas (hprodMapMeas.comp hpairMeasX)]
        _ = (((μX ⊗ₘ κX).map (Prod.map mapH f))).map
            (appendFiniteHistory n) := by rw [hpairX]
        _ = (μY ⊗ₘ κY).map (appendFiniteHistory n) := by
          rw [hpairMap]
        _ = (PY.map pairY).map (appendFiniteHistory n) := by
          rw [hpairY]
        _ = PY.map (appendFiniteHistory n ∘ pairY) :=
          Measure.map_map happendMeas hpairMeasY
        _ = PY.map (Preorder.frestrictLe (n + 1)) := by rw [happendY]

/-- Consequently, coordinatewise mapping of the entire candidate skeleton
has exactly the quotient Markov trajectory law. -/
theorem homogeneousTrajectoryMeasureFrom_map_path_of_intertwining
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X X) [IsMarkovKernel K]
    (L : Kernel Y Y) [IsMarkovKernel L]
    (f : X → Y) (hf : Measurable f)
    (initialX : Measure X) [IsProbabilityMeasure initialX]
    (initialY : Measure Y) [IsProbabilityMeasure initialY]
    (hinitial : initialX.map f = initialY)
    (hstep : ∀ x, (K x).map f = L (f x)) :
    (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
        (fun path n => f (path n)) =
      FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY := by
  let PX := FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX
  let PY := FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY
  let F : (ℕ → X) → (ℕ → Y) := fun path n => f (path n)
  have hF : Measurable F := by
    apply measurable_pi_iff.2
    intro n
    exact hf.comp (measurable_pi_apply n)
  haveI : IsProbabilityMeasure PX := inferInstance
  haveI : IsProbabilityMeasure PY := inferInstance
  haveI : IsProbabilityMeasure (PX.map F) :=
    Measure.isProbabilityMeasure_map hF.aemeasurable
  haveI : IsFiniteMeasure (PX.map F) := inferInstance
  apply MeasureTheory.ext_of_generate_finite
    (MeasureTheory.measurableCylinders (fun _ : ℕ => Y))
    MeasureTheory.generateFrom_measurableCylinders.symm
    MeasureTheory.isPiSystem_measurableCylinders
  · intro s hs
    rw [MeasureTheory.measurableCylinders_nat] at hs
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨n, S, hS, rfl⟩ := hs
    have hprefix :
        (PX.map F).map (Preorder.frestrictLe n) =
          PY.map (Preorder.frestrictLe n) := by
      have hprefixMeasX :
          Measurable (Preorder.frestrictLe n :
            (ℕ → X) → ((i : Finset.Iic n) → X)) := by fun_prop
      have hprefixMeasY :
          Measurable (Preorder.frestrictLe n :
            (ℕ → Y) → ((i : Finset.Iic n) → Y)) := by fun_prop
      have hmapH : Measurable (mapFiniteHistory f n) :=
        measurable_mapFiniteHistory f hf n
      have hcommute :
          Preorder.frestrictLe n ∘ F =
            mapFiniteHistory f n ∘ Preorder.frestrictLe n := by
        funext path
        rfl
      calc
        (PX.map F).map (Preorder.frestrictLe n) =
            PX.map (Preorder.frestrictLe n ∘ F) :=
          Measure.map_map hprefixMeasY hF
        _ = PX.map (mapFiniteHistory f n ∘
            Preorder.frestrictLe n) := by rw [hcommute]
        _ = (PX.map (Preorder.frestrictLe n)).map
            (mapFiniteHistory f n) :=
          (Measure.map_map hmapH hprefixMeasX).symm
        _ = PY.map (Preorder.frestrictLe n) := by
          simpa [PX, PY] using
            (homogeneousTrajectoryMeasureFrom_map_frestrictLe_of_intertwining
              K L f hf initialX initialY hinitial hstep n)
    change (PX.map F) ((Preorder.frestrictLe n) ⁻¹' S) =
      PY ((Preorder.frestrictLe n) ⁻¹' S)
    rw [← Measure.map_apply (by fun_prop) hS,
      ← Measure.map_apply (by fun_prop) hS, hprefix]
  · rw [measure_univ, measure_univ]

/-- The adjacent pair at candidate indices `n,n+1` has the exact
state-marginal/transition-kernel joint law. -/
theorem homogeneousTrajectoryMeasureFrom_map_adjacent_pair
    {X : Type*} [MeasurableSpace X]
    (K : Kernel X X) [IsMarkovKernel K]
    (initial : Measure X) [IsProbabilityMeasure initial] (n : ℕ) :
    (FinitePDMP.homogeneousTrajectoryMeasureFrom K initial).map
        (fun path : ℕ → X => (path n, path (n + 1))) =
      ((FinitePDMP.homogeneousTrajectoryMeasureFrom K initial).map
        (fun path : ℕ → X => path n)) ⊗ₘ K := by
  let μ := FinitePDMP.homogeneousTrajectoryMeasureFrom K initial
  haveI : IsProbabilityMeasure μ := inferInstance
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply (by fun_prop) (hs.prod ht),
    Measure.compProd_apply_prod hs ht]
  let last : Finset.Iic n := ⟨n, by simp⟩
  let A : Set ((i : Finset.Iic n) → X) :=
    {history | history last ∈ s}
  have hA : MeasurableSet A := by
    exact hs.preimage (measurable_pi_apply last)
  have hmarkov :=
    FinitePDMP.homogeneousTrajectoryMeasureFrom_adaptedAtom_next
      K initial n A hA t ht
  have hhistory :
      {path : ℕ → X | Preorder.frestrictLe n path ∈ A} =
        {path : ℕ → X | path n ∈ s} := by
    ext path
    simp [A, last, Preorder.frestrictLe_apply]
  have hp_pair :
      (fun path : ℕ → X => (path n, path (n + 1))) ⁻¹' (s ×ˢ t) =
        {path : ℕ → X | path n ∈ s} ∩
          {path : ℕ → X | path (n + 1) ∈ t} := by
    ext path
    simp
  rw [hp_pair]
  rw [← hhistory]
  rw [hmarkov]
  simpa [μ] using
    (setLIntegral_map
      (μ := FinitePDMP.homogeneousTrajectoryMeasureFrom K initial)
      hs (Kernel.measurable_coe K ht) (measurable_pi_apply n)).symm

/-- A one-step intertwining propagates to the joint law of every adjacent
candidate-state pair. -/
theorem homogeneousTrajectoryMeasureFrom_map_adjacent_pair_of_intertwining
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X X) [IsMarkovKernel K]
    (L : Kernel Y Y) [IsMarkovKernel L]
    (f : X → Y) (hf : Measurable f)
    (initialX : Measure X) [IsProbabilityMeasure initialX]
    (initialY : Measure Y) [IsProbabilityMeasure initialY]
    (hinitial : initialX.map f = initialY)
    (hstep : ∀ x, (K x).map f = L (f x)) (n : ℕ) :
    (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
        (fun path : ℕ → X => (f (path n), f (path (n + 1)))) =
      (FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY).map
        (fun path : ℕ → Y => (path n, path (n + 1))) := by
  let μn :=
    (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
      (fun path : ℕ → X => path n)
  let νn :=
    (FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY).map
      (fun path : ℕ → Y => path n)
  letI : IsProbabilityMeasure μn :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply n).aemeasurable
  letI : IsProbabilityMeasure νn :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply n).aemeasurable
  have hμn : μn.map f = νn := by
    calc
      μn.map f =
          (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
            (fun path : ℕ → X => f (path n)) := by
        dsimp [μn]
        simpa [Function.comp_def] using
          (Measure.map_map hf (measurable_pi_apply n))
      _ = νn := by
        simpa [νn] using
          (homogeneousTrajectoryMeasureFrom_map_state_of_intertwining
            K L f hf initialX initialY hinitial hstep n)
  have hpairMeas :
      Measurable (fun path : ℕ → X => (path n, path (n + 1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  calc
    (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
        (fun path : ℕ → X => (f (path n), f (path (n + 1)))) =
      ((FinitePDMP.homogeneousTrajectoryMeasureFrom K initialX).map
        (fun path : ℕ → X => (path n, path (n + 1)))).map
          (Prod.map f f) := by
            simpa [Function.comp_def, Prod.map] using
              (Measure.map_map (hf.prodMap hf) hpairMeas).symm
    _ = (μn ⊗ₘ K).map (Prod.map f f) := by
      rw [homogeneousTrajectoryMeasureFrom_map_adjacent_pair]
    _ = νn ⊗ₘ L :=
      compProd_map_prod_of_intertwining μn νn K L f hf hμn hstep
    _ = (FinitePDMP.homogeneousTrajectoryMeasureFrom L initialY).map
        (fun path : ℕ → Y => (path n, path (n + 1))) := by
      rw [homogeneousTrajectoryMeasureFrom_map_adjacent_pair]

/-- Scalar candidate trajectory driven by the coupling's common exponential
clock.  This auxiliary law is used only to establish coordinate semantics;
its accepted-event intensity is the same scalar intensity. -/
noncomputable def scalarAgeTrajectoryMeasureFromWithCouplingClock
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBounds : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplier : Continuous multiplier)
    (hhazard : Continuous hazard)
    (initial : Measure ℝ) :
    Measure (ℕ → TimedState ℝ) := by
  let K := scalarAgeCandidateKernelWithCouplingClock multiplier hazard C H
    hC hH hmultiplierBounds hhazardBounds hmultiplier hhazard
  letI : IsMarkovKernel K := by
    dsimp [K, scalarAgeCandidateKernelWithCouplingClock]
    exact timedCandidateKernel_isMarkov _ _ _ _ _ _ _ _ _ _
  exact FinitePDMP.homogeneousTrajectoryMeasureFrom K
    (initial.map (fun age => (age, (0 : ℝ))))

/-- The auxiliary scalar skeleton is definitionally the ordinary scalar
uniformization with the doubled multiplier bound.  Both use the clock
`2 * C * H + 1`; only the proof of the rate bound is packaged differently. -/
theorem scalarAgeTrajectoryMeasureFromWithCouplingClock_eq_doubledBound
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBounds : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplier : Continuous multiplier)
    (hhazard : Continuous hazard)
    (h2C : 0 ≤ 2 * C)
    (hmultiplierDouble : ∀ t,
      0 ≤ multiplier t ∧ multiplier t ≤ 2 * C)
    (initial : Measure ℝ) :
    scalarAgeTrajectoryMeasureFromWithCouplingClock multiplier hazard C H
        hC hH hmultiplierBounds hhazardBounds hmultiplier hhazard initial =
      scalarAgeTrajectoryMeasureFrom multiplier hazard (2 * C) H h2C hH
        hmultiplierDouble hhazardBounds hmultiplier.measurable
          hhazard.measurable initial := by
  unfold scalarAgeTrajectoryMeasureFromWithCouplingClock
  unfold scalarAgeTrajectoryMeasureFrom
  congr 1

theorem scalarAgeTrajectoryMeasureFromWithCouplingClock_isProbability
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBounds : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplier : Continuous multiplier)
    (hhazard : Continuous hazard)
    (initial : Measure ℝ) [IsProbabilityMeasure initial] :
    IsProbabilityMeasure
      (scalarAgeTrajectoryMeasureFromWithCouplingClock multiplier hazard C H
        hC hH hmultiplierBounds hhazardBounds hmultiplier hhazard initial) := by
  let K := scalarAgeCandidateKernelWithCouplingClock multiplier hazard C H
    hC hH hmultiplierBounds hhazardBounds hmultiplier hhazard
  letI : IsMarkovKernel K := by
    dsimp [K, scalarAgeCandidateKernelWithCouplingClock]
    exact timedCandidateKernel_isMarkov _ _ _ _ _ _ _ _ _ _
  let initialTimed : Measure (TimedState ℝ) :=
    initial.map (fun age => (age, (0 : ℝ)))
  letI : IsProbabilityMeasure initialTimed :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  change IsProbabilityMeasure
    (FinitePDMP.homogeneousTrajectoryMeasureFrom K initialTimed)
  exact FinitePDMP.homogeneousTrajectoryMeasureFrom_isProbability K initialTimed

/-- The complete first-coordinate candidate skeleton of the coupling has
the auxiliary scalar trajectory law. -/
theorem ageCouplingTrajectoryMeasureFrom_map_first_path
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ] :
    (ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ).map
        (fun path n => firstTimedAgeCoordinate (path n)) =
      scalarAgeTrajectoryMeasureFromWithCouplingClock cμ hazard C H hC hH
        hcμBounds hhazardBounds hcμ hhazard (Γ.map Prod.fst) := by
  let K := ageCouplingCandidateKernel cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard
  let L := scalarAgeCandidateKernelWithCouplingClock cμ hazard C H hC hH
    hcμBounds hhazardBounds hcμ hhazard
  let initialX : Measure (TimedState (ℝ × ℝ)) :=
    Γ.map (fun ages => (ages, (0 : ℝ)))
  let initialY : Measure (TimedState ℝ) :=
    (Γ.map Prod.fst).map (fun age => (age, (0 : ℝ)))
  letI : IsMarkovKernel K := by
    dsimp [K, ageCouplingCandidateKernel]
    exact timedCandidateKernel_isMarkov _ _ _ _ _ _ _ _ _ _
  letI : IsMarkovKernel L := by
    dsimp [L, scalarAgeCandidateKernelWithCouplingClock]
    exact timedCandidateKernel_isMarkov _ _ _ _ _ _ _ _ _ _
  letI : IsProbabilityMeasure initialX :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  letI : IsProbabilityMeasure (Γ.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : IsProbabilityMeasure initialY :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hinitial : initialX.map firstTimedAgeCoordinate = initialY := by
    dsimp [initialX, initialY]
    rw [Measure.map_map measurable_firstTimedAgeCoordinate (by fun_prop),
      Measure.map_map (by fun_prop) measurable_fst]
    rfl
  have hstep : ∀ state, (K state).map firstTimedAgeCoordinate =
      L (firstTimedAgeCoordinate state) := by
    intro state
    exact ageCouplingCandidateKernel_map_first cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard state
  have hresult :=
    homogeneousTrajectoryMeasureFrom_map_path_of_intertwining
      K L firstTimedAgeCoordinate measurable_firstTimedAgeCoordinate
      initialX initialY hinitial hstep
  simpa [ageCouplingTrajectoryMeasureFrom, timedTrajectoryMeasureFrom,
    scalarAgeTrajectoryMeasureFromWithCouplingClock, K, L, initialX,
    initialY] using hresult

/-- The complete second-coordinate candidate skeleton of the coupling has
the auxiliary scalar trajectory law. -/
theorem ageCouplingTrajectoryMeasureFrom_map_second_path
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ] :
    (ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ).map
        (fun path n => secondTimedAgeCoordinate (path n)) =
      scalarAgeTrajectoryMeasureFromWithCouplingClock cν hazard C H hC hH
        hcνBounds hhazardBounds hcν hhazard (Γ.map Prod.snd) := by
  let K := ageCouplingCandidateKernel cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard
  let L := scalarAgeCandidateKernelWithCouplingClock cν hazard C H hC hH
    hcνBounds hhazardBounds hcν hhazard
  let initialX : Measure (TimedState (ℝ × ℝ)) :=
    Γ.map (fun ages => (ages, (0 : ℝ)))
  let initialY : Measure (TimedState ℝ) :=
    (Γ.map Prod.snd).map (fun age => (age, (0 : ℝ)))
  letI : IsMarkovKernel K := by
    dsimp [K, ageCouplingCandidateKernel]
    exact timedCandidateKernel_isMarkov _ _ _ _ _ _ _ _ _ _
  letI : IsMarkovKernel L := by
    dsimp [L, scalarAgeCandidateKernelWithCouplingClock]
    exact timedCandidateKernel_isMarkov _ _ _ _ _ _ _ _ _ _
  letI : IsProbabilityMeasure initialX :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  letI : IsProbabilityMeasure (Γ.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  letI : IsProbabilityMeasure initialY :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hinitial : initialX.map secondTimedAgeCoordinate = initialY := by
    dsimp [initialX, initialY]
    rw [Measure.map_map measurable_secondTimedAgeCoordinate (by fun_prop),
      Measure.map_map (by fun_prop) measurable_snd]
    rfl
  have hstep : ∀ state, (K state).map secondTimedAgeCoordinate =
      L (secondTimedAgeCoordinate state) := by
    intro state
    exact ageCouplingCandidateKernel_map_second cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard state
  have hresult :=
    homogeneousTrajectoryMeasureFrom_map_path_of_intertwining
      K L secondTimedAgeCoordinate measurable_secondTimedAgeCoordinate
      initialX initialY hinitial hstep
  simpa [ageCouplingTrajectoryMeasureFrom, timedTrajectoryMeasureFrom,
    scalarAgeTrajectoryMeasureFromWithCouplingClock, K, L, initialX,
    initialY] using hresult

/-- On strictly increasing timed skeletons, first-coordinate real-time
interpolation commutes with scalar projection. -/
theorem ageCouplingRealTimeAges_fst
    (path : ℕ → TimedState (ℝ × ℝ))
    (hstrict : StrictMono (fun n => (path n).2)) (t : ℝ) :
    (ageCouplingRealTimeAges path t).1 =
      scalarAgeRealTime
        (fun n => firstTimedAgeCoordinate (path n)) t := by
  by_cases hactive :
      ∃ n, (path n).2 ≤ t ∧ t < (path (n + 1)).2
  · obtain ⟨n, hlower, hupper⟩ := hactive
    have hstrictFirst :
        StrictMono (fun n =>
          ((fun j => firstTimedAgeCoordinate (path j)) n).2) := hstrict
    rw [ageCouplingRealTimeAges_eq_between path hstrict n t hlower hupper,
      scalarAgeRealTime_eq_between _ hstrictFirst n t hlower hupper]
    rfl
  · unfold ageCouplingRealTimeAges scalarAgeRealTime
    simp only [not_exists, not_and_or] at hactive
    have hn (n : ℕ) :
        ¬((path n).2 ≤ t ∧ t < (path (n + 1)).2) :=
      not_and_or.mpr (hactive n)
    simp [hn, firstTimedAgeCoordinate]

/-- On strictly increasing timed skeletons, second-coordinate real-time
interpolation commutes with scalar projection. -/
theorem ageCouplingRealTimeAges_snd
    (path : ℕ → TimedState (ℝ × ℝ))
    (hstrict : StrictMono (fun n => (path n).2)) (t : ℝ) :
    (ageCouplingRealTimeAges path t).2 =
      scalarAgeRealTime
        (fun n => secondTimedAgeCoordinate (path n)) t := by
  by_cases hactive :
      ∃ n, (path n).2 ≤ t ∧ t < (path (n + 1)).2
  · obtain ⟨n, hlower, hupper⟩ := hactive
    have hstrictSecond :
        StrictMono (fun n =>
          ((fun j => secondTimedAgeCoordinate (path j)) n).2) := hstrict
    rw [ageCouplingRealTimeAges_eq_between path hstrict n t hlower hupper,
      scalarAgeRealTime_eq_between _ hstrictSecond n t hlower hupper]
    rfl
  · unfold ageCouplingRealTimeAges scalarAgeRealTime
    simp only [not_exists, not_and_or] at hactive
    have hn (n : ℕ) :
        ¬((path n).2 ≤ t ∧ t < (path (n + 1)).2) :=
      not_and_or.mpr (hactive n)
    simp [hn, secondTimedAgeCoordinate]

/-- Real-time scalar path law generated from the auxiliary skeleton driven
by the coupling clock. -/
noncomputable def
    scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBounds : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplier : Continuous multiplier)
    (hhazard : Continuous hazard)
    (initial : Measure ℝ) :
    Measure (ℝ → ℝ) :=
  (scalarAgeTrajectoryMeasureFromWithCouplingClock multiplier hazard C H
    hC hH hmultiplierBounds hhazardBounds hmultiplier hhazard initial).map
      scalarAgeRealTimeTrajectory

theorem
    scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock_isProbability
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBounds : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplier : Continuous multiplier)
    (hhazard : Continuous hazard)
    (initial : Measure ℝ) [IsProbabilityMeasure initial] :
    IsProbabilityMeasure
      (scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
        multiplier hazard C H hC hH hmultiplierBounds hhazardBounds
        hmultiplier hhazard initial) := by
  unfold scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
  letI := scalarAgeTrajectoryMeasureFromWithCouplingClock_isProbability
    multiplier hazard C H hC hH hmultiplierBounds hhazardBounds
      hmultiplier hhazard initial
  exact Measure.isProbabilityMeasure_map
    measurable_scalarAgeRealTimeTrajectory.aemeasurable

/-- Real-time version of the doubled-bound identification. -/
theorem
    scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock_eq_doubledBound
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBounds : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplier : Continuous multiplier)
    (hhazard : Continuous hazard)
    (h2C : 0 ≤ 2 * C)
    (hmultiplierDouble : ∀ t,
      0 ≤ multiplier t ∧ multiplier t ≤ 2 * C)
    (initial : Measure ℝ) :
    scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
        multiplier hazard C H hC hH hmultiplierBounds hhazardBounds
          hmultiplier hhazard initial =
      scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard (2 * C) H
        h2C hH hmultiplierDouble hhazardBounds hmultiplier.measurable
          hhazard.measurable initial := by
  unfold scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
  unfold scalarAgeRealTimeTrajectoryMeasureFrom
  rw [scalarAgeTrajectoryMeasureFromWithCouplingClock_eq_doubledBound
    multiplier hazard C H hC hH hmultiplierBounds hhazardBounds
      hmultiplier hhazard h2C hmultiplierDouble initial]

/-- At each physical time, the first coordinate of the coupled skeleton
interpolation has exactly the auxiliary scalar interpolation law. -/
theorem ageCouplingTrajectoryMeasureFrom_map_first_realTime
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ] (t : ℝ) :
    (ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ).map
        (fun path => (ageCouplingRealTimeAges path t).1) =
      (scalarAgeTrajectoryMeasureFromWithCouplingClock cμ hazard C H hC hH
        hcμBounds hhazardBounds hcμ hhazard (Γ.map Prod.fst)).map
          (fun path => scalarAgeRealTime path t) := by
  let PX := ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  let PY := scalarAgeTrajectoryMeasureFromWithCouplingClock cμ hazard C H
    hC hH hcμBounds hhazardBounds hcμ hhazard (Γ.map Prod.fst)
  let F : (ℕ → TimedState (ℝ × ℝ)) → (ℕ → TimedState ℝ) :=
    fun path n => firstTimedAgeCoordinate (path n)
  have hF : Measurable F := by
    apply measurable_pi_iff.2
    intro n
    exact measurable_firstTimedAgeCoordinate.comp (measurable_pi_apply n)
  have hpathLaw : PX.map F = PY := by
    simpa [PX, PY, F] using
      (ageCouplingTrajectoryMeasureFrom_map_first_path cμ cν hazard C H
        hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ)
  have hstrict : ∀ᵐ path ∂PX, StrictMono (fun n => (path n).2) := by
    simpa [PX] using
      (ae_ageCouplingTrajectoryMeasureFrom_time_strictMono cμ cν hazard C H
        hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ)
  have heq : ∀ᵐ path ∂PX,
      (ageCouplingRealTimeAges path t).1 =
        scalarAgeRealTime (F path) t := by
    filter_upwards [hstrict] with path hp
    exact ageCouplingRealTimeAges_fst path hp t
  rw [Measure.map_congr heq]
  calc
    PX.map (fun path => scalarAgeRealTime (F path) t) =
        (PX.map F).map (fun path => scalarAgeRealTime path t) := by
      exact (Measure.map_map (measurable_scalarAgeRealTime_fixed t) hF).symm
    _ = PY.map (fun path => scalarAgeRealTime path t) := by rw [hpathLaw]

/-- At each physical time, the second coordinate of the coupled skeleton
interpolation has exactly the auxiliary scalar interpolation law. -/
theorem ageCouplingTrajectoryMeasureFrom_map_second_realTime
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ] (t : ℝ) :
    (ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ).map
        (fun path => (ageCouplingRealTimeAges path t).2) =
      (scalarAgeTrajectoryMeasureFromWithCouplingClock cν hazard C H hC hH
        hcνBounds hhazardBounds hcν hhazard (Γ.map Prod.snd)).map
          (fun path => scalarAgeRealTime path t) := by
  let PX := ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  let PY := scalarAgeTrajectoryMeasureFromWithCouplingClock cν hazard C H
    hC hH hcνBounds hhazardBounds hcν hhazard (Γ.map Prod.snd)
  let F : (ℕ → TimedState (ℝ × ℝ)) → (ℕ → TimedState ℝ) :=
    fun path n => secondTimedAgeCoordinate (path n)
  have hF : Measurable F := by
    apply measurable_pi_iff.2
    intro n
    exact measurable_secondTimedAgeCoordinate.comp (measurable_pi_apply n)
  have hpathLaw : PX.map F = PY := by
    simpa [PX, PY, F] using
      (ageCouplingTrajectoryMeasureFrom_map_second_path cμ cν hazard C H
        hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ)
  have hstrict : ∀ᵐ path ∂PX, StrictMono (fun n => (path n).2) := by
    simpa [PX] using
      (ae_ageCouplingTrajectoryMeasureFrom_time_strictMono cμ cν hazard C H
        hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ)
  have heq : ∀ᵐ path ∂PX,
      (ageCouplingRealTimeAges path t).2 =
        scalarAgeRealTime (F path) t := by
    filter_upwards [hstrict] with path hp
    exact ageCouplingRealTimeAges_snd path hp t
  rw [Measure.map_congr heq]
  calc
    PX.map (fun path => scalarAgeRealTime (F path) t) =
        (PX.map F).map (fun path => scalarAgeRealTime path t) := by
      exact (Measure.map_map (measurable_scalarAgeRealTime_fixed t) hF).symm
    _ = PY.map (fun path => scalarAgeRealTime path t) := by rw [hpathLaw]

/-- The first physical-time marginal of the constructed common/excess
coupling is exactly the scalar marginal driven by `cμ` (with the same
uniformizing clock). -/
theorem ageCouplingFirstMarginal_eq_scalarWithCouplingClock
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ] (t : ℝ) :
    ageCouplingFirstMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
          hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ) t =
      scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
          cμ hazard C H hC hH hcμBounds hhazardBounds hcμ hhazard
            (Γ.map Prod.fst)) t := by
  let PX := ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  let PY := scalarAgeTrajectoryMeasureFromWithCouplingClock cμ hazard C H
    hC hH hcμBounds hhazardBounds hcμ hhazard (Γ.map Prod.fst)
  change (((PX.map ageCouplingRealTimeTrajectory).map
      (fun path => path t)).map Prod.fst) =
    (PY.map scalarAgeRealTimeTrajectory).map (fun path => path t)
  calc
    (((PX.map ageCouplingRealTimeTrajectory).map
        (fun path => path t)).map Prod.fst) =
      PX.map (fun path => (ageCouplingRealTimeAges path t).1) := by
        rw [Measure.map_map measurable_fst (measurable_pi_apply t),
          Measure.map_map
            (measurable_fst.comp (measurable_pi_apply t))
            measurable_ageCouplingRealTimeTrajectory]
        rfl
    _ = PY.map (fun path => scalarAgeRealTime path t) := by
      simpa [PX, PY] using
        (ageCouplingTrajectoryMeasureFrom_map_first_realTime
          cμ cν hazard C H hC hH hcμBounds hcνBounds hhazardBounds
            hcμ hcν hhazard Γ t)
    _ = (PY.map scalarAgeRealTimeTrajectory).map
        (fun path => path t) := by
      rw [Measure.map_map (measurable_pi_apply t)
        measurable_scalarAgeRealTimeTrajectory]
      rfl

/-- The second physical-time marginal of the constructed common/excess
coupling is exactly the scalar marginal driven by `cν` (with the same
uniformizing clock). -/
theorem ageCouplingSecondMarginal_eq_scalarWithCouplingClock
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ] (t : ℝ) :
    ageCouplingSecondMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
          hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ) t =
      scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
          cν hazard C H hC hH hcνBounds hhazardBounds hcν hhazard
            (Γ.map Prod.snd)) t := by
  let PX := ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ
  let PY := scalarAgeTrajectoryMeasureFromWithCouplingClock cν hazard C H
    hC hH hcνBounds hhazardBounds hcν hhazard (Γ.map Prod.snd)
  change (((PX.map ageCouplingRealTimeTrajectory).map
      (fun path => path t)).map Prod.snd) =
    (PY.map scalarAgeRealTimeTrajectory).map (fun path => path t)
  calc
    (((PX.map ageCouplingRealTimeTrajectory).map
        (fun path => path t)).map Prod.snd) =
      PX.map (fun path => (ageCouplingRealTimeAges path t).2) := by
        rw [Measure.map_map measurable_snd (measurable_pi_apply t),
          Measure.map_map
            (measurable_snd.comp (measurable_pi_apply t))
            measurable_ageCouplingRealTimeTrajectory]
        rfl
    _ = PY.map (fun path => scalarAgeRealTime path t) := by
      simpa [PX, PY] using
        (ageCouplingTrajectoryMeasureFrom_map_second_realTime
          cμ cν hazard C H hC hH hcμBounds hcνBounds hhazardBounds
            hcμ hcν hhazard Γ t)
    _ = (PY.map scalarAgeRealTimeTrajectory).map
        (fun path => path t) := by
      rw [Measure.map_map (measurable_pi_apply t)
        measurable_scalarAgeRealTimeTrajectory]
      rfl

/-- At the terminal time of a characteristic solution, the first coordinate
of the concrete common/excess coupling is literally its PDE density law.
The doubled uniformization bound disappears from the conclusion. -/
theorem ageCouplingFirstMarginal_eq_densityFromMeanPath_at_horizon
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho C H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBound : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    (cν : ℝ → ℝ)
    (hcνBounds : ∀ t, cν t ∈ Set.Icc (0 : ℝ) C)
    (hcν : Continuous cν)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓfirst :
      Γ.map Prod.fst =
        ageDensitySliceMeasure (fun a _time => initial a) 0) :
    ageCouplingFirstMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) cν hazard C H hC hH
          hmultiplierBound hcνBounds hhazardBound
          (continuous_meanPathFeedback hT M rho m) hcν hhazard Γ) T =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) T := by
  have h2C : 0 ≤ 2 * C := by positivity
  have hmultiplierDouble : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) (2 * C) := by
    intro t
    refine ⟨(hmultiplierBound t).1, ?_⟩
    nlinarith [(hmultiplierBound t).2]
  let Γμ : Measure ℝ := Γ.map Prod.fst
  have hfirst :=
    ageCouplingFirstMarginal_eq_scalarWithCouplingClock
      (meanPathFeedback hT M rho m) cν hazard C H hC hH
      hmultiplierBound hcνBounds hhazardBound
      (continuous_meanPathFeedback hT M rho m) hcν hhazard Γ T
  have hclock :=
    scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock_eq_doubledBound
      (meanPathFeedback hT M rho m) hazard C H hC hH
      hmultiplierBound hhazardBound
      (continuous_meanPathFeedback hT M rho m) hhazard h2C
      hmultiplierDouble Γμ
  have hpde :=
    scalarAgeRealTimeMarginal_eq_densityFromMeanPath_of_dominatingBound
      hT initial hazard hinitial hinitialCompact hinitialNonneg
      hinitialNegative hinitialMass hhazard M B rho (2 * C) H m hrho hM
      h2C hmultiplierDouble hhazardBound hfixed
  calc
    ageCouplingFirstMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) cν hazard C H hC hH
          hmultiplierBound hcνBounds hhazardBound
          (continuous_meanPathFeedback hT M rho m) hcν hhazard Γ) T =
      scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
          (meanPathFeedback hT M rho m) hazard C H hC hH
          hmultiplierBound hhazardBound
          (continuous_meanPathFeedback hT M rho m) hhazard Γμ) T := by
            simpa [Γμ] using hfirst
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) hazard (2 * C) H h2C hH
          hmultiplierDouble hhazardBound
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable Γμ) T := by rw [hclock]
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) hazard (2 * C) H h2C hH
          hmultiplierDouble hhazardBound
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable
          (ageDensitySliceMeasure (fun a _time => initial a) 0)) T := by
            rw [show Γμ =
              ageDensitySliceMeasure (fun a _time => initial a) 0 by
                exact hΓfirst]
    _ = ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) T := hpde

/-- Symmetric terminal-time identification for the second coordinate. -/
theorem ageCouplingSecondMarginal_eq_densityFromMeanPath_at_horizon
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho C H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBound : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    (cμ : ℝ → ℝ)
    (hcμBounds : ∀ t, cμ t ∈ Set.Icc (0 : ℝ) C)
    (hcμ : Continuous cμ)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓsecond :
      Γ.map Prod.snd =
        ageDensitySliceMeasure (fun a _time => initial a) 0) :
    ageCouplingSecondMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          cμ (meanPathFeedback hT M rho m) hazard C H hC hH
          hcμBounds hmultiplierBound hhazardBound
          hcμ (continuous_meanPathFeedback hT M rho m) hhazard Γ) T =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) T := by
  have h2C : 0 ≤ 2 * C := by positivity
  have hmultiplierDouble : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) (2 * C) := by
    intro t
    refine ⟨(hmultiplierBound t).1, ?_⟩
    nlinarith [(hmultiplierBound t).2]
  let Γν : Measure ℝ := Γ.map Prod.snd
  have hsecond :=
    ageCouplingSecondMarginal_eq_scalarWithCouplingClock
      cμ (meanPathFeedback hT M rho m) hazard C H hC hH
      hcμBounds hmultiplierBound hhazardBound
      hcμ (continuous_meanPathFeedback hT M rho m) hhazard Γ T
  have hclock :=
    scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock_eq_doubledBound
      (meanPathFeedback hT M rho m) hazard C H hC hH
      hmultiplierBound hhazardBound
      (continuous_meanPathFeedback hT M rho m) hhazard h2C
      hmultiplierDouble Γν
  have hpde :=
    scalarAgeRealTimeMarginal_eq_densityFromMeanPath_of_dominatingBound
      hT initial hazard hinitial hinitialCompact hinitialNonneg
      hinitialNegative hinitialMass hhazard M B rho (2 * C) H m hrho hM
      h2C hmultiplierDouble hhazardBound hfixed
  calc
    ageCouplingSecondMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          cμ (meanPathFeedback hT M rho m) hazard C H hC hH
          hcμBounds hmultiplierBound hhazardBound
          hcμ (continuous_meanPathFeedback hT M rho m) hhazard Γ) T =
      scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
          (meanPathFeedback hT M rho m) hazard C H hC hH
          hmultiplierBound hhazardBound
          (continuous_meanPathFeedback hT M rho m) hhazard Γν) T := by
            simpa [Γν] using hsecond
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) hazard (2 * C) H h2C hH
          hmultiplierDouble hhazardBound
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable Γν) T := by rw [hclock]
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) hazard (2 * C) H h2C hH
          hmultiplierDouble hhazardBound
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable
          (ageDensitySliceMeasure (fun a _time => initial a) 0)) T := by
            rw [show Γν =
              ageDensitySliceMeasure (fun a _time => initial a) 0 by
                exact hΓsecond]
    _ = ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) T := hpde

/-- The concrete common/excess process is a genuine coupling of two
nonlinear characteristic-density solutions at the terminal time. -/
theorem ageCouplingRealTimeMarginal_isDensityCoupling_at_horizon
    {T : ℝ} (hT : 0 ≤ T)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Continuous initialμ)
    (hinitialν : Continuous initialν)
    (hinitialμCompact : HasCompactSupport initialμ)
    (hinitialνCompact : HasCompactSupport initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (Mμ Mν : FiniteHorizonMeanPath T)
    (Bμ Bν rho C H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hMμ : IsBoundedNonnegativeMeanPath Mμ Bμ)
    (hMν : IsBoundedNonnegativeMeanPath Mν Bν)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t,
      meanPathFeedback hT Mμ rho m t ∈ Set.Icc (0 : ℝ) C)
    (hcνBounds : ∀ t,
      meanPathFeedback hT Mν rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixedμ : IsMeanCharacteristicFixedPoint hT initialμ hazard hinitialμ
      hinitialμCompact hhazard rho m Mμ)
    (hfixedν : IsMeanCharacteristicFixedPoint hT initialν hazard hinitialν
      hinitialνCompact hhazard rho m Mν)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓfirst :
      Γ.map Prod.fst =
        ageDensitySliceMeasure (fun a _time => initialμ a) 0)
    (hΓsecond :
      Γ.map Prod.snd =
        ageDensitySliceMeasure (fun a _time => initialν a) 0) :
    IsAgeCoupling
      (ageDensitySliceMeasure
        (densityFromMeanPath hT initialμ hazard Mμ rho m) T)
      (ageDensitySliceMeasure
        (densityFromMeanPath hT initialν hazard Mν rho m) T)
      (ageCouplingRealTimeMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT Mμ rho m)
          (meanPathFeedback hT Mν rho m)
          hazard C H hC hH hcμBounds hcνBounds hhazardBound
          (continuous_meanPathFeedback hT Mμ rho m)
          (continuous_meanPathFeedback hT Mν rho m)
          hhazard Γ) T) := by
  let P :=
    ageCouplingRealTimeTrajectoryMeasureFrom
      (meanPathFeedback hT Mμ rho m)
      (meanPathFeedback hT Mν rho m)
      hazard C H hC hH hcμBounds hcνBounds hhazardBound
      (continuous_meanPathFeedback hT Mμ rho m)
      (continuous_meanPathFeedback hT Mν rho m)
      hhazard Γ
  have hfirst :=
    ageCouplingFirstMarginal_eq_densityFromMeanPath_at_horizon
      hT initialμ hazard hinitialμ hinitialμCompact hinitialμNonneg
      hinitialμNegative hinitialμMass hhazard Mμ Bμ rho C H m hrho hMμ
      hC hH hcμBounds hhazardBound hfixedμ
      (meanPathFeedback hT Mν rho m) hcνBounds
      (continuous_meanPathFeedback hT Mν rho m) Γ hΓfirst
  have hsecond :=
    ageCouplingSecondMarginal_eq_densityFromMeanPath_at_horizon
      hT initialν hazard hinitialν hinitialνCompact hinitialνNonneg
      hinitialνNegative hinitialνMass hhazard Mν Bν rho C H m hrho hMν
      hC hH hcνBounds hhazardBound hfixedν
      (meanPathFeedback hT Mμ rho m) hcμBounds
      (continuous_meanPathFeedback hT Mμ rho m) Γ hΓsecond
  refine ⟨?_, ?_⟩
  · simpa [P, ageCouplingFirstMarginal] using hfirst
  · simpa [P, ageCouplingSecondMarginal] using hsecond

/-- Global form of feedback compatibility under horizon restriction: outside
the shorter interval, both sides use its endpoint projection. -/
theorem meanPathFeedback_restrictMeanPath_global
    {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) (t : ℝ) :
    meanPathFeedback hS (restrictMeanPath hS hST M) rho m t =
      meanPathFeedback hT M rho m (Set.projIcc 0 S hS t) := by
  let p : Set.Icc (0 : ℝ) S := Set.projIcc 0 S hS t
  calc
    meanPathFeedback hS (restrictMeanPath hS hST M) rho m t =
        meanPathFeedback hS (restrictMeanPath hS hST M) rho m p.1 := by
      unfold meanPathFeedback extendMeanPath
      dsimp [p]
      rw [Set.projIcc_of_mem hS (Set.projIcc 0 S hS t).2]
    _ = meanPathFeedback hT M rho m p.1 :=
      meanPathFeedback_restrictMeanPath hS hT hST M rho m p.2
    _ = meanPathFeedback hT M rho m (Set.projIcc 0 S hS t) := rfl

/-- Density-slice measures agree when their densities agree on the physical
age half-line at the selected time. -/
theorem ageDensitySliceMeasure_congr_of_eqOn_Ici
    (density₁ density₂ : ℝ → ℝ → ℝ) (t : ℝ)
    (heq : ∀ age ∈ Set.Ici (0 : ℝ),
      density₁ age t = density₂ age t) :
    ageDensitySliceMeasure density₁ t =
      ageDensitySliceMeasure density₂ t := by
  unfold ageDensitySliceMeasure
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
  rw [heq age hage]

/-- On one fixed master horizon, the first coordinate of the concrete
coupling equals the master characteristic-density slice at every
intermediate physical time. -/
theorem ageCouplingFirstMarginal_eq_densityFromMeanPath
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho C H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBound : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    (cν : ℝ → ℝ)
    (hcνBounds : ∀ t, cν t ∈ Set.Icc (0 : ℝ) C)
    (hcν : Continuous cν)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓfirst :
      Γ.map Prod.fst =
        ageDensitySliceMeasure (fun a _time => initial a) 0)
    (s : ℝ) (hs : 0 ≤ s) (hsT : s ≤ T) :
    ageCouplingFirstMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) cν hazard C H hC hH
          hmultiplierBound hcνBounds hhazardBound
          (continuous_meanPathFeedback hT M rho m) hcν hhazard Γ) s =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) s := by
  let MS : FiniteHorizonMeanPath s := restrictMeanPath hs hsT M
  let cT := meanPathFeedback hT M rho m
  let cS := meanPathFeedback hs MS rho m
  let Γμ : Measure ℝ := Γ.map Prod.fst
  letI : IsProbabilityMeasure Γμ :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have h2C : 0 ≤ 2 * C := by positivity
  have hcTDouble : ∀ t, cT t ∈ Set.Icc (0 : ℝ) (2 * C) := by
    intro t
    refine ⟨(hmultiplierBound t).1, ?_⟩
    dsimp [cT]
    nlinarith [(hmultiplierBound t).2]
  have hcSBound : ∀ t, cS t ∈ Set.Icc (0 : ℝ) C := by
    intro t
    have heqGlobal :=
      meanPathFeedback_restrictMeanPath_global hs hT hsT M rho m t
    change meanPathFeedback hs (restrictMeanPath hs hsT M) rho m t ∈
      Set.Icc (0 : ℝ) C
    rw [heqGlobal]
    exact hmultiplierBound (Set.projIcc 0 s hs t)
  have hcSDouble : ∀ t, cS t ∈ Set.Icc (0 : ℝ) (2 * C) := by
    intro t
    exact ⟨(hcSBound t).1, by nlinarith [(hcSBound t).2]⟩
  have hcEq : Set.EqOn cT cS (Set.Icc (0 : ℝ) s) := by
    intro t ht
    symm
    exact meanPathFeedback_restrictMeanPath hs hT hsT M rho m ht
  have hMS : IsBoundedNonnegativeMeanPath MS B := by
    exact boundedNonnegative_restrictMeanPath hs hsT M hM
  have hfixedS : IsMeanCharacteristicFixedPoint hs initial hazard hinitial
      hinitialCompact hhazard rho m MS := by
    exact meanCharacteristicFixedPoint_restrict hs hT hsT initial hazard
      hinitial hinitialCompact hhazard rho m M hfixed
  have hfirst :=
    ageCouplingFirstMarginal_eq_scalarWithCouplingClock
      cT cν hazard C H hC hH hmultiplierBound hcνBounds hhazardBound
      (continuous_meanPathFeedback hT M rho m) hcν hhazard Γ s
  have hclock :=
    scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock_eq_doubledBound
      cT hazard C H hC hH hmultiplierBound hhazardBound
      (continuous_meanPathFeedback hT M rho m) hhazard h2C hcTDouble Γμ
  have hlocal :=
    scalarAgeRealTimeMarginal_congr_of_multiplier_eqOn
      hs cT cS hazard
      (continuous_meanPathFeedback hT M rho m)
      (continuous_meanPathFeedback hs MS rho m) hhazard
      (2 * C) H h2C hH hcTDouble hcSDouble hhazardBound hcEq Γμ
  have hpde :=
    scalarAgeRealTimeMarginal_eq_densityFromMeanPath_of_dominatingBound
      hs initial hazard hinitial hinitialCompact hinitialNonneg
      hinitialNegative hinitialMass hhazard MS B rho (2 * C) H m hrho
      hMS h2C hcSDouble hhazardBound hfixedS
  have hdensity :
      ageDensitySliceMeasure
          (densityFromMeanPath hs initial hazard MS rho m) s =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initial hazard M rho m) s := by
    apply ageDensitySliceMeasure_congr_of_eqOn_Ici
    intro age hage
    exact densityFromMeanPath_restrictMeanPath hs hT hsT initial hazard M
      rho m age s hage ⟨hs, le_rfl⟩
  calc
    ageCouplingFirstMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          cT cν hazard C H hC hH hmultiplierBound hcνBounds
          hhazardBound (continuous_meanPathFeedback hT M rho m)
          hcν hhazard Γ) s =
      scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
          cT hazard C H hC hH hmultiplierBound hhazardBound
          (continuous_meanPathFeedback hT M rho m) hhazard Γμ) s := by
            simpa [cT, Γμ] using hfirst
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cT hazard (2 * C) H h2C hH hcTDouble hhazardBound
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable Γμ) s := by rw [hclock]
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cS hazard (2 * C) H h2C hH hcSDouble hhazardBound
          (continuous_meanPathFeedback hs MS rho m).measurable
          hhazard.measurable Γμ) s := hlocal
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cS hazard (2 * C) H h2C hH hcSDouble hhazardBound
          (continuous_meanPathFeedback hs MS rho m).measurable
          hhazard.measurable
          (ageDensitySliceMeasure (fun a _time => initial a) 0)) s := by
            rw [show Γμ =
              ageDensitySliceMeasure (fun a _time => initial a) 0 by
                exact hΓfirst]
    _ = ageDensitySliceMeasure
        (densityFromMeanPath hs initial hazard MS rho m) s := by
          simpa [cS] using hpde
    _ = ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) s := hdensity

/-- Symmetric all-intermediate-times identification for the second
coordinate of one fixed master-horizon coupling. -/
theorem ageCouplingSecondMarginal_eq_densityFromMeanPath
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho C H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBound : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    (cμ : ℝ → ℝ)
    (hcμBounds : ∀ t, cμ t ∈ Set.Icc (0 : ℝ) C)
    (hcμ : Continuous cμ)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓsecond :
      Γ.map Prod.snd =
        ageDensitySliceMeasure (fun a _time => initial a) 0)
    (s : ℝ) (hs : 0 ≤ s) (hsT : s ≤ T) :
    ageCouplingSecondMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          cμ (meanPathFeedback hT M rho m) hazard C H hC hH
          hcμBounds hmultiplierBound hhazardBound
          hcμ (continuous_meanPathFeedback hT M rho m) hhazard Γ) s =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) s := by
  let MS : FiniteHorizonMeanPath s := restrictMeanPath hs hsT M
  let cT := meanPathFeedback hT M rho m
  let cS := meanPathFeedback hs MS rho m
  let Γν : Measure ℝ := Γ.map Prod.snd
  letI : IsProbabilityMeasure Γν :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have h2C : 0 ≤ 2 * C := by positivity
  have hcTDouble : ∀ t, cT t ∈ Set.Icc (0 : ℝ) (2 * C) := by
    intro t
    refine ⟨(hmultiplierBound t).1, ?_⟩
    dsimp [cT]
    nlinarith [(hmultiplierBound t).2]
  have hcSBound : ∀ t, cS t ∈ Set.Icc (0 : ℝ) C := by
    intro t
    have heqGlobal :=
      meanPathFeedback_restrictMeanPath_global hs hT hsT M rho m t
    change meanPathFeedback hs (restrictMeanPath hs hsT M) rho m t ∈
      Set.Icc (0 : ℝ) C
    rw [heqGlobal]
    exact hmultiplierBound (Set.projIcc 0 s hs t)
  have hcSDouble : ∀ t, cS t ∈ Set.Icc (0 : ℝ) (2 * C) := by
    intro t
    exact ⟨(hcSBound t).1, by nlinarith [(hcSBound t).2]⟩
  have hcEq : Set.EqOn cT cS (Set.Icc (0 : ℝ) s) := by
    intro t ht
    symm
    exact meanPathFeedback_restrictMeanPath hs hT hsT M rho m ht
  have hMS : IsBoundedNonnegativeMeanPath MS B :=
    boundedNonnegative_restrictMeanPath hs hsT M hM
  have hfixedS : IsMeanCharacteristicFixedPoint hs initial hazard hinitial
      hinitialCompact hhazard rho m MS :=
    meanCharacteristicFixedPoint_restrict hs hT hsT initial hazard
      hinitial hinitialCompact hhazard rho m M hfixed
  have hsecond :=
    ageCouplingSecondMarginal_eq_scalarWithCouplingClock
      cμ cT hazard C H hC hH hcμBounds hmultiplierBound hhazardBound
      hcμ (continuous_meanPathFeedback hT M rho m) hhazard Γ s
  have hclock :=
    scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock_eq_doubledBound
      cT hazard C H hC hH hmultiplierBound hhazardBound
      (continuous_meanPathFeedback hT M rho m) hhazard h2C hcTDouble Γν
  have hlocal :=
    scalarAgeRealTimeMarginal_congr_of_multiplier_eqOn
      hs cT cS hazard
      (continuous_meanPathFeedback hT M rho m)
      (continuous_meanPathFeedback hs MS rho m) hhazard
      (2 * C) H h2C hH hcTDouble hcSDouble hhazardBound hcEq Γν
  have hpde :=
    scalarAgeRealTimeMarginal_eq_densityFromMeanPath_of_dominatingBound
      hs initial hazard hinitial hinitialCompact hinitialNonneg
      hinitialNegative hinitialMass hhazard MS B rho (2 * C) H m hrho
      hMS h2C hcSDouble hhazardBound hfixedS
  have hdensity :
      ageDensitySliceMeasure
          (densityFromMeanPath hs initial hazard MS rho m) s =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initial hazard M rho m) s := by
    apply ageDensitySliceMeasure_congr_of_eqOn_Ici
    intro age hage
    exact densityFromMeanPath_restrictMeanPath hs hT hsT initial hazard M
      rho m age s hage ⟨hs, le_rfl⟩
  calc
    ageCouplingSecondMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          cμ cT hazard C H hC hH hcμBounds hmultiplierBound
          hhazardBound hcμ (continuous_meanPathFeedback hT M rho m)
          hhazard Γ) s =
      scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
          cT hazard C H hC hH hmultiplierBound hhazardBound
          (continuous_meanPathFeedback hT M rho m) hhazard Γν) s := by
            simpa [cT, Γν] using hsecond
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cT hazard (2 * C) H h2C hH hcTDouble hhazardBound
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable Γν) s := by rw [hclock]
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cS hazard (2 * C) H h2C hH hcSDouble hhazardBound
          (continuous_meanPathFeedback hs MS rho m).measurable
          hhazard.measurable Γν) s := hlocal
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cS hazard (2 * C) H h2C hH hcSDouble hhazardBound
          (continuous_meanPathFeedback hs MS rho m).measurable
          hhazard.measurable
          (ageDensitySliceMeasure (fun a _time => initial a) 0)) s := by
            rw [show Γν =
              ageDensitySliceMeasure (fun a _time => initial a) 0 by
                exact hΓsecond]
    _ = ageDensitySliceMeasure
        (densityFromMeanPath hs initial hazard MS rho m) s := by
          simpa [cS] using hpde
    _ = ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) s := hdensity

/-- All-intermediate-times first-coordinate identification for an integrable,
possibly noncompact initial density. -/
theorem ageCouplingFirstMarginal_eq_densityFromMeanPath_of_integrable
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho C H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBound : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    (cν : ℝ → ℝ)
    (hcνBounds : ∀ t, cν t ∈ Set.Icc (0 : ℝ) C)
    (hcν : Continuous cν)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓfirst :
      Γ.map Prod.fst =
        ageDensitySliceMeasure (fun a _time => initial a) 0)
    (s : ℝ) (hs : 0 ≤ s) (hsT : s ≤ T) :
    ageCouplingFirstMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) cν hazard C H hC hH
          hmultiplierBound hcνBounds hhazardBound
          (continuous_meanPathFeedback hT M rho m) hcν hhazard Γ) s =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) s := by
  let MS : FiniteHorizonMeanPath s := restrictMeanPath hs hsT M
  let cT := meanPathFeedback hT M rho m
  let cS := meanPathFeedback hs MS rho m
  let Γμ : Measure ℝ := Γ.map Prod.fst
  letI : IsProbabilityMeasure Γμ :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have h2C : 0 ≤ 2 * C := by positivity
  have hcTDouble : ∀ t, cT t ∈ Set.Icc (0 : ℝ) (2 * C) := by
    intro t
    refine ⟨(hmultiplierBound t).1, ?_⟩
    dsimp [cT]
    nlinarith [(hmultiplierBound t).2]
  have hcSBound : ∀ t, cS t ∈ Set.Icc (0 : ℝ) C := by
    intro t
    have heqGlobal :=
      meanPathFeedback_restrictMeanPath_global hs hT hsT M rho m t
    change meanPathFeedback hs (restrictMeanPath hs hsT M) rho m t ∈
      Set.Icc (0 : ℝ) C
    rw [heqGlobal]
    exact hmultiplierBound (Set.projIcc 0 s hs t)
  have hcSDouble : ∀ t, cS t ∈ Set.Icc (0 : ℝ) (2 * C) := by
    intro t
    exact ⟨(hcSBound t).1, by nlinarith [(hcSBound t).2]⟩
  have hcEq : Set.EqOn cT cS (Set.Icc (0 : ℝ) s) := by
    intro t ht
    symm
    exact meanPathFeedback_restrictMeanPath hs hT hsT M rho m ht
  have hMS : IsBoundedNonnegativeMeanPath MS B :=
    boundedNonnegative_restrictMeanPath hs hsT M hM
  have hfixedS : IsMeanCharacteristicEquation hs initial hazard rho m MS :=
    meanCharacteristicEquation_restrict hs hT hsT initial hazard rho m M hfixed
  have hfirst :=
    ageCouplingFirstMarginal_eq_scalarWithCouplingClock
      cT cν hazard C H hC hH hmultiplierBound hcνBounds hhazardBound
      (continuous_meanPathFeedback hT M rho m) hcν hhazard Γ s
  have hclock :=
    scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock_eq_doubledBound
      cT hazard C H hC hH hmultiplierBound hhazardBound
      (continuous_meanPathFeedback hT M rho m) hhazard h2C hcTDouble Γμ
  have hlocal :=
    scalarAgeRealTimeMarginal_congr_of_multiplier_eqOn
      hs cT cS hazard
      (continuous_meanPathFeedback hT M rho m)
      (continuous_meanPathFeedback hs MS rho m) hhazard
      (2 * C) H h2C hH hcTDouble hcSDouble hhazardBound hcEq Γμ
  have hpde :=
    scalarAgeRealTimeMarginal_eq_densityFromMeanPath_of_integrable_dominatingBound
      hs initial hazard hinitial hinitialNonneg hinitialNegative hinitialMass
      hhazard MS B rho (2 * C) H m hrho hMS h2C hcSDouble hhazardBound hfixedS
  have hdensity :
      ageDensitySliceMeasure
          (densityFromMeanPath hs initial hazard MS rho m) s =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initial hazard M rho m) s := by
    apply ageDensitySliceMeasure_congr_of_eqOn_Ici
    intro age hage
    exact densityFromMeanPath_restrictMeanPath hs hT hsT initial hazard M
      rho m age s hage ⟨hs, le_rfl⟩
  calc
    ageCouplingFirstMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          cT cν hazard C H hC hH hmultiplierBound hcνBounds
          hhazardBound (continuous_meanPathFeedback hT M rho m)
          hcν hhazard Γ) s =
      scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
          cT hazard C H hC hH hmultiplierBound hhazardBound
          (continuous_meanPathFeedback hT M rho m) hhazard Γμ) s := by
            simpa [cT, Γμ] using hfirst
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cT hazard (2 * C) H h2C hH hcTDouble hhazardBound
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable Γμ) s := by rw [hclock]
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cS hazard (2 * C) H h2C hH hcSDouble hhazardBound
          (continuous_meanPathFeedback hs MS rho m).measurable
          hhazard.measurable Γμ) s := hlocal
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cS hazard (2 * C) H h2C hH hcSDouble hhazardBound
          (continuous_meanPathFeedback hs MS rho m).measurable
          hhazard.measurable
          (ageDensitySliceMeasure (fun a _time => initial a) 0)) s := by
            rw [show Γμ =
              ageDensitySliceMeasure (fun a _time => initial a) 0 by
                exact hΓfirst]
    _ = ageDensitySliceMeasure
        (densityFromMeanPath hs initial hazard MS rho m) s := by
          simpa [cS] using hpde
    _ = ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) s := hdensity

/-- Symmetric integrable-data identification for the second coordinate. -/
theorem ageCouplingSecondMarginal_eq_densityFromMeanPath_of_integrable
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho C H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplierBound : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    (cμ : ℝ → ℝ)
    (hcμBounds : ∀ t, cμ t ∈ Set.Icc (0 : ℝ) C)
    (hcμ : Continuous cμ)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓsecond :
      Γ.map Prod.snd =
        ageDensitySliceMeasure (fun a _time => initial a) 0)
    (s : ℝ) (hs : 0 ≤ s) (hsT : s ≤ T) :
    ageCouplingSecondMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          cμ (meanPathFeedback hT M rho m) hazard C H hC hH
          hcμBounds hmultiplierBound hhazardBound
          hcμ (continuous_meanPathFeedback hT M rho m) hhazard Γ) s =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) s := by
  let MS : FiniteHorizonMeanPath s := restrictMeanPath hs hsT M
  let cT := meanPathFeedback hT M rho m
  let cS := meanPathFeedback hs MS rho m
  let Γν : Measure ℝ := Γ.map Prod.snd
  letI : IsProbabilityMeasure Γν :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have h2C : 0 ≤ 2 * C := by positivity
  have hcTDouble : ∀ t, cT t ∈ Set.Icc (0 : ℝ) (2 * C) := by
    intro t
    refine ⟨(hmultiplierBound t).1, ?_⟩
    dsimp [cT]
    nlinarith [(hmultiplierBound t).2]
  have hcSBound : ∀ t, cS t ∈ Set.Icc (0 : ℝ) C := by
    intro t
    have heqGlobal :=
      meanPathFeedback_restrictMeanPath_global hs hT hsT M rho m t
    change meanPathFeedback hs (restrictMeanPath hs hsT M) rho m t ∈
      Set.Icc (0 : ℝ) C
    rw [heqGlobal]
    exact hmultiplierBound (Set.projIcc 0 s hs t)
  have hcSDouble : ∀ t, cS t ∈ Set.Icc (0 : ℝ) (2 * C) := by
    intro t
    exact ⟨(hcSBound t).1, by nlinarith [(hcSBound t).2]⟩
  have hcEq : Set.EqOn cT cS (Set.Icc (0 : ℝ) s) := by
    intro t ht
    symm
    exact meanPathFeedback_restrictMeanPath hs hT hsT M rho m ht
  have hMS : IsBoundedNonnegativeMeanPath MS B :=
    boundedNonnegative_restrictMeanPath hs hsT M hM
  have hfixedS : IsMeanCharacteristicEquation hs initial hazard rho m MS :=
    meanCharacteristicEquation_restrict hs hT hsT initial hazard rho m M hfixed
  have hsecond :=
    ageCouplingSecondMarginal_eq_scalarWithCouplingClock
      cμ cT hazard C H hC hH hcμBounds hmultiplierBound hhazardBound
      hcμ (continuous_meanPathFeedback hT M rho m) hhazard Γ s
  have hclock :=
    scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock_eq_doubledBound
      cT hazard C H hC hH hmultiplierBound hhazardBound
      (continuous_meanPathFeedback hT M rho m) hhazard h2C hcTDouble Γν
  have hlocal :=
    scalarAgeRealTimeMarginal_congr_of_multiplier_eqOn
      hs cT cS hazard
      (continuous_meanPathFeedback hT M rho m)
      (continuous_meanPathFeedback hs MS rho m) hhazard
      (2 * C) H h2C hH hcTDouble hcSDouble hhazardBound hcEq Γν
  have hpde :=
    scalarAgeRealTimeMarginal_eq_densityFromMeanPath_of_integrable_dominatingBound
      hs initial hazard hinitial hinitialNonneg hinitialNegative hinitialMass
      hhazard MS B rho (2 * C) H m hrho hMS h2C hcSDouble hhazardBound hfixedS
  have hdensity :
      ageDensitySliceMeasure
          (densityFromMeanPath hs initial hazard MS rho m) s =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initial hazard M rho m) s := by
    apply ageDensitySliceMeasure_congr_of_eqOn_Ici
    intro age hage
    exact densityFromMeanPath_restrictMeanPath hs hT hsT initial hazard M
      rho m age s hage ⟨hs, le_rfl⟩
  calc
    ageCouplingSecondMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom
          cμ cT hazard C H hC hH hcμBounds hmultiplierBound
          hhazardBound hcμ (continuous_meanPathFeedback hT M rho m)
          hhazard Γ) s =
      scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFromWithCouplingClock
          cT hazard C H hC hH hmultiplierBound hhazardBound
          (continuous_meanPathFeedback hT M rho m) hhazard Γν) s := by
            simpa [cT, Γν] using hsecond
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cT hazard (2 * C) H h2C hH hcTDouble hhazardBound
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable Γν) s := by rw [hclock]
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cS hazard (2 * C) H h2C hH hcSDouble hhazardBound
          (continuous_meanPathFeedback hs MS rho m).measurable
          hhazard.measurable Γν) s := hlocal
    _ = scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          cS hazard (2 * C) H h2C hH hcSDouble hhazardBound
          (continuous_meanPathFeedback hs MS rho m).measurable
          hhazard.measurable
          (ageDensitySliceMeasure (fun a _time => initial a) 0)) s := by
            rw [show Γν =
              ageDensitySliceMeasure (fun a _time => initial a) 0 by
                exact hΓsecond]
    _ = ageDensitySliceMeasure
        (densityFromMeanPath hs initial hazard MS rho m) s := by
          simpa [cS] using hpde
    _ = ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) s := hdensity

/-- On a fixed master horizon, the one constructed common/excess process is
a genuine coupling of the two characteristic-density laws at every time. -/
theorem ageCouplingRealTimeMarginal_isDensityCoupling
    {T : ℝ} (hT : 0 ≤ T)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Continuous initialμ)
    (hinitialν : Continuous initialν)
    (hinitialμCompact : HasCompactSupport initialμ)
    (hinitialνCompact : HasCompactSupport initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (Mμ Mν : FiniteHorizonMeanPath T)
    (Bμ Bν rho C H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hMμ : IsBoundedNonnegativeMeanPath Mμ Bμ)
    (hMν : IsBoundedNonnegativeMeanPath Mν Bν)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t,
      meanPathFeedback hT Mμ rho m t ∈ Set.Icc (0 : ℝ) C)
    (hcνBounds : ∀ t,
      meanPathFeedback hT Mν rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixedμ : IsMeanCharacteristicFixedPoint hT initialμ hazard hinitialμ
      hinitialμCompact hhazard rho m Mμ)
    (hfixedν : IsMeanCharacteristicFixedPoint hT initialν hazard hinitialν
      hinitialνCompact hhazard rho m Mν)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓfirst :
      Γ.map Prod.fst =
        ageDensitySliceMeasure (fun a _time => initialμ a) 0)
    (hΓsecond :
      Γ.map Prod.snd =
        ageDensitySliceMeasure (fun a _time => initialν a) 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      IsAgeCoupling
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialμ hazard Mμ rho m) s)
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialν hazard Mν rho m) s)
        (ageCouplingRealTimeMarginal
          (ageCouplingRealTimeTrajectoryMeasureFrom
            (meanPathFeedback hT Mμ rho m)
            (meanPathFeedback hT Mν rho m)
            hazard C H hC hH hcμBounds hcνBounds hhazardBound
            (continuous_meanPathFeedback hT Mμ rho m)
            (continuous_meanPathFeedback hT Mν rho m)
            hhazard Γ) s) := by
  intro s hs
  let P :=
    ageCouplingRealTimeTrajectoryMeasureFrom
      (meanPathFeedback hT Mμ rho m)
      (meanPathFeedback hT Mν rho m)
      hazard C H hC hH hcμBounds hcνBounds hhazardBound
      (continuous_meanPathFeedback hT Mμ rho m)
      (continuous_meanPathFeedback hT Mν rho m)
      hhazard Γ
  have hfirst :=
    ageCouplingFirstMarginal_eq_densityFromMeanPath
      hT initialμ hazard hinitialμ hinitialμCompact hinitialμNonneg
      hinitialμNegative hinitialμMass hhazard Mμ Bμ rho C H m hrho hMμ
      hC hH hcμBounds hhazardBound hfixedμ
      (meanPathFeedback hT Mν rho m) hcνBounds
      (continuous_meanPathFeedback hT Mν rho m) Γ hΓfirst
      s hs.1 hs.2
  have hsecond :=
    ageCouplingSecondMarginal_eq_densityFromMeanPath
      hT initialν hazard hinitialν hinitialνCompact hinitialνNonneg
      hinitialνNegative hinitialνMass hhazard Mν Bν rho C H m hrho hMν
      hC hH hcνBounds hhazardBound hfixedν
      (meanPathFeedback hT Mμ rho m) hcμBounds
      (continuous_meanPathFeedback hT Mμ rho m) Γ hΓsecond
      s hs.1 hs.2
  refine ⟨?_, ?_⟩
  · simpa [P, ageCouplingFirstMarginal] using hfirst
  · simpa [P, ageCouplingSecondMarginal] using hsecond

/-- Integrable-data all-times coupling identification on one fixed master
horizon. -/
theorem ageCouplingRealTimeMarginal_isDensityCoupling_of_integrable
    {T : ℝ} (hT : 0 ≤ T)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Integrable initialμ)
    (hinitialν : Integrable initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (Mμ Mν : FiniteHorizonMeanPath T)
    (Bμ Bν rho C H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hMμ : IsBoundedNonnegativeMeanPath Mμ Bμ)
    (hMν : IsBoundedNonnegativeMeanPath Mν Bν)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t,
      meanPathFeedback hT Mμ rho m t ∈ Set.Icc (0 : ℝ) C)
    (hcνBounds : ∀ t,
      meanPathFeedback hT Mν rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixedμ : IsMeanCharacteristicEquation hT initialμ hazard rho m Mμ)
    (hfixedν : IsMeanCharacteristicEquation hT initialν hazard rho m Mν)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓfirst :
      Γ.map Prod.fst =
        ageDensitySliceMeasure (fun a _time => initialμ a) 0)
    (hΓsecond :
      Γ.map Prod.snd =
        ageDensitySliceMeasure (fun a _time => initialν a) 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      IsAgeCoupling
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialμ hazard Mμ rho m) s)
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialν hazard Mν rho m) s)
        (ageCouplingRealTimeMarginal
          (ageCouplingRealTimeTrajectoryMeasureFrom
            (meanPathFeedback hT Mμ rho m)
            (meanPathFeedback hT Mν rho m)
            hazard C H hC hH hcμBounds hcνBounds hhazardBound
            (continuous_meanPathFeedback hT Mμ rho m)
            (continuous_meanPathFeedback hT Mν rho m)
            hhazard Γ) s) := by
  intro s hs
  let P :=
    ageCouplingRealTimeTrajectoryMeasureFrom
      (meanPathFeedback hT Mμ rho m)
      (meanPathFeedback hT Mν rho m)
      hazard C H hC hH hcμBounds hcνBounds hhazardBound
      (continuous_meanPathFeedback hT Mμ rho m)
      (continuous_meanPathFeedback hT Mν rho m)
      hhazard Γ
  have hfirst :=
    ageCouplingFirstMarginal_eq_densityFromMeanPath_of_integrable
      hT initialμ hazard hinitialμ hinitialμNonneg hinitialμNegative
      hinitialμMass hhazard Mμ Bμ rho C H m hrho hMμ hC hH hcμBounds
      hhazardBound hfixedμ (meanPathFeedback hT Mν rho m) hcνBounds
      (continuous_meanPathFeedback hT Mν rho m) Γ hΓfirst s hs.1 hs.2
  have hsecond :=
    ageCouplingSecondMarginal_eq_densityFromMeanPath_of_integrable
      hT initialν hazard hinitialν hinitialνNonneg hinitialνNegative
      hinitialνMass hhazard Mν Bν rho C H m hrho hMν hC hH hcνBounds
      hhazardBound hfixedν (meanPathFeedback hT Mμ rho m) hcμBounds
      (continuous_meanPathFeedback hT Mμ rho m) Γ hΓsecond s hs.1 hs.2
  refine ⟨?_, ?_⟩
  · simpa [P, ageCouplingFirstMarginal] using hfirst
  · simpa [P, ageCouplingSecondMarginal] using hsecond

/-- Integration of the hazard against a characteristic density measure
recovers the fixed-point mean path. -/
theorem integral_hazard_ageDensitySliceMeasure_eq_fixedPoint
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ age, hazard age
        ∂ageDensitySliceMeasure
          (densityFromMeanPath hT initial hazard M rho m) t) =
      extendMeanPath hT M t := by
  let density := densityFromMeanPath hT initial hazard M rho m
  have hdensitySlice : IsProbabilityDensitySlice density t :=
    densityFromMeanPath_isProbabilityDensitySlice hT initial hazard hinitial
      hinitialCompact hinitialNonneg hinitialNegative hinitialMass hhazard M
      B rho H m hrho hM (fun age _hage => hhazardBound age) hfixed ht
  calc
    (∫ age, hazard age ∂ageDensitySliceMeasure density t) =
        ∫ age in Set.Ici (0 : ℝ), hazard age * density age t := by
      exact integral_ageDensitySliceMeasure density t
        hdensitySlice.1.aemeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
          exact hdensitySlice.2.1 age hage) hazard
    _ = bareMean hazard density t := rfl
    _ = extendMeanPath hT M t :=
      bareMean_densityFromMeanPath_eq_fixedPoint hT initial hazard hinitial
        hinitialCompact hinitialNegative hhazard M rho m hfixed ht

/-- Integrable-data version of hazard-mean recovery. -/
theorem integral_hazard_ageDensitySliceMeasure_eq_equation_of_integrable
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ age, hazard age
        ∂ageDensitySliceMeasure
          (densityFromMeanPath hT initial hazard M rho m) t) =
      extendMeanPath hT M t := by
  let density := densityFromMeanPath hT initial hazard M rho m
  have hdensitySlice : IsProbabilityDensitySlice density t :=
    densityFromMeanPath_isProbabilityDensitySlice_of_integrable hT initial
      hazard hinitial hinitialNonneg hinitialNegative hinitialMass hhazard M
      B rho H m hrho hM (fun age _hage => hhazardBound age) hfixed ht
  calc
    (∫ age, hazard age ∂ageDensitySliceMeasure density t) =
        ∫ age in Set.Ici (0 : ℝ), hazard age * density age t := by
      exact integral_ageDensitySliceMeasure density t
        hdensitySlice.1.aemeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
          exact hdensitySlice.2.1 age hage) hazard
    _ = bareMean hazard density t := rfl
    _ = extendMeanPath hT M t :=
      bareMean_densityFromMeanPath_eq_equation_of_integrable hT initial hazard
        hinitial hinitialNonneg hinitialNegative hhazard M B rho H m hrho hM
        (fun age _hage => hhazardBound age) hfixed ht

/-- Fully instantiated finite-horizon nonlinear PDE contraction from one
concrete initial coupling.  All stochastic coupling and marginal semantics
are discharged by the constructed common/excess process. -/
theorem boundedAgeWasserstein_density_decay_of_initialCoupling
    {T : ℝ} (hT : 0 ≤ T)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Continuous initialμ)
    (hinitialν : Continuous initialν)
    (hinitialμCompact : HasCompactSupport initialμ)
    (hinitialνCompact : HasCompactSupport initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (Mμ Mν : FiniteHorizonMeanPath T)
    (Bμ Bν rho C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hMμ : IsBoundedNonnegativeMeanPath Mμ Bμ)
    (hMν : IsBoundedNonnegativeMeanPath Mν Bν)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hcμBounds : ∀ t,
      meanPathFeedback hT Mμ rho m t ∈ Set.Icc (0 : ℝ) C)
    (hcνBounds : ∀ t,
      meanPathFeedback hT Mν rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardBounds : ∀ age, hazard age ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hfixedμ : IsMeanCharacteristicFixedPoint hT initialμ hazard hinitialμ
      hinitialμCompact hhazard rho m Mμ)
    (hfixedν : IsMeanCharacteristicFixedPoint hT initialν hazard hinitialν
      hinitialνCompact hhazard rho m Mν)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓfirst :
      Γ.map Prod.fst =
        ageDensitySliceMeasure (fun a _time => initialμ a) 0)
    (hΓsecond :
      Γ.map Prod.snd =
        ageDensitySliceMeasure (fun a _time => initialν a) 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialμ hazard Mμ rho m) t)
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialν hazard Mν rho m) t) ≤
      Real.exp
        (-nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
        ageCouplingCost η Γ := by
  let cμ := meanPathFeedback hT Mμ rho m
  let cν := meanPathFeedback hT Mν rho m
  have hhazardBounds' : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H := by
    intro age
    exact ⟨hhminus.trans (hhazardBounds age).1,
      (le_abs_self (hazard age)).trans (hhazardAbs age)⟩
  let P :=
    ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds'
      (continuous_meanPathFeedback hT Mμ rho m)
      (continuous_meanPathFeedback hT Mν rho m) hhazard Γ
  have hcoordinate :
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        IsAgeCoupling
          (ageDensitySliceMeasure
            (densityFromMeanPath hT initialμ hazard Mμ rho m) t)
          (ageDensitySliceMeasure
            (densityFromMeanPath hT initialν hazard Mν rho m) t)
          (ageCouplingRealTimeMarginal P t) := by
    simpa [P, cμ, cν] using
      (ageCouplingRealTimeMarginal_isDensityCoupling
        hT initialμ initialν hazard hinitialμ hinitialν
        hinitialμCompact hinitialνCompact hinitialμNonneg hinitialνNonneg
        hinitialμNegative hinitialνNegative hinitialμMass hinitialνMass
        hhazard Mμ Mν Bμ Bν rho C H m hrho hMμ hMν hC hH
        hcμBounds hcνBounds hhazardBounds' hfixedμ hfixedν Γ
        hΓfirst hΓsecond)
  have hcμSelf : ∀ t ∈ Set.Icc (0 : ℝ) T,
      cμ t = feedbackPower rho (m - 1)
        (∫ age, hazard age ∂ageCouplingFirstMarginal P t) := by
    intro t ht
    have hfirst : ageCouplingFirstMarginal P t =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initialμ hazard Mμ rho m) t := by
      exact (hcoordinate t ht).1
    rw [hfirst,
      integral_hazard_ageDensitySliceMeasure_eq_fixedPoint
        hT initialμ hazard hinitialμ hinitialμCompact hinitialμNonneg
        hinitialμNegative hinitialμMass hhazard Mμ Bμ rho H m hrho hMμ
        hhazardBounds' hfixedμ t ht]
    rfl
  have hcνSelf : ∀ t ∈ Set.Icc (0 : ℝ) T,
      cν t = feedbackPower rho (m - 1)
        (∫ age, hazard age ∂ageCouplingSecondMarginal P t) := by
    intro t ht
    have hsecond : ageCouplingSecondMarginal P t =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initialν hazard Mν rho m) t := by
      exact (hcoordinate t ht).2
    rw [hsecond,
      integral_hazard_ageDensitySliceMeasure_eq_fixedPoint
        hT initialν hazard hinitialν hinitialνCompact hinitialνNonneg
        hinitialνNegative hinitialνMass hhazard Mν Bν rho H m hrho hMν
        hhazardBounds' hfixedν t ht]
    rfl
  have hdecay :=
    boundedAgeWasserstein_decay_of_constructed_nonlinearCoupling
      η rho hminus hplus ell chi H C T (m - 1)
      hazard cμ cν Γ hη hrho hhminus hhplus hgap hC hH
      hhazard (continuous_meanPathFeedback hT Mμ rho m)
      (continuous_meanPathFeedback hT Mν rho m)
      hhazardAbs hhazardBounds hcμBounds hcνBounds hmetric hexcess
      hcμSelf hcνSelf
  intro t ht
  have hfirst := (hcoordinate t ht).1
  have hsecond := (hcoordinate t ht).2
  have htDecay := hdecay t ht
  change boundedAgeWasserstein η
      (ageCouplingFirstMarginal P t)
      (ageCouplingSecondMarginal P t) ≤ _ at htDecay
  unfold ageCouplingFirstMarginal ageCouplingSecondMarginal at htDecay
  rw [hfirst, hsecond] at htDecay
  exact htDecay

/-- Exact finite-horizon Wasserstein contraction for two characteristic
nonlinear age-PDE solutions.  The right-hand side contains the Wasserstein
distance of the initial laws themselves: the concrete-coupling estimate is
optimized over arbitrarily near-minimizing initial couplings, so no optimal
transport-plan existence theorem is needed. -/
theorem boundedAgeWasserstein_density_decay
    {T : ℝ} (hT : 0 ≤ T)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Continuous initialμ)
    (hinitialν : Continuous initialν)
    (hinitialμCompact : HasCompactSupport initialμ)
    (hinitialνCompact : HasCompactSupport initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (Mμ Mν : FiniteHorizonMeanPath T)
    (Bμ Bν rho C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hMμ : IsBoundedNonnegativeMeanPath Mμ Bμ)
    (hMν : IsBoundedNonnegativeMeanPath Mν Bν)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hcμBounds : ∀ t,
      meanPathFeedback hT Mμ rho m t ∈ Set.Icc (0 : ℝ) C)
    (hcνBounds : ∀ t,
      meanPathFeedback hT Mν rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardBounds : ∀ age, hazard age ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hfixedμ : IsMeanCharacteristicFixedPoint hT initialμ hazard hinitialμ
      hinitialμCompact hhazard rho m Mμ)
    (hfixedν : IsMeanCharacteristicFixedPoint hT initialν hazard hinitialν
      hinitialνCompact hhazard rho m Mν) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialμ hazard Mμ rho m) t)
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialν hazard Mν rho m) t) ≤
      Real.exp
        (-nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => initialμ a) 0)
          (ageDensitySliceMeasure (fun a _time => initialν a) 0) := by
  have hinitialμIntegrable : Integrable initialμ :=
    hinitialμ.integrable_of_hasCompactSupport hinitialμCompact
  have hinitialνIntegrable : Integrable initialν :=
    hinitialν.integrable_of_hasCompactSupport hinitialνCompact
  have hinitialμSlice :
      IsProbabilityDensitySlice (fun a _time => initialμ a) 0 := by
    refine ⟨hinitialμIntegrable.integrableOn, ?_, ?_⟩
    · intro age _hage
      exact hinitialμNonneg age
    · calc
        (∫ age in Set.Ici (0 : ℝ), initialμ age) =
            ∫ age : ℝ, initialμ age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          exact hinitialμNegative age
            (lt_of_not_ge fun hage0 => hage hage0)
        _ = 1 := hinitialμMass
  have hinitialνSlice :
      IsProbabilityDensitySlice (fun a _time => initialν a) 0 := by
    refine ⟨hinitialνIntegrable.integrableOn, ?_, ?_⟩
    · intro age _hage
      exact hinitialνNonneg age
    · calc
        (∫ age in Set.Ici (0 : ℝ), initialν age) =
            ∫ age : ℝ, initialν age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          exact hinitialνNegative age
            (lt_of_not_ge fun hage0 => hage hage0)
        _ = 1 := hinitialνMass
  letI : IsProbabilityMeasure
      (ageDensitySliceMeasure (fun a _time => initialμ a) 0) :=
    ageDensitySliceMeasure_isProbability _ _ hinitialμSlice
  letI : IsProbabilityMeasure
      (ageDensitySliceMeasure (fun a _time => initialν a) 0) :=
    ageDensitySliceMeasure_isProbability _ _ hinitialνSlice
  intro t ht
  apply boundedAgeWasserstein_bound_of_all_initial_couplings
  intro Γ hΓ
  letI : IsProbabilityMeasure Γ := ⟨hΓ.2⟩
  exact boundedAgeWasserstein_density_decay_of_initialCoupling
    hT initialμ initialν hazard hinitialμ hinitialν
    hinitialμCompact hinitialνCompact hinitialμNonneg hinitialνNonneg
    hinitialμNegative hinitialνNegative hinitialμMass hinitialνMass
    hhazard Mμ Mν Bμ Bν rho C H η hminus hplus ell chi m hrho
    hMμ hMν hC hH hη hhminus hhplus hgap hcμBounds hcνBounds
    hhazardAbs hhazardBounds hmetric hexcess hfixedμ hfixedν Γ
    hΓ.1.1 hΓ.1.2 t ht

/-- Concrete-coupling nonlinear PDE contraction for integrable, possibly
noncompact initial densities. -/
theorem boundedAgeWasserstein_density_decay_of_integrable_initialCoupling
    {T : ℝ} (hT : 0 ≤ T)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Integrable initialμ)
    (hinitialν : Integrable initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (Mμ Mν : FiniteHorizonMeanPath T)
    (Bμ Bν rho C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hMμ : IsBoundedNonnegativeMeanPath Mμ Bμ)
    (hMν : IsBoundedNonnegativeMeanPath Mν Bν)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hcμBounds : ∀ t,
      meanPathFeedback hT Mμ rho m t ∈ Set.Icc (0 : ℝ) C)
    (hcνBounds : ∀ t,
      meanPathFeedback hT Mν rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardBounds : ∀ age, hazard age ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hfixedμ : IsMeanCharacteristicEquation hT initialμ hazard rho m Mμ)
    (hfixedν : IsMeanCharacteristicEquation hT initialν hazard rho m Mν)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓfirst :
      Γ.map Prod.fst =
        ageDensitySliceMeasure (fun a _time => initialμ a) 0)
    (hΓsecond :
      Γ.map Prod.snd =
        ageDensitySliceMeasure (fun a _time => initialν a) 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialμ hazard Mμ rho m) t)
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialν hazard Mν rho m) t) ≤
      Real.exp
        (-nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
        ageCouplingCost η Γ := by
  let cμ := meanPathFeedback hT Mμ rho m
  let cν := meanPathFeedback hT Mν rho m
  have hhazardBounds' : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H := by
    intro age
    exact ⟨hhminus.trans (hhazardBounds age).1,
      (le_abs_self (hazard age)).trans (hhazardAbs age)⟩
  let P :=
    ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds'
      (continuous_meanPathFeedback hT Mμ rho m)
      (continuous_meanPathFeedback hT Mν rho m) hhazard Γ
  have hcoordinate :
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        IsAgeCoupling
          (ageDensitySliceMeasure
            (densityFromMeanPath hT initialμ hazard Mμ rho m) t)
          (ageDensitySliceMeasure
            (densityFromMeanPath hT initialν hazard Mν rho m) t)
          (ageCouplingRealTimeMarginal P t) := by
    simpa [P, cμ, cν] using
      (ageCouplingRealTimeMarginal_isDensityCoupling_of_integrable
        hT initialμ initialν hazard hinitialμ hinitialν
        hinitialμNonneg hinitialνNonneg hinitialμNegative hinitialνNegative
        hinitialμMass hinitialνMass hhazard Mμ Mν Bμ Bν rho C H m hrho
        hMμ hMν hC hH hcμBounds hcνBounds hhazardBounds' hfixedμ hfixedν Γ
        hΓfirst hΓsecond)
  have hcμSelf : ∀ t ∈ Set.Icc (0 : ℝ) T,
      cμ t = feedbackPower rho (m - 1)
        (∫ age, hazard age ∂ageCouplingFirstMarginal P t) := by
    intro t ht
    have hfirst : ageCouplingFirstMarginal P t =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initialμ hazard Mμ rho m) t :=
      (hcoordinate t ht).1
    rw [hfirst,
      integral_hazard_ageDensitySliceMeasure_eq_equation_of_integrable
        hT initialμ hazard hinitialμ hinitialμNonneg hinitialμNegative
        hinitialμMass hhazard Mμ Bμ rho H m hrho hMμ hhazardBounds'
        hfixedμ t ht]
    rfl
  have hcνSelf : ∀ t ∈ Set.Icc (0 : ℝ) T,
      cν t = feedbackPower rho (m - 1)
        (∫ age, hazard age ∂ageCouplingSecondMarginal P t) := by
    intro t ht
    have hsecond : ageCouplingSecondMarginal P t =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initialν hazard Mν rho m) t :=
      (hcoordinate t ht).2
    rw [hsecond,
      integral_hazard_ageDensitySliceMeasure_eq_equation_of_integrable
        hT initialν hazard hinitialν hinitialνNonneg hinitialνNegative
        hinitialνMass hhazard Mν Bν rho H m hrho hMν hhazardBounds'
        hfixedν t ht]
    rfl
  have hdecay :=
    boundedAgeWasserstein_decay_of_constructed_nonlinearCoupling
      η rho hminus hplus ell chi H C T (m - 1)
      hazard cμ cν Γ hη hrho hhminus hhplus hgap hC hH
      hhazard (continuous_meanPathFeedback hT Mμ rho m)
      (continuous_meanPathFeedback hT Mν rho m)
      hhazardAbs hhazardBounds hcμBounds hcνBounds hmetric hexcess
      hcμSelf hcνSelf
  intro t ht
  have hfirst := (hcoordinate t ht).1
  have hsecond := (hcoordinate t ht).2
  have htDecay := hdecay t ht
  change boundedAgeWasserstein η
      (ageCouplingFirstMarginal P t)
      (ageCouplingSecondMarginal P t) ≤ _ at htDecay
  unfold ageCouplingFirstMarginal ageCouplingSecondMarginal at htDecay
  rw [hfirst, hsecond] at htDecay
  exact htDecay

/-- Exact Wasserstein contraction for integrable initial densities. -/
theorem boundedAgeWasserstein_density_decay_of_integrable
    {T : ℝ} (hT : 0 ≤ T)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Integrable initialμ)
    (hinitialν : Integrable initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (Mμ Mν : FiniteHorizonMeanPath T)
    (Bμ Bν rho C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hMμ : IsBoundedNonnegativeMeanPath Mμ Bμ)
    (hMν : IsBoundedNonnegativeMeanPath Mν Bν)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hcμBounds : ∀ t,
      meanPathFeedback hT Mμ rho m t ∈ Set.Icc (0 : ℝ) C)
    (hcνBounds : ∀ t,
      meanPathFeedback hT Mν rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardBounds : ∀ age, hazard age ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hfixedμ : IsMeanCharacteristicEquation hT initialμ hazard rho m Mμ)
    (hfixedν : IsMeanCharacteristicEquation hT initialν hazard rho m Mν) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialμ hazard Mμ rho m) t)
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialν hazard Mν rho m) t) ≤
      Real.exp
        (-nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => initialμ a) 0)
          (ageDensitySliceMeasure (fun a _time => initialν a) 0) := by
  have hinitialμSlice :
      IsProbabilityDensitySlice (fun a _time => initialμ a) 0 := by
    refine ⟨hinitialμ.integrableOn, ?_, ?_⟩
    · intro age _hage
      exact hinitialμNonneg age
    · calc
        (∫ age in Set.Ici (0 : ℝ), initialμ age) =
            ∫ age : ℝ, initialμ age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          exact hinitialμNegative age
            (lt_of_not_ge fun hage0 => hage hage0)
        _ = 1 := hinitialμMass
  have hinitialνSlice :
      IsProbabilityDensitySlice (fun a _time => initialν a) 0 := by
    refine ⟨hinitialν.integrableOn, ?_, ?_⟩
    · intro age _hage
      exact hinitialνNonneg age
    · calc
        (∫ age in Set.Ici (0 : ℝ), initialν age) =
            ∫ age : ℝ, initialν age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          exact hinitialνNegative age
            (lt_of_not_ge fun hage0 => hage hage0)
        _ = 1 := hinitialνMass
  letI : IsProbabilityMeasure
      (ageDensitySliceMeasure (fun a _time => initialμ a) 0) :=
    ageDensitySliceMeasure_isProbability _ _ hinitialμSlice
  letI : IsProbabilityMeasure
      (ageDensitySliceMeasure (fun a _time => initialν a) 0) :=
    ageDensitySliceMeasure_isProbability _ _ hinitialνSlice
  intro t ht
  apply boundedAgeWasserstein_bound_of_all_initial_couplings
  intro Γ hΓ
  letI : IsProbabilityMeasure Γ := ⟨hΓ.2⟩
  exact boundedAgeWasserstein_density_decay_of_integrable_initialCoupling
    hT initialμ initialν hazard hinitialμ hinitialν hinitialμNonneg
    hinitialνNonneg hinitialμNegative hinitialνNegative hinitialμMass
    hinitialνMass hhazard Mμ Mν Bμ Bν rho C H η hminus hplus ell chi m
    hrho hMμ hMν hC hH hη hhminus hhplus hgap hcμBounds hcνBounds
    hhazardAbs hhazardBounds hmetric hexcess hfixedμ hfixedν Γ
    hΓ.1.1 hΓ.1.2 t ht

/-- The exact Wasserstein contraction simultaneously gives the manuscript's
bare-mean and feedback-multiplier estimates for characteristic solutions. -/
theorem nonlinearAgePDE_density_contraction_package
    {T : ℝ} (hT : 0 ≤ T)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Continuous initialμ)
    (hinitialν : Continuous initialν)
    (hinitialμCompact : HasCompactSupport initialμ)
    (hinitialνCompact : HasCompactSupport initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (Mμ Mν : FiniteHorizonMeanPath T)
    (Bμ Bν rho C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hMμ : IsBoundedNonnegativeMeanPath Mμ Bμ)
    (hMν : IsBoundedNonnegativeMeanPath Mν Bν)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η) (hell : 0 ≤ ell)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hcμBounds : ∀ t,
      meanPathFeedback hT Mμ rho m t ∈ Set.Icc (0 : ℝ) C)
    (hcνBounds : ∀ t,
      meanPathFeedback hT Mν rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardBounds : ∀ age, hazard age ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hfixedμ : IsMeanCharacteristicFixedPoint hT initialμ hazard hinitialμ
      hinitialμCompact hhazard rho m Mμ)
    (hfixedν : IsMeanCharacteristicFixedPoint hT initialν hazard hinitialν
      hinitialνCompact hhazard rho m Mν) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      let Δ :=
        nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
            (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell
      let W₀ := boundedAgeWasserstein η
        (ageDensitySliceMeasure (fun a _time => initialμ a) 0)
        (ageDensitySliceMeasure (fun a _time => initialν a) 0)
      boundedAgeWasserstein η
          (ageDensitySliceMeasure
            (densityFromMeanPath hT initialμ hazard Mμ rho m) t)
          (ageDensitySliceMeasure
            (densityFromMeanPath hT initialν hazard Mν rho m) t) ≤
          Real.exp (-Δ * t) * W₀ ∧
        |extendMeanPath hT Mμ t - extendMeanPath hT Mν t| ≤
          ell * Real.exp (-Δ * t) * W₀ ∧
        |meanPathFeedback hT Mμ rho m t -
            meanPathFeedback hT Mν rho m t| ≤
          feedbackPowerLipschitzCoefficient rho hplus (m - 1) * ell *
            Real.exp (-Δ * t) * W₀ := by
  intro t ht
  dsimp only
  let densityμ := densityFromMeanPath hT initialμ hazard Mμ rho m
  let densityν := densityFromMeanPath hT initialν hazard Mν rho m
  have hhazardBounds' : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H := by
    intro age
    exact ⟨hhminus.trans (hhazardBounds age).1,
      (le_abs_self (hazard age)).trans (hhazardAbs age)⟩
  have hdensityμ :
      IsProbabilityDensitySlice densityμ t := by
    simpa [densityμ] using
      (densityFromMeanPath_isProbabilityDensitySlice hT initialμ hazard
        hinitialμ hinitialμCompact hinitialμNonneg hinitialμNegative
        hinitialμMass hhazard Mμ Bμ rho H m hrho hMμ
        (fun age _hage => hhazardBounds' age) hfixedμ ht)
  have hdensityν :
      IsProbabilityDensitySlice densityν t := by
    simpa [densityν] using
      (densityFromMeanPath_isProbabilityDensitySlice hT initialν hazard
        hinitialν hinitialνCompact hinitialνNonneg hinitialνNegative
        hinitialνMass hhazard Mν Bν rho H m hrho hMν
        (fun age _hage => hhazardBounds' age) hfixedν ht)
  letI : IsProbabilityMeasure (ageDensitySliceMeasure densityμ t) :=
    ageDensitySliceMeasure_isProbability densityμ t hdensityμ
  letI : IsProbabilityMeasure (ageDensitySliceMeasure densityν t) :=
    ageDensitySliceMeasure_isProbability densityν t hdensityν
  have hW := boundedAgeWasserstein_density_decay hT initialμ initialν hazard
    hinitialμ hinitialν hinitialμCompact hinitialνCompact hinitialμNonneg
    hinitialνNonneg hinitialμNegative hinitialνNegative hinitialμMass
    hinitialνMass hhazard Mμ Mν Bμ Bν rho C H η hminus hplus ell chi m
    hrho hMμ hMν hC hH hη hhminus hhplus hgap hcμBounds hcνBounds
    hhazardAbs hhazardBounds hmetric hexcess hfixedμ hfixedν t ht
  have hμIntegral :
      (∫ age, hazard age ∂ageDensitySliceMeasure densityμ t) =
        extendMeanPath hT Mμ t := by
    simpa [densityμ] using
      (integral_hazard_ageDensitySliceMeasure_eq_fixedPoint
        hT initialμ hazard hinitialμ hinitialμCompact hinitialμNonneg
        hinitialμNegative hinitialμMass hhazard Mμ Bμ rho H m hrho hMμ
        hhazardBounds' hfixedμ t ht)
  have hνIntegral :
      (∫ age, hazard age ∂ageDensitySliceMeasure densityν t) =
        extendMeanPath hT Mν t := by
    simpa [densityν] using
      (integral_hazard_ageDensitySliceMeasure_eq_fixedPoint
        hT initialν hazard hinitialν hinitialνCompact hinitialνNonneg
        hinitialνNegative hinitialνMass hhazard Mν Bν rho H m hrho hMν
        hhazardBounds' hfixedν t ht)
  have hmeanW :=
    abs_marginal_hazard_integral_sub_le_boundedAgeWasserstein
      η ell hazard (ageDensitySliceMeasure densityμ t)
        (ageDensitySliceMeasure densityν t) hη hell hhazard H hhazardAbs hmetric
  have hmean :
      |extendMeanPath hT Mμ t - extendMeanPath hT Mν t| ≤
        ell * Real.exp
          (-nonlinearPDEContractionMargin
            (feedbackPower rho (m - 1) hminus) hminus chi hplus
            (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
          boundedAgeWasserstein η
            (ageDensitySliceMeasure (fun a _time => initialμ a) 0)
            (ageDensitySliceMeasure (fun a _time => initialν a) 0) := by
    rw [hμIntegral, hνIntegral] at hmeanW
    exact hmeanW.trans (by
      have := mul_le_mul_of_nonneg_left hW hell
      simpa [densityμ, densityν, mul_assoc] using this)
  have hμMean : (∫ age, hazard age ∂ageDensitySliceMeasure densityμ t) ∈
      Set.Icc (0 : ℝ) hplus := by
    rw [hμIntegral]
    have hbare := bareMean_mem_hazard_bounds hazard densityμ hminus hplus t
      hhminus hhazard.measurable (fun age _ => hhazardBounds age) hdensityμ
    have hbareEq : bareMean hazard densityμ t = extendMeanPath hT Mμ t := by
      simpa [densityμ] using
        (bareMean_densityFromMeanPath_eq_fixedPoint hT initialμ hazard
          hinitialμ hinitialμCompact hinitialμNegative hhazard Mμ rho m
          hfixedμ ht)
    rw [← hbareEq]
    exact ⟨hhminus.trans hbare.1, hbare.2⟩
  have hνMean : (∫ age, hazard age ∂ageDensitySliceMeasure densityν t) ∈
      Set.Icc (0 : ℝ) hplus := by
    rw [hνIntegral]
    have hbare := bareMean_mem_hazard_bounds hazard densityν hminus hplus t
      hhminus hhazard.measurable (fun age _ => hhazardBounds age) hdensityν
    have hbareEq : bareMean hazard densityν t = extendMeanPath hT Mν t := by
      simpa [densityν] using
        (bareMean_densityFromMeanPath_eq_fixedPoint hT initialν hazard
          hinitialν hinitialνCompact hinitialνNegative hhazard Mν rho m
          hfixedν ht)
    rw [← hbareEq]
    exact ⟨hhminus.trans hbare.1, hbare.2⟩
  have hfeedbackW :=
    abs_feedbackPower_hazardIntegral_sub_le_boundedAgeWasserstein
      η ell rho hplus (m - 1) hazard
        (ageDensitySliceMeasure densityμ t)
        (ageDensitySliceMeasure densityν t) hη hell hrho hhazard H
        hhazardAbs hmetric hμMean hνMean
  have hfeedback :
      |meanPathFeedback hT Mμ rho m t -
          meanPathFeedback hT Mν rho m t| ≤
        feedbackPowerLipschitzCoefficient rho hplus (m - 1) * ell *
          Real.exp
            (-nonlinearPDEContractionMargin
              (feedbackPower rho (m - 1) hminus) hminus chi hplus
              (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
          boundedAgeWasserstein η
            (ageDensitySliceMeasure (fun a _time => initialμ a) 0)
            (ageDensitySliceMeasure (fun a _time => initialν a) 0) := by
    rw [hμIntegral, hνIntegral] at hfeedbackW
    change
      |meanPathFeedback hT Mμ rho m t -
          meanPathFeedback hT Mν rho m t| ≤ _ at hfeedbackW ⊢
    exact hfeedbackW.trans (by
      have hcoef : 0 ≤
          feedbackPowerLipschitzCoefficient rho hplus (m - 1) * ell := by
        unfold feedbackPowerLipschitzCoefficient
        positivity
      have := mul_le_mul_of_nonneg_left hW hcoef
      simpa [densityμ, densityν, mul_assoc] using this)
  exact ⟨by simpa [densityμ, densityν] using hW, hmean, hfeedback⟩

/-- At every candidate index, the first coordinate of the constructed
coupling has exactly the auxiliary scalar candidate-state law. -/
theorem ageCouplingTrajectoryMeasureFrom_map_first_state
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ] (n : ℕ) :
    (ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ).map
        (fun path => firstTimedAgeCoordinate (path n)) =
      (scalarAgeTrajectoryMeasureFromWithCouplingClock cμ hazard C H hC hH
        hcμBounds hhazardBounds hcμ hhazard (Γ.map Prod.fst)).map
          (fun path => path n) := by
  let K := ageCouplingCandidateKernel cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard
  let L := scalarAgeCandidateKernelWithCouplingClock cμ hazard C H hC hH
    hcμBounds hhazardBounds hcμ hhazard
  let initialX : Measure (TimedState (ℝ × ℝ)) :=
    Γ.map (fun ages => (ages, (0 : ℝ)))
  let initialY : Measure (TimedState ℝ) :=
    (Γ.map Prod.fst).map (fun age => (age, (0 : ℝ)))
  letI : IsMarkovKernel K := by
    dsimp [K, ageCouplingCandidateKernel]
    exact timedCandidateKernel_isMarkov _ _ _ _ _ _ _ _ _ _
  letI : IsMarkovKernel L := by
    dsimp [L, scalarAgeCandidateKernelWithCouplingClock]
    exact timedCandidateKernel_isMarkov _ _ _ _ _ _ _ _ _ _
  letI : IsProbabilityMeasure initialX :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  letI : IsProbabilityMeasure (Γ.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : IsProbabilityMeasure initialY :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hinitial : initialX.map firstTimedAgeCoordinate = initialY := by
    dsimp [initialX, initialY]
    rw [Measure.map_map measurable_firstTimedAgeCoordinate (by fun_prop),
      Measure.map_map (by fun_prop) measurable_fst]
    rfl
  have hstep : ∀ state, (K state).map firstTimedAgeCoordinate =
      L (firstTimedAgeCoordinate state) := by
    intro state
    exact ageCouplingCandidateKernel_map_first cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard state
  have hresult :=
    homogeneousTrajectoryMeasureFrom_map_state_of_intertwining
      K L firstTimedAgeCoordinate measurable_firstTimedAgeCoordinate
      initialX initialY hinitial hstep n
  simpa [ageCouplingTrajectoryMeasureFrom, timedTrajectoryMeasureFrom,
    scalarAgeTrajectoryMeasureFromWithCouplingClock, K, L, initialX,
    initialY] using hresult

/-- At every candidate index, the second coordinate of the constructed
coupling has exactly the auxiliary scalar candidate-state law. -/
theorem ageCouplingTrajectoryMeasureFrom_map_second_state
    (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ] (n : ℕ) :
    (ageCouplingTrajectoryMeasureFrom cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ).map
        (fun path => secondTimedAgeCoordinate (path n)) =
      (scalarAgeTrajectoryMeasureFromWithCouplingClock cν hazard C H hC hH
        hcνBounds hhazardBounds hcν hhazard (Γ.map Prod.snd)).map
          (fun path => path n) := by
  let K := ageCouplingCandidateKernel cμ cν hazard C H hC hH hcμBounds
    hcνBounds hhazardBounds hcμ hcν hhazard
  let L := scalarAgeCandidateKernelWithCouplingClock cν hazard C H hC hH
    hcνBounds hhazardBounds hcν hhazard
  let initialX : Measure (TimedState (ℝ × ℝ)) :=
    Γ.map (fun ages => (ages, (0 : ℝ)))
  let initialY : Measure (TimedState ℝ) :=
    (Γ.map Prod.snd).map (fun age => (age, (0 : ℝ)))
  letI : IsMarkovKernel K := by
    dsimp [K, ageCouplingCandidateKernel]
    exact timedCandidateKernel_isMarkov _ _ _ _ _ _ _ _ _ _
  letI : IsMarkovKernel L := by
    dsimp [L, scalarAgeCandidateKernelWithCouplingClock]
    exact timedCandidateKernel_isMarkov _ _ _ _ _ _ _ _ _ _
  letI : IsProbabilityMeasure initialX :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  letI : IsProbabilityMeasure (Γ.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  letI : IsProbabilityMeasure initialY :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hinitial : initialX.map secondTimedAgeCoordinate = initialY := by
    dsimp [initialX, initialY]
    rw [Measure.map_map measurable_secondTimedAgeCoordinate (by fun_prop),
      Measure.map_map (by fun_prop) measurable_snd]
    rfl
  have hstep : ∀ state, (K state).map secondTimedAgeCoordinate =
      L (secondTimedAgeCoordinate state) := by
    intro state
    exact ageCouplingCandidateKernel_map_second cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard state
  have hresult :=
    homogeneousTrajectoryMeasureFrom_map_state_of_intertwining
      K L secondTimedAgeCoordinate measurable_secondTimedAgeCoordinate
      initialX initialY hinitial hstep n
  simpa [ageCouplingTrajectoryMeasureFrom, timedTrajectoryMeasureFrom,
    scalarAgeTrajectoryMeasureFromWithCouplingClock, K, L, initialX,
    initialY] using hresult

end

end Renewal.AgePDE
