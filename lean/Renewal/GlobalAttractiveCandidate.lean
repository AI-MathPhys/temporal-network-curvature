import Renewal.GlobalAttractiveKernel
import Renewal.SingleTimedEdgeCandidate

/-!
# Complete all-edge attractive candidate transition

The shared exponential flow followed by the all-edge common/excess reset is
a genuine coupling of two copies of the bounded uniformized finite PDMP.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

set_option maxHeartbeats 12000000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One complete all-edge attractive candidate: shared exponential aging
followed by the state-dependent common/excess/idle reset. -/
noncomputable def boundedGlobalAttractiveCandidateKernel
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (OrderedPairState V) (OrderedPairState V) :=
  Kernel.comp
    (boundedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal)
    (attractiveExponentialFlowKernel Λ)

theorem boundedGlobalAttractiveCandidateKernel_isMarkov
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal) := by
  letI : IsMarkovKernel
      (attractiveExponentialFlowKernel (V := V) Λ) :=
    attractiveExponentialFlowKernel_isMarkov Λ hΛ
  letI : IsMarkovKernel
      (boundedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal) :=
    boundedGlobalAttractiveResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  unfold boundedGlobalAttractiveCandidateKernel
  infer_instance

/-- Single-copy bounded candidate transition using the same total clamped
aging map as the coupled construction. -/
noncomputable def boundedClampedUniformizedCandidateKernel
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (V → ℝ) (V → ℝ) :=
  Kernel.comp
    (boundedUniformizedResetKernel H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hglobal)
    (clampedExponentialAgeFlowKernel Λ)

theorem boundedClampedUniformizedCandidateKernel_isMarkov
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedClampedUniformizedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) := by
  letI : IsMarkovKernel
      (clampedExponentialAgeFlowKernel (V := V) Λ) :=
    clampedExponentialAgeFlowKernel_isMarkov Λ hΛ
  letI : IsMarkovKernel
      (boundedUniformizedResetKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal) :=
    boundedUniformizedResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  unfold boundedClampedUniformizedCandidateKernel
  infer_instance

omit [DecidableEq V] in
theorem exponentialAgeFlowKernel_apply_eq_map
    (Λ : ℝ) (hΛ : 0 < Λ) (age : V → ℝ) :
    exponentialAgeFlowKernel (V := V) Λ age =
      (expMeasure Λ).map (fun gap => ageFlow age gap) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  unfold exponentialAgeFlowKernel
  rw [Kernel.map_apply _ measurable_ageFlow]
  ext s hs
  let output : ℝ → V → ℝ := fun gap => ageFlow age gap
  have houtput : Measurable output :=
    measurable_ageFlow.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply measurable_ageFlow hs]
  have hpre : MeasurableSet
      ((fun input : (V → ℝ) × ℝ => ageFlow input.1 input.2) ⁻¹' s) :=
    hs.preimage measurable_ageFlow
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply, Kernel.const_apply]
  rw [lintegral_dirac']
  · rw [Measure.map_apply houtput hs]
    rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (V → ℝ)
        (Kernel.const (V → ℝ) (expMeasure Λ))) hpre age

/- Clamping the waiting gap at zero does not change the exponential-flow
law, since a positive-rate exponential variable is strictly positive almost
surely. -/
omit [DecidableEq V] in
theorem clampedExponentialAgeFlowKernel_apply_eq_exponential
    (Λ : ℝ) (hΛ : 0 < Λ) (age : V → ℝ) :
    clampedExponentialAgeFlowKernel (V := V) Λ age =
      exponentialAgeFlowKernel (V := V) Λ age := by
  rw [clampedExponentialAgeFlowKernel_apply Λ hΛ,
    exponentialAgeFlowKernel_apply_eq_map Λ hΛ]
  apply Measure.map_congr
  filter_upwards [ae_expMeasure_pos Λ hΛ] with gap hgap
  rw [max_eq_left hgap.le]

/-- The clamped presentation of the single-copy candidate kernel agrees
pointwise with the repository's original bounded uniformized candidate. -/
theorem boundedClampedUniformizedCandidateKernel_apply_eq_bounded
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (age : V → ℝ) :
    boundedClampedUniformizedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal age =
      boundedUniformizedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal age := by
  unfold boundedClampedUniformizedCandidateKernel
    boundedUniformizedCandidateKernel
  change
    (clampedExponentialAgeFlowKernel Λ age).bind
        (boundedUniformizedResetKernel H coefficient hazard M Λ hΛ
          hcoefficient hhazard hhazardMeasurable hglobal) =
      (exponentialAgeFlowKernel Λ age).bind
        (boundedUniformizedResetKernel H coefficient hazard M Λ hΛ
          hcoefficient hhazard hhazardMeasurable hglobal)
  rw [clampedExponentialAgeFlowKernel_apply_eq_exponential Λ hΛ]

/-- Exact lower-coordinate marginal for one complete all-edge candidate. -/
theorem boundedGlobalAttractiveCandidateKernel_map_lower
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    (boundedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
          (fun next => next.1.1) =
      boundedClampedUniformizedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal state.1.1 := by
  let coupledReset :=
    boundedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  let singleReset :=
    boundedUniformizedResetKernel H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hglobal
  let coupledFlow := attractiveExponentialFlowKernel (V := V) Λ
  let singleFlow := clampedExponentialAgeFlowKernel (V := V) Λ
  letI : IsMarkovKernel coupledReset :=
    boundedGlobalAttractiveResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel singleReset :=
    boundedUniformizedResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel coupledFlow :=
    attractiveExponentialFlowKernel_isMarkov Λ hΛ
  change ((coupledFlow state).bind coupledReset).map
      (fun next => next.1.1) =
    (singleFlow state.1.1).bind singleReset
  calc
    _ = ((coupledFlow state).map (fun next => next.1.1)).bind singleReset :=
      map_bind_eq_bind_map_of_intertwining (coupledFlow state)
        coupledReset singleReset (fun next => next.1.1)
        (measurable_fst.comp measurable_subtype_coe)
        (boundedGlobalAttractiveResetKernel_map_lower H coefficient hazard
          M Λ hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal)
    _ = _ := by rw [attractiveExponentialFlowKernel_map_lower Λ hΛ]

/-- Exact upper-coordinate marginal for one complete all-edge candidate. -/
theorem boundedGlobalAttractiveCandidateKernel_map_upper
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    (boundedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
          (fun next => next.1.2) =
      boundedClampedUniformizedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal state.1.2 := by
  let coupledReset :=
    boundedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  let singleReset :=
    boundedUniformizedResetKernel H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hglobal
  let coupledFlow := attractiveExponentialFlowKernel (V := V) Λ
  let singleFlow := clampedExponentialAgeFlowKernel (V := V) Λ
  letI : IsMarkovKernel coupledReset :=
    boundedGlobalAttractiveResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel singleReset :=
    boundedUniformizedResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel coupledFlow :=
    attractiveExponentialFlowKernel_isMarkov Λ hΛ
  change ((coupledFlow state).bind coupledReset).map
      (fun next => next.1.2) =
    (singleFlow state.1.2).bind singleReset
  calc
    _ = ((coupledFlow state).map (fun next => next.1.2)).bind singleReset :=
      map_bind_eq_bind_map_of_intertwining (coupledFlow state)
        coupledReset singleReset (fun next => next.1.2)
        (measurable_snd.comp measurable_subtype_coe)
        (boundedGlobalAttractiveResetKernel_map_upper H coefficient hazard
          M Λ hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal)
    _ = _ := by rw [attractiveExponentialFlowKernel_map_upper Λ hΛ]

/-- Exact lower marginal, stated directly against the original bounded
uniformized finite-PDMP candidate kernel. -/
theorem boundedGlobalAttractiveCandidateKernel_map_lower_eq_bounded
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    (boundedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
          (fun next => next.1.1) =
      boundedUniformizedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal state.1.1 := by
  rw [boundedGlobalAttractiveCandidateKernel_map_lower,
    boundedClampedUniformizedCandidateKernel_apply_eq_bounded]

/-- Exact upper marginal against the original bounded candidate kernel. -/
theorem boundedGlobalAttractiveCandidateKernel_map_upper_eq_bounded
    (H : Hypergraph V) [MeasurableSpace (GlobalAttractiveMark H)]
    [MeasurableSingletonClass (GlobalAttractiveMark H)]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    (boundedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
          (fun next => next.1.2) =
      boundedUniformizedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal state.1.2 := by
  rw [boundedGlobalAttractiveCandidateKernel_map_upper,
    boundedClampedUniformizedCandidateKernel_apply_eq_bounded]

end

end Renewal.FinitePDMP
