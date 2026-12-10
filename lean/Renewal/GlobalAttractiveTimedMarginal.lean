import Renewal.GenericTimedPhysicalCutoff
import Renewal.SingleTimedEdgeCandidate
import Renewal.AgePDECouplingMarginal

/-!
# Timed coordinate marginals of the all-edge attractive coupling

This file identifies the two timestamp-preserving coordinate projections of
the all-edge coupled candidate kernel.  The intermediate one-copy kernel uses
the same harmless nonnegative clamp as the coupled flow; a separate support
argument identifies it with the original bounded finite-PDMP kernel.
-/

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

set_option maxHeartbeats 12000000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Timestamp-preserving lower-coordinate projection. -/
def timedLowerProjection :
    GeneralFinitePDMP.TimedState (OrderedPairState V) → TimedAgeState V :=
  fun state => (state.1.1.1, state.2)

/-- Timestamp-preserving upper-coordinate projection. -/
def timedUpperProjection :
    GeneralFinitePDMP.TimedState (OrderedPairState V) → TimedAgeState V :=
  fun state => (state.1.1.2, state.2)

omit [Fintype V] [DecidableEq V] in
theorem measurable_timedLowerProjection :
    Measurable (timedLowerProjection :
      GeneralFinitePDMP.TimedState (OrderedPairState V) → TimedAgeState V) :=
  ((measurable_fst.comp measurable_subtype_coe).comp measurable_fst).prodMk
    measurable_snd

omit [Fintype V] [DecidableEq V] in
theorem measurable_timedUpperProjection :
    Measurable (timedUpperProjection :
      GeneralFinitePDMP.TimedState (OrderedPairState V) → TimedAgeState V) :=
  ((measurable_snd.comp measurable_subtype_coe).comp measurable_fst).prodMk
    measurable_snd

/-- One-copy accepted edge rate on a timed state. -/
def timedSingleEdgeRate
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (state : TimedAgeState V) (edge : ↥H) : ℝ :=
  edgeIntensity coefficient hazard state.1 edge

omit [Fintype V] [DecidableEq V] in
theorem timedSingleEdgeRate_nonneg
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (state : TimedAgeState V) (edge : ↥H) :
    0 ≤ timedSingleEdgeRate coefficient hazard state edge :=
  edgeIntensity_nonneg coefficient hazard hcoefficient hhazard state.1 edge

omit [DecidableEq V] in
theorem measurable_timedSingleEdgeRate
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (edge : ↥H) :
    Measurable
      (fun state : TimedAgeState V =>
        timedSingleEdgeRate coefficient hazard state edge) :=
  (measurable_edgeIntensity coefficient hazard hhazardMeasurable edge).comp
    measurable_fst

omit [Fintype V] [DecidableEq V] in
theorem totalMarkRate_timedSingleEdgeRate
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (state : TimedAgeState V) :
    GeneralFinitePDMP.totalMarkRate
        (fun current (edge : ↥H) =>
          timedSingleEdgeRate (H := H) coefficient hazard current edge) state =
      totalIntensity H coefficient hazard state.1 := by
  rw [GeneralFinitePDMP.totalMarkRate]
  simpa [timedSingleEdgeRate] using
    (sum_subtype_edgeIntensity H coefficient hazard state.1)

omit [Fintype V] [DecidableEq V] in
theorem timedSingleEdgeRate_le
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M Λ : ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    GeneralFinitePDMP.totalMarkRate
        (fun current (edge : ↥H) =>
          timedSingleEdgeRate (H := H) coefficient hazard current edge) state ≤ Λ := by
  rw [totalMarkRate_timedSingleEdgeRate]
  exact
    (totalIntensity_le_bound H coefficient hazard M hcoefficient hhazard
      state.1).trans hglobal

/-- Timed one-copy flow matching the coupled flow's total clamp. -/
def clampedTimedAgeFlow (state : TimedAgeState V) (gap : ℝ) :
    TimedAgeState V :=
  (ageFlow state.1 (max gap 0), state.2 + gap)

omit [DecidableEq V] in
theorem measurable_clampedTimedAgeFlow :
    Measurable (fun pair : TimedAgeState V × ℝ =>
      clampedTimedAgeFlow pair.1 pair.2) := by
  exact
    (measurable_ageFlow.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.max measurable_const))).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd)

/-- The generic one-copy timed candidate with the same total clamped flow as
the coupled construction. -/
noncomputable def clampedTimedSingleCandidateKernel
    (H : Hypergraph V)
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (TimedAgeState V) (TimedAgeState V) :=
  GeneralFinitePDMP.candidateKernel
    (fun state (edge : ↥H) =>
      timedSingleEdgeRate (H := H) coefficient hazard state edge)
    (fun (edge : ↥H) state => GeneralFinitePDMP.timedReset
      (fun (accepted : ↥H) (age : V → ℝ) => resetEdge accepted age)
        edge state)
    clampedTimedAgeFlow Λ hΛ
    (fun state edge =>
      timedSingleEdgeRate_nonneg (H := H) coefficient hazard hcoefficient
        (fun u a => (hhazard u a).1) state edge)
    (timedSingleEdgeRate_le H coefficient hazard M Λ hcoefficient hhazard
      hglobal)
    (fun edge =>
      measurable_timedSingleEdgeRate (H := H) coefficient hazard
        hhazardMeasurable edge)
    (GeneralFinitePDMP.measurable_timedApplyMark
      (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age) (by
        rw [show
          (fun pair : (V → ℝ) × Option ↥H =>
            GeneralFinitePDMP.applyMark
              (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age)
              pair.2 pair.1) =
          (fun pair : (V → ℝ) × Option ↥H =>
            applyMark pair.2 pair.1) by
              funext pair
              cases pair.2 <;> rfl]
        exact measurable_applyMark))
    measurable_clampedTimedAgeFlow

theorem clampedTimedSingleCandidateKernel_isMarkov
    (H : Hypergraph V)
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (clampedTimedSingleCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) := by
  unfold clampedTimedSingleCandidateKernel
  exact GeneralFinitePDMP.candidateKernel_isMarkov _ _ _ Λ hΛ _ _ _ _ _

omit [Fintype V] [DecidableEq V] in
/-- The generic one-copy accept/reject PMF is definitionally the existing
bounded all-edge uniformization PMF. -/
theorem timedSingleMarkPMF_eq_bounded
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    GeneralFinitePDMP.markPMF
        (fun current (edge : ↥H) =>
          timedSingleEdgeRate (H := H) coefficient hazard current edge)
        Λ hΛ
        (fun current edge =>
          timedSingleEdgeRate_nonneg (H := H) coefficient hazard hcoefficient
            (fun u a => (hhazard u a).1) current edge)
        (timedSingleEdgeRate_le H coefficient hazard M Λ hcoefficient hhazard
          hglobal) state =
      boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hglobal state.1 := by
  apply PMF.ext
  intro mark
  cases mark with
  | none =>
      simp [GeneralFinitePDMP.markPMF_apply,
        GeneralFinitePDMP.markProbability, uniformizedMarkProbability,
        uniformizedIdleProbability, totalMarkRate_timedSingleEdgeRate]
  | some edge =>
      simp [GeneralFinitePDMP.markPMF_apply,
        GeneralFinitePDMP.markProbability, boundedUniformizedMarkPMF_apply,
        uniformizedMarkProbability, uniformizedEventProbability,
        timedSingleEdgeRate]

/-- Explicit accept/reject PMF of the timed one-copy presentation. -/
noncomputable def timedSingleMarkPMF
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) : PMF (Option ↥H) :=
  GeneralFinitePDMP.markPMF
    (fun current (edge : ↥H) =>
      timedSingleEdgeRate (H := H) coefficient hazard current edge)
    Λ hΛ
    (fun current edge =>
      timedSingleEdgeRate_nonneg (H := H) coefficient hazard hcoefficient
        (fun u a => (hhazard u a).1) current edge)
    (timedSingleEdgeRate_le H coefficient hazard M Λ hcoefficient hhazard
      hglobal) state

omit [Fintype V] [DecidableEq V] in
theorem timedSingleMarkPMF_eq_bounded'
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    timedSingleMarkPMF H coefficient hazard M Λ hΛ hcoefficient hhazard
        hglobal state =
      boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hglobal state.1 :=
  timedSingleMarkPMF_eq_bounded H coefficient hazard M Λ hΛ hcoefficient
    hhazard hglobal state

/-- Explicit accept/reject PMF of the timed all-edge coupling. -/
noncomputable def timedGlobalAttractiveMarkPMF
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    PMF (Option (GlobalAttractiveEvent H)) :=
  GeneralFinitePDMP.markPMF
    (fun current event =>
      timedGlobalAttractiveEventRate coefficient hazard current event)
    Λ hΛ
    (fun current event =>
      timedGlobalAttractiveEventRate_nonneg coefficient hazard hcoefficient
        (fun u a => (hhazard u a).1) hanti current event)
    (timedGlobalAttractiveEventRate_le H coefficient hazard M Λ hcoefficient
      hhazard hglobal) state

omit [Fintype V] [DecidableEq V] in
theorem timedGlobalAttractiveMarkPMF_eq_bounded
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    timedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hanti hglobal state =
      boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
        hcoefficient hhazard hanti hglobal state.1 := by
  change generalGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
      hcoefficient hhazard hanti hglobal state.1 =
    boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
      hcoefficient hhazard hanti hglobal state.1
  exact generalGlobalAttractiveMarkPMF_eq_bounded H coefficient hazard M Λ
    hΛ hcoefficient hhazard hanti hglobal state.1

omit [Fintype V] in
/-- The timestamp-preserving coordinate projections commute pathwise with
the corresponding accepted/idle reset operation. -/
theorem timedLowerProjection_applyMark
    {H : Hypergraph V}
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V))
    (mark : Option (GlobalAttractiveEvent H)) :
    timedLowerProjection
        (GeneralFinitePDMP.applyMark
          (GeneralFinitePDMP.timedReset applyGlobalAttractiveEvent)
          mark state) =
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset
          (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age))
        (GlobalAttractiveMark.lowerProjection mark)
        (timedLowerProjection state) := by
  cases mark with
  | none => rfl
  | some event =>
      rcases event with ⟨edge, mode⟩
      cases mode <;> rfl

omit [Fintype V] in
theorem timedUpperProjection_applyMark
    {H : Hypergraph V}
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V))
    (mark : Option (GlobalAttractiveEvent H)) :
    timedUpperProjection
        (GeneralFinitePDMP.applyMark
          (GeneralFinitePDMP.timedReset applyGlobalAttractiveEvent)
          mark state) =
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset
          (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age))
        (GlobalAttractiveMark.upperProjection mark)
        (timedUpperProjection state) := by
  cases mark with
  | none => rfl
  | some event =>
      rcases event with ⟨edge, mode⟩
      cases mode <;> rfl

omit [Fintype V] in
/-- Exact lower timed-state PMF after the coupled reset. -/
theorem timedGlobalAttractiveResetPMF_map_lower
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    ((timedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hanti hglobal state).map
        (fun mark =>
          GeneralFinitePDMP.applyMark
            (GeneralFinitePDMP.timedReset applyGlobalAttractiveEvent)
            mark state)).map timedLowerProjection =
      (timedSingleMarkPMF H coefficient hazard M Λ hΛ hcoefficient hhazard
        hglobal (timedLowerProjection state)).map
        (fun mark =>
          GeneralFinitePDMP.applyMark
            (GeneralFinitePDMP.timedReset
              (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age))
            mark (timedLowerProjection state)) := by
  let coupled :=
    timedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hanti hglobal state
  let single :=
    timedSingleMarkPMF H coefficient hazard M Λ hΛ hcoefficient hhazard
      hglobal (timedLowerProjection state)
  let singleApply : Option ↥H → TimedAgeState V :=
    fun mark =>
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset
          (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age))
        mark (timedLowerProjection state)
  calc
    (coupled.map
        (fun mark =>
          GeneralFinitePDMP.applyMark
            (GeneralFinitePDMP.timedReset applyGlobalAttractiveEvent)
            mark state)).map timedLowerProjection =
      coupled.map
        (singleApply ∘ GlobalAttractiveMark.lowerProjection) := by
          rw [PMF.map_comp]
          congr 1
          funext mark
          exact timedLowerProjection_applyMark state mark
    _ = (coupled.map GlobalAttractiveMark.lowerProjection).map
        singleApply := (PMF.map_comp _ _ _).symm
    _ = (single.map singleApply) := by
      congr 1
      rw [show coupled =
          boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
            hcoefficient hhazard hanti hglobal state.1 from
        timedGlobalAttractiveMarkPMF_eq_bounded H coefficient hazard M Λ hΛ
          hcoefficient hhazard hanti hglobal state]
      have hcoupled :
          (boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
              hcoefficient hhazard hanti hglobal state.1).map
              GlobalAttractiveMark.lowerProjection =
            boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ
              hcoefficient hhazard hglobal state.1.1.1 := by
        unfold boundedGlobalAttractiveMarkPMF
        exact globalAttractiveMarkPMF_map_lowerProjection H coefficient hazard
          hcoefficient (fun u a => (hhazard u a).1) hanti state.1.1.1
          state.1.1.2 state.1.property.2 Λ hΛ
          ((totalIntensity_le_bound H coefficient hazard M hcoefficient hhazard
            state.1.1.1).trans hglobal)
      rw [hcoupled]
      exact
        (timedSingleMarkPMF_eq_bounded' H coefficient hazard M Λ hΛ
          hcoefficient hhazard hglobal (timedLowerProjection state)).symm

omit [Fintype V] in
/-- Exact upper timed-state PMF after the coupled reset. -/
theorem timedGlobalAttractiveResetPMF_map_upper
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    ((timedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hanti hglobal state).map
        (fun mark =>
          GeneralFinitePDMP.applyMark
            (GeneralFinitePDMP.timedReset applyGlobalAttractiveEvent)
            mark state)).map timedUpperProjection =
      (timedSingleMarkPMF H coefficient hazard M Λ hΛ hcoefficient hhazard
        hglobal (timedUpperProjection state)).map
        (fun mark =>
          GeneralFinitePDMP.applyMark
            (GeneralFinitePDMP.timedReset
              (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age))
            mark (timedUpperProjection state)) := by
  let coupled :=
    timedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hanti hglobal state
  let single :=
    timedSingleMarkPMF H coefficient hazard M Λ hΛ hcoefficient hhazard
      hglobal (timedUpperProjection state)
  let singleApply : Option ↥H → TimedAgeState V :=
    fun mark =>
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset
          (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age))
        mark (timedUpperProjection state)
  calc
    (coupled.map
        (fun mark =>
          GeneralFinitePDMP.applyMark
            (GeneralFinitePDMP.timedReset applyGlobalAttractiveEvent)
            mark state)).map timedUpperProjection =
      coupled.map
        (singleApply ∘ GlobalAttractiveMark.upperProjection) := by
          rw [PMF.map_comp]
          congr 1
          funext mark
          exact timedUpperProjection_applyMark state mark
    _ = (coupled.map GlobalAttractiveMark.upperProjection).map
        singleApply := (PMF.map_comp _ _ _).symm
    _ = (single.map singleApply) := by
      congr 1
      rw [show coupled =
          boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
            hcoefficient hhazard hanti hglobal state.1 from
        timedGlobalAttractiveMarkPMF_eq_bounded H coefficient hazard M Λ hΛ
          hcoefficient hhazard hanti hglobal state]
      have hcoupled :
          (boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
              hcoefficient hhazard hanti hglobal state.1).map
              GlobalAttractiveMark.upperProjection =
            boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ
              hcoefficient hhazard hglobal state.1.1.2 := by
        unfold boundedGlobalAttractiveMarkPMF
        exact globalAttractiveMarkPMF_map_upperProjection H coefficient hazard
          hcoefficient (fun u a => (hhazard u a).1) hanti state.1.1.1
          state.1.1.2 state.1.property.2 Λ hΛ
          ((totalIntensity_le_bound H coefficient hazard M hcoefficient hhazard
            state.1.1.1).trans hglobal)
      rw [hcoupled]
      exact
        (timedSingleMarkPMF_eq_bounded' H coefficient hazard M Λ hΛ
          hcoefficient hhazard hglobal (timedUpperProjection state)).symm

/-- Reset part of the complete timed all-edge coupling. -/
noncomputable def timedGlobalAttractiveResetKernel
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (GeneralFinitePDMP.TimedState (OrderedPairState V))
      (GeneralFinitePDMP.TimedState (OrderedPairState V)) :=
  GeneralFinitePDMP.resetKernel
    (fun state event =>
      timedGlobalAttractiveEventRate coefficient hazard state event)
    (GeneralFinitePDMP.timedReset applyGlobalAttractiveEvent)
    Λ hΛ
    (fun state event =>
      timedGlobalAttractiveEventRate_nonneg coefficient hazard hcoefficient
        (fun u a => (hhazard u a).1) hanti state event)
    (timedGlobalAttractiveEventRate_le H coefficient hazard M Λ hcoefficient
      hhazard hglobal)
    (fun event =>
      measurable_timedGlobalAttractiveEventRate coefficient hazard
        hhazardMeasurable event)
    (GeneralFinitePDMP.measurable_timedApplyMark applyGlobalAttractiveEvent
      (measurable_applyGlobalAttractiveEventMark (H := H)))

/-- Reset part of the clamped one-copy timed presentation. -/
noncomputable def clampedTimedSingleResetKernel
    (H : Hypergraph V)
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (TimedAgeState V) (TimedAgeState V) :=
  GeneralFinitePDMP.resetKernel
    (fun state (edge : ↥H) =>
      timedSingleEdgeRate (H := H) coefficient hazard state edge)
    (GeneralFinitePDMP.timedReset
      (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age))
    Λ hΛ
    (fun state edge =>
      timedSingleEdgeRate_nonneg (H := H) coefficient hazard hcoefficient
        (fun u a => (hhazard u a).1) state edge)
    (timedSingleEdgeRate_le H coefficient hazard M Λ hcoefficient hhazard
      hglobal)
    (fun edge =>
      measurable_timedSingleEdgeRate (H := H) coefficient hazard
        hhazardMeasurable edge)
    (GeneralFinitePDMP.measurable_timedApplyMark
      (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age) (by
        rw [show
          (fun pair : (V → ℝ) × Option ↥H =>
            GeneralFinitePDMP.applyMark
              (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age)
              pair.2 pair.1) =
          (fun pair : (V → ℝ) × Option ↥H =>
            applyMark pair.2 pair.1) by
              funext pair
              cases pair.2 <;> rfl]
        exact measurable_applyMark))

theorem timedGlobalAttractiveResetKernel_isMarkov
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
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
      (timedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal) := by
  unfold timedGlobalAttractiveResetKernel
  exact GeneralFinitePDMP.resetKernel_isMarkov _ _ Λ hΛ _ _ _ _

theorem clampedTimedSingleResetKernel_isMarkov
    (H : Hypergraph V)
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (clampedTimedSingleResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) := by
  unfold clampedTimedSingleResetKernel
  exact GeneralFinitePDMP.resetKernel_isMarkov _ _ Λ hΛ _ _ _ _

/-- The lower timed-state marginal of the coupled reset kernel is exactly
the clamped one-copy reset kernel. -/
theorem timedGlobalAttractiveResetKernel_map_lower
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    (timedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
        timedLowerProjection =
      clampedTimedSingleResetKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal (timedLowerProjection state) := by
  let coupledApply :
      Option (GlobalAttractiveEvent H) →
        GeneralFinitePDMP.TimedState (OrderedPairState V) :=
    fun mark =>
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset applyGlobalAttractiveEvent) mark state
  let singleApply : Option ↥H → TimedAgeState V :=
    fun mark =>
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset
          (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age))
        mark (timedLowerProjection state)
  have hcoupledApply : Measurable coupledApply :=
    (GeneralFinitePDMP.measurable_timedApplyMark applyGlobalAttractiveEvent
      (measurable_applyGlobalAttractiveEventMark (H := H))).comp
        (measurable_const.prodMk measurable_id)
  have hsingleBase : Measurable
      (fun pair : (V → ℝ) × Option ↥H =>
        GeneralFinitePDMP.applyMark
          (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age)
          pair.2 pair.1) := by
    rw [show
      (fun pair : (V → ℝ) × Option ↥H =>
        GeneralFinitePDMP.applyMark
          (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age)
          pair.2 pair.1) =
      (fun pair : (V → ℝ) × Option ↥H =>
        applyMark pair.2 pair.1) by
          funext pair
          cases pair.2 <;> rfl]
    exact measurable_applyMark
  have hsingleApply : Measurable singleApply :=
    (GeneralFinitePDMP.measurable_timedApplyMark
      (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age)
      hsingleBase).comp (measurable_const.prodMk measurable_id)
  unfold timedGlobalAttractiveResetKernel clampedTimedSingleResetKernel
  rw [GeneralFinitePDMP.resetKernel_apply_eq_map_markPMF,
    GeneralFinitePDMP.resetKernel_apply_eq_map_markPMF]
  change
    ((timedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hanti hglobal state).toMeasure.map coupledApply).map
        timedLowerProjection =
      (timedSingleMarkPMF H coefficient hazard M Λ hΛ hcoefficient hhazard
        hglobal (timedLowerProjection state)).toMeasure.map singleApply
  let paired :=
    (timedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hanti hglobal state).map coupledApply
  rw [PMF.toMeasure_map coupledApply _ hcoupledApply]
  rw [PMF.toMeasure_map timedLowerProjection paired
    measurable_timedLowerProjection]
  rw [PMF.toMeasure_map singleApply _ hsingleApply]
  exact congrArg PMF.toMeasure
    (timedGlobalAttractiveResetPMF_map_lower H coefficient hazard M Λ hΛ
      hcoefficient hhazard hanti hglobal state)

/-- The analogous exact upper timed-state reset marginal. -/
theorem timedGlobalAttractiveResetKernel_map_upper
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    (timedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
        timedUpperProjection =
      clampedTimedSingleResetKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal (timedUpperProjection state) := by
  let coupledApply :
      Option (GlobalAttractiveEvent H) →
        GeneralFinitePDMP.TimedState (OrderedPairState V) :=
    fun mark =>
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset applyGlobalAttractiveEvent) mark state
  let singleApply : Option ↥H → TimedAgeState V :=
    fun mark =>
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset
          (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age))
        mark (timedUpperProjection state)
  have hcoupledApply : Measurable coupledApply :=
    (GeneralFinitePDMP.measurable_timedApplyMark applyGlobalAttractiveEvent
      (measurable_applyGlobalAttractiveEventMark (H := H))).comp
        (measurable_const.prodMk measurable_id)
  have hsingleBase : Measurable
      (fun pair : (V → ℝ) × Option ↥H =>
        GeneralFinitePDMP.applyMark
          (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age)
          pair.2 pair.1) := by
    rw [show
      (fun pair : (V → ℝ) × Option ↥H =>
        GeneralFinitePDMP.applyMark
          (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age)
          pair.2 pair.1) =
      (fun pair : (V → ℝ) × Option ↥H =>
        applyMark pair.2 pair.1) by
          funext pair
          cases pair.2 <;> rfl]
    exact measurable_applyMark
  have hsingleApply : Measurable singleApply :=
    (GeneralFinitePDMP.measurable_timedApplyMark
      (fun (edge : ↥H) (age : V → ℝ) => resetEdge edge age)
      hsingleBase).comp (measurable_const.prodMk measurable_id)
  unfold timedGlobalAttractiveResetKernel clampedTimedSingleResetKernel
  rw [GeneralFinitePDMP.resetKernel_apply_eq_map_markPMF,
    GeneralFinitePDMP.resetKernel_apply_eq_map_markPMF]
  change
    ((timedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hanti hglobal state).toMeasure.map coupledApply).map
        timedUpperProjection =
      (timedSingleMarkPMF H coefficient hazard M Λ hΛ hcoefficient hhazard
        hglobal (timedUpperProjection state)).toMeasure.map singleApply
  let paired :=
    (timedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hanti hglobal state).map coupledApply
  rw [PMF.toMeasure_map coupledApply _ hcoupledApply]
  rw [PMF.toMeasure_map timedUpperProjection paired
    measurable_timedUpperProjection]
  rw [PMF.toMeasure_map singleApply _ hsingleApply]
  exact congrArg PMF.toMeasure
    (timedGlobalAttractiveResetPMF_map_upper H coefficient hazard M Λ hΛ
      hcoefficient hhazard hanti hglobal state)

/-- Exponential-flow part of the timed all-edge coupling. -/
noncomputable def timedGlobalAttractiveFlowKernel
    (Λ : ℝ) :
    Kernel (GeneralFinitePDMP.TimedState (OrderedPairState V))
      (GeneralFinitePDMP.TimedState (OrderedPairState V)) :=
  GeneralFinitePDMP.exponentialFlowKernel
    (GeneralFinitePDMP.timedFlow globalAttractiveFlow) Λ
    (GeneralFinitePDMP.measurable_timedFlow
      (globalAttractiveFlow (V := V))
      (measurable_globalAttractiveFlow (V := V)))

/-- Exponential-flow part of the clamped timed one-copy presentation. -/
noncomputable def clampedTimedSingleFlowKernel
    (Λ : ℝ) : Kernel (TimedAgeState V) (TimedAgeState V) :=
  GeneralFinitePDMP.exponentialFlowKernel clampedTimedAgeFlow Λ
    measurable_clampedTimedAgeFlow

omit [DecidableEq V] in
theorem timedGlobalAttractiveFlowKernel_isMarkov
    (Λ : ℝ) (hΛ : 0 < Λ) :
    IsMarkovKernel (timedGlobalAttractiveFlowKernel (V := V) Λ) := by
  unfold timedGlobalAttractiveFlowKernel
  exact GeneralFinitePDMP.exponentialFlowKernel_isMarkov _ Λ hΛ _

omit [DecidableEq V] in
theorem clampedTimedSingleFlowKernel_isMarkov
    (Λ : ℝ) (hΛ : 0 < Λ) :
    IsMarkovKernel (clampedTimedSingleFlowKernel (V := V) Λ) := by
  unfold clampedTimedSingleFlowKernel
  exact GeneralFinitePDMP.exponentialFlowKernel_isMarkov _ Λ hΛ _

omit [Fintype V] [DecidableEq V] in
theorem timedLowerProjection_timedFlow
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V))
    (gap : ℝ) :
    timedLowerProjection
        (GeneralFinitePDMP.timedFlow globalAttractiveFlow state gap) =
      clampedTimedAgeFlow (timedLowerProjection state) gap := by
  rfl

omit [Fintype V] [DecidableEq V] in
theorem timedUpperProjection_timedFlow
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V))
    (gap : ℝ) :
    timedUpperProjection
        (GeneralFinitePDMP.timedFlow globalAttractiveFlow state gap) =
      clampedTimedAgeFlow (timedUpperProjection state) gap := by
  rfl

omit [DecidableEq V] in
theorem timedGlobalAttractiveFlowKernel_apply
    (Λ : ℝ) (hΛ : 0 < Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    timedGlobalAttractiveFlowKernel (V := V) Λ state =
      (expMeasure Λ).map
        (GeneralFinitePDMP.timedFlow globalAttractiveFlow state) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  let output :=
    GeneralFinitePDMP.timedFlow globalAttractiveFlow state
  have htimed :=
    GeneralFinitePDMP.measurable_timedFlow
      (globalAttractiveFlow (V := V))
      (measurable_globalAttractiveFlow (V := V))
  have houtput : Measurable output :=
    htimed.comp (measurable_const.prodMk measurable_id)
  unfold timedGlobalAttractiveFlowKernel
    GeneralFinitePDMP.exponentialFlowKernel
  rw [Kernel.map_apply _ htimed]
  ext s hs
  rw [Measure.map_apply htimed hs]
  have hpre : MeasurableSet
      ((fun pair :
        GeneralFinitePDMP.TimedState (OrderedPairState V) × ℝ =>
          GeneralFinitePDMP.timedFlow globalAttractiveFlow pair.1 pair.2) ⁻¹'
        s) := hs.preimage htimed
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply, Kernel.const_apply]
  rw [lintegral_dirac']
  · rw [Measure.map_apply houtput hs]
    rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft
        (GeneralFinitePDMP.TimedState (OrderedPairState V))
        (Kernel.const
          (GeneralFinitePDMP.TimedState (OrderedPairState V))
          (expMeasure Λ))) hpre state

omit [DecidableEq V] in
theorem clampedTimedSingleFlowKernel_apply
    (Λ : ℝ) (hΛ : 0 < Λ) (state : TimedAgeState V) :
    clampedTimedSingleFlowKernel (V := V) Λ state =
      (expMeasure Λ).map (clampedTimedAgeFlow state) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  let output := clampedTimedAgeFlow state
  have houtput : Measurable output :=
    measurable_clampedTimedAgeFlow.comp
      (measurable_const.prodMk measurable_id)
  unfold clampedTimedSingleFlowKernel
    GeneralFinitePDMP.exponentialFlowKernel
  rw [Kernel.map_apply _ measurable_clampedTimedAgeFlow]
  ext s hs
  rw [Measure.map_apply measurable_clampedTimedAgeFlow hs]
  have hpre : MeasurableSet
      ((fun pair : TimedAgeState V × ℝ =>
        clampedTimedAgeFlow pair.1 pair.2) ⁻¹' s) :=
    hs.preimage measurable_clampedTimedAgeFlow
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply, Kernel.const_apply]
  rw [lintegral_dirac']
  · rw [Measure.map_apply houtput hs]
    rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (TimedAgeState V)
        (Kernel.const (TimedAgeState V) (expMeasure Λ))) hpre state

omit [DecidableEq V] in
/-- The lower coordinate and timestamp of the coupled exponential flow have
the clamped one-copy exponential-flow law. -/
theorem timedGlobalAttractiveFlowKernel_map_lower
    (Λ : ℝ) (hΛ : 0 < Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    (timedGlobalAttractiveFlowKernel (V := V) Λ state).map
        timedLowerProjection =
      clampedTimedSingleFlowKernel (V := V) Λ
        (timedLowerProjection state) := by
  rw [timedGlobalAttractiveFlowKernel_apply Λ hΛ,
    clampedTimedSingleFlowKernel_apply Λ hΛ]
  have hflowState :
      Measurable (GeneralFinitePDMP.timedFlow globalAttractiveFlow state) :=
    (GeneralFinitePDMP.measurable_timedFlow
      (globalAttractiveFlow (V := V))
      (measurable_globalAttractiveFlow (V := V))).comp
      (measurable_const.prodMk measurable_id)
  rw [Measure.map_map measurable_timedLowerProjection hflowState]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall fun gap =>
    timedLowerProjection_timedFlow state gap

omit [DecidableEq V] in
/-- The analogous upper coordinate and timestamp flow law. -/
theorem timedGlobalAttractiveFlowKernel_map_upper
    (Λ : ℝ) (hΛ : 0 < Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    (timedGlobalAttractiveFlowKernel (V := V) Λ state).map
        timedUpperProjection =
      clampedTimedSingleFlowKernel (V := V) Λ
        (timedUpperProjection state) := by
  rw [timedGlobalAttractiveFlowKernel_apply Λ hΛ,
    clampedTimedSingleFlowKernel_apply Λ hΛ]
  have hflowState :
      Measurable (GeneralFinitePDMP.timedFlow globalAttractiveFlow state) :=
    (GeneralFinitePDMP.measurable_timedFlow
      (globalAttractiveFlow (V := V))
      (measurable_globalAttractiveFlow (V := V))).comp
      (measurable_const.prodMk measurable_id)
  rw [Measure.map_map measurable_timedUpperProjection hflowState]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall fun gap =>
    timedUpperProjection_timedFlow state gap

/-- Exact lower timed-state marginal of one complete all-edge candidate. -/
theorem timedGlobalAttractiveCandidateKernel_map_lower
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    (timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
        timedLowerProjection =
      clampedTimedSingleCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal
          (timedLowerProjection state) := by
  let coupledReset :=
    timedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hanti hglobal
  let singleReset :=
    clampedTimedSingleResetKernel H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hglobal
  let coupledFlow := timedGlobalAttractiveFlowKernel (V := V) Λ
  let singleFlow := clampedTimedSingleFlowKernel (V := V) Λ
  letI : IsMarkovKernel coupledReset :=
    timedGlobalAttractiveResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel singleReset :=
    clampedTimedSingleResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel coupledFlow :=
    timedGlobalAttractiveFlowKernel_isMarkov Λ hΛ
  change ((coupledFlow state).bind coupledReset).map timedLowerProjection =
    (singleFlow (timedLowerProjection state)).bind singleReset
  calc
    _ = ((coupledFlow state).map timedLowerProjection).bind singleReset :=
      map_bind_eq_bind_map_of_intertwining (coupledFlow state)
        coupledReset singleReset timedLowerProjection
        measurable_timedLowerProjection
        (timedGlobalAttractiveResetKernel_map_lower H coefficient hazard M Λ
          hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal)
    _ = _ := by
      rw [timedGlobalAttractiveFlowKernel_map_lower Λ hΛ]

/-- Exact upper timed-state marginal of one complete all-edge candidate. -/
theorem timedGlobalAttractiveCandidateKernel_map_upper
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    (timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
        timedUpperProjection =
      clampedTimedSingleCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal
          (timedUpperProjection state) := by
  let coupledReset :=
    timedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hanti hglobal
  let singleReset :=
    clampedTimedSingleResetKernel H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hglobal
  let coupledFlow := timedGlobalAttractiveFlowKernel (V := V) Λ
  let singleFlow := clampedTimedSingleFlowKernel (V := V) Λ
  letI : IsMarkovKernel coupledReset :=
    timedGlobalAttractiveResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel singleReset :=
    clampedTimedSingleResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel coupledFlow :=
    timedGlobalAttractiveFlowKernel_isMarkov Λ hΛ
  change ((coupledFlow state).bind coupledReset).map timedUpperProjection =
    (singleFlow (timedUpperProjection state)).bind singleReset
  calc
    _ = ((coupledFlow state).map timedUpperProjection).bind singleReset :=
      map_bind_eq_bind_map_of_intertwining (coupledFlow state)
        coupledReset singleReset timedUpperProjection
        measurable_timedUpperProjection
        (timedGlobalAttractiveResetKernel_map_upper H coefficient hazard M Λ
          hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal)
    _ = _ := by
      rw [timedGlobalAttractiveFlowKernel_map_upper Λ hΛ]

omit [DecidableEq V] in
/-- Explicit one-copy timed exponential-flow law. -/
theorem exponentialTimedAgeFlowKernel_apply'
    (Λ : ℝ) (hΛ : 0 < Λ) (state : TimedAgeState V) :
    exponentialTimedAgeFlowKernel (V := V) Λ state =
      (expMeasure Λ).map (timedAgeFlow state) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  have houtput : Measurable (timedAgeFlow state) :=
    measurable_timedAgeFlow.comp
      (measurable_const.prodMk measurable_id)
  unfold exponentialTimedAgeFlowKernel
  rw [Kernel.map_apply _ measurable_timedAgeFlow]
  ext s hs
  rw [Measure.map_apply measurable_timedAgeFlow hs]
  have hpre : MeasurableSet
      ((fun pair : TimedAgeState V × ℝ =>
        timedAgeFlow pair.1 pair.2) ⁻¹' s) :=
    hs.preimage measurable_timedAgeFlow
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply, Kernel.const_apply]
  rw [lintegral_dirac']
  · rw [Measure.map_apply houtput hs]
    rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (TimedAgeState V)
        (Kernel.const (TimedAgeState V) (expMeasure Λ))) hpre state

omit [DecidableEq V] in
/-- Clamping the gap at zero does not change the timed exponential-flow
kernel, because a positive-rate exponential variable is positive almost
surely. -/
theorem clampedTimedSingleFlowKernel_eq_exponential
    (Λ : ℝ) (hΛ : 0 < Λ) :
    clampedTimedSingleFlowKernel (V := V) Λ =
      exponentialTimedAgeFlowKernel (V := V) Λ := by
  ext state s hs
  rw [clampedTimedSingleFlowKernel_apply Λ hΛ,
    exponentialTimedAgeFlowKernel_apply' Λ hΛ]
  have hclamped : Measurable (clampedTimedAgeFlow state) :=
    measurable_clampedTimedAgeFlow.comp
      (measurable_const.prodMk measurable_id)
  have horiginal : Measurable (timedAgeFlow state) :=
    measurable_timedAgeFlow.comp
      (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hclamped hs, Measure.map_apply horiginal hs]
  apply measure_congr
  filter_upwards [ae_expMeasure_pos Λ hΛ] with gap hgap
  have heq :
      clampedTimedAgeFlow state gap = timedAgeFlow state gap := by
    unfold clampedTimedAgeFlow timedAgeFlow
    rw [max_eq_left hgap.le]
  apply propext
  change clampedTimedAgeFlow state gap ∈ s ↔ timedAgeFlow state gap ∈ s
  rw [heq]

/-- Fixed-state explicit PMF representation of the existing bounded timed
reset kernel. -/
theorem boundedUniformizedTimedResetKernel_apply_eq_markPMF
    (H : Hypergraph V)
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    boundedUniformizedTimedResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal state =
      (boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hglobal state.1).toMeasure.map
        (fun mark => timedApplyMark mark state) := by
  let ageMarks :=
    boundedUniformizedMarkKernel H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel ageMarks :=
    boundedUniformizedMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  let timedMarks : Kernel (TimedAgeState V) (Option ↥H) :=
    Kernel.comap ageMarks Prod.fst measurable_fst
  letI : IsMarkovKernel timedMarks := by
    dsimp [timedMarks]
    infer_instance
  unfold boundedUniformizedTimedResetKernel
  rw [Kernel.map_apply _ measurable_timedApplyMark]
  ext s hs
  let output : Option ↥H → TimedAgeState V :=
    fun mark => timedApplyMark mark state
  have houtput : Measurable output :=
    measurable_timedApplyMark.comp
      (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply measurable_timedApplyMark hs]
  rw [Measure.map_apply houtput hs]
  have hpre : MeasurableSet
      ((fun input : TimedAgeState V × Option ↥H =>
        timedApplyMark input.2 input.1) ⁻¹' s) :=
    hs.preimage measurable_timedApplyMark
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply]
  rw [lintegral_dirac']
  · rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (TimedAgeState V) timedMarks) hpre state

/-- The generic clamped one-copy reset presentation is exactly the reset
kernel already used by the bounded finite renewal PDMP. -/
theorem clampedTimedSingleResetKernel_eq_bounded
    (H : Hypergraph V)
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    clampedTimedSingleResetKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal =
      boundedUniformizedTimedResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal := by
  ext state s hs
  unfold clampedTimedSingleResetKernel
  rw [GeneralFinitePDMP.resetKernel_apply_eq_map_markPMF,
    boundedUniformizedTimedResetKernel_apply_eq_markPMF]
  rw [timedSingleMarkPMF_eq_bounded H coefficient hazard M Λ hΛ
    hcoefficient hhazard hglobal state]
  apply congrArg (fun μ : Measure (TimedAgeState V) => μ s)
  apply Measure.map_congr
  exact Filter.Eventually.of_forall fun mark => by cases mark <;> rfl

/-- Consequently the complete clamped generic one-copy candidate is exactly
the original bounded timed candidate kernel. -/
theorem clampedTimedSingleCandidateKernel_eq_bounded
    (H : Hypergraph V)
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    clampedTimedSingleCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal =
      boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal := by
  change Kernel.comp
      (clampedTimedSingleResetKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal)
      (clampedTimedSingleFlowKernel (V := V) Λ) =
    Kernel.comp
      (boundedUniformizedTimedResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal)
      (exponentialTimedAgeFlowKernel (V := V) Λ)
  rw [clampedTimedSingleResetKernel_eq_bounded H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal]
  rw [clampedTimedSingleFlowKernel_eq_exponential Λ hΛ]

/-- Direct lower marginal identification with the original bounded timed
finite-PDMP candidate kernel. -/
theorem timedGlobalAttractiveCandidateKernel_map_lower_eq_bounded
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    (timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
        timedLowerProjection =
      boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal
          (timedLowerProjection state) := by
  rw [timedGlobalAttractiveCandidateKernel_map_lower H coefficient hazard M Λ
    hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal]
  rw [clampedTimedSingleCandidateKernel_eq_bounded H coefficient hazard M Λ
    hΛ hcoefficient hhazard hhazardMeasurable hglobal]

/-- Direct upper marginal identification with the original bounded timed
finite-PDMP candidate kernel. -/
theorem timedGlobalAttractiveCandidateKernel_map_upper_eq_bounded
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    (timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state).map
        timedUpperProjection =
      boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal
          (timedUpperProjection state) := by
  rw [timedGlobalAttractiveCandidateKernel_map_upper H coefficient hazard M Λ
    hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal]
  rw [clampedTimedSingleCandidateKernel_eq_bounded H coefficient hazard M Λ
    hΛ hcoefficient hhazard hhazardMeasurable hglobal]

/-- At every candidate index, the lower timed-coordinate marginal of the
complete all-edge coupling is the original bounded one-copy timed
trajectory marginal. -/
theorem timedGlobalAttractiveTrajectory_map_lower_at
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) (n : ℕ) :
    ((timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial).map
        (fun path => path n)).map timedLowerProjection =
      (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial.1.1).map
        (fun path => path n) := by
  let coupledK :=
    timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  let singleK :=
    boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel coupledK :=
    timedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel singleK :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ
      hΛ hcoefficient hhazard hhazardMeasurable hglobal
  let coupledμ :=
    homogeneousTrajectoryMeasure coupledK (initial, 0)
  let singleμ :=
    homogeneousTrajectoryMeasure singleK (initial.1.1, 0)
  change ((coupledμ.map (fun path => path n)).map timedLowerProjection) =
    singleμ.map (fun path => path n)
  induction n with
  | zero =>
      rw [homogeneousTrajectoryMeasure_map_zero,
        homogeneousTrajectoryMeasure_map_zero]
      rw [Measure.map_dirac' measurable_timedLowerProjection]
      rfl
  | succ n ih =>
      rw [homogeneousTrajectoryMeasure_map_succ,
        homogeneousTrajectoryMeasure_map_succ]
      change (((coupledμ.map (fun path => path n)).bind coupledK).map
        timedLowerProjection) =
          (singleμ.map (fun path => path n)).bind singleK
      calc
        _ = ((coupledμ.map (fun path => path n)).map
            timedLowerProjection).bind singleK :=
          map_bind_eq_bind_map_of_intertwining
            (coupledμ.map (fun path => path n)) coupledK singleK
            timedLowerProjection measurable_timedLowerProjection
            (timedGlobalAttractiveCandidateKernel_map_lower_eq_bounded
              H coefficient hazard M Λ hΛ hcoefficient hhazard
              hhazardMeasurable hanti hglobal)
        _ = _ := by rw [ih]

/-- The analogous exact upper timed-coordinate trajectory marginal. -/
theorem timedGlobalAttractiveTrajectory_map_upper_at
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) (n : ℕ) :
    ((timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial).map
        (fun path => path n)).map timedUpperProjection =
      (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial.1.2).map
        (fun path => path n) := by
  let coupledK :=
    timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  let singleK :=
    boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel coupledK :=
    timedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel singleK :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ
      hΛ hcoefficient hhazard hhazardMeasurable hglobal
  let coupledμ :=
    homogeneousTrajectoryMeasure coupledK (initial, 0)
  let singleμ :=
    homogeneousTrajectoryMeasure singleK (initial.1.2, 0)
  change ((coupledμ.map (fun path => path n)).map timedUpperProjection) =
    singleμ.map (fun path => path n)
  induction n with
  | zero =>
      rw [homogeneousTrajectoryMeasure_map_zero,
        homogeneousTrajectoryMeasure_map_zero]
      rw [Measure.map_dirac' measurable_timedUpperProjection]
      rfl
  | succ n ih =>
      rw [homogeneousTrajectoryMeasure_map_succ,
        homogeneousTrajectoryMeasure_map_succ]
      change (((coupledμ.map (fun path => path n)).bind coupledK).map
        timedUpperProjection) =
          (singleμ.map (fun path => path n)).bind singleK
      calc
        _ = ((coupledμ.map (fun path => path n)).map
            timedUpperProjection).bind singleK :=
          map_bind_eq_bind_map_of_intertwining
            (coupledμ.map (fun path => path n)) coupledK singleK
            timedUpperProjection measurable_timedUpperProjection
            (timedGlobalAttractiveCandidateKernel_map_upper_eq_bounded
              H coefficient hazard M Λ hΛ hcoefficient hhazard
              hhazardMeasurable hanti hglobal)
        _ = _ := by rw [ih]

/-- Coordinatewise projection of the entire lower timed candidate skeleton
has exactly the original one-copy timed trajectory law. -/
theorem timedGlobalAttractiveTrajectory_map_lower_path
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) :
    (timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial).map
        (fun path n => timedLowerProjection (path n)) =
      boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial.1.1 := by
  let coupledK :=
    timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  let singleK :=
    boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel coupledK :=
    timedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel singleK :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ
      hΛ hcoefficient hhazard hhazardMeasurable hglobal
  let initialCoupled : Measure
      (GeneralFinitePDMP.TimedState (OrderedPairState V)) :=
    Measure.dirac (initial, 0)
  let initialSingle : Measure (TimedAgeState V) :=
    Measure.dirac (initial.1.1, 0)
  letI : IsProbabilityMeasure initialCoupled := by
    dsimp [initialCoupled]
    infer_instance
  letI : IsProbabilityMeasure initialSingle := by
    dsimp [initialSingle]
    infer_instance
  have hinitial : initialCoupled.map timedLowerProjection = initialSingle := by
    dsimp [initialCoupled, initialSingle]
    rw [Measure.map_dirac' measurable_timedLowerProjection]
    rfl
  simpa [timedGlobalAttractiveTrajectoryMeasure,
    GeneralFinitePDMP.timedTrajectoryMeasure,
    homogeneousTrajectoryMeasure, initialCoupled, initialSingle,
    boundedUniformizedTimedCandidateTrajectoryMeasure, coupledK, singleK]
    using
      (AgePDE.homogeneousTrajectoryMeasureFrom_map_path_of_intertwining
        coupledK singleK timedLowerProjection measurable_timedLowerProjection
        initialCoupled initialSingle hinitial
        (timedGlobalAttractiveCandidateKernel_map_lower_eq_bounded
          H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hanti hglobal))

/-- Coordinatewise projection of the entire upper timed candidate skeleton
has exactly the original one-copy timed trajectory law. -/
theorem timedGlobalAttractiveTrajectory_map_upper_path
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) :
    (timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial).map
        (fun path n => timedUpperProjection (path n)) =
      boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial.1.2 := by
  let coupledK :=
    timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  let singleK :=
    boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel coupledK :=
    timedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel singleK :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ
      hΛ hcoefficient hhazard hhazardMeasurable hglobal
  let initialCoupled : Measure
      (GeneralFinitePDMP.TimedState (OrderedPairState V)) :=
    Measure.dirac (initial, 0)
  let initialSingle : Measure (TimedAgeState V) :=
    Measure.dirac (initial.1.2, 0)
  letI : IsProbabilityMeasure initialCoupled := by
    dsimp [initialCoupled]
    infer_instance
  letI : IsProbabilityMeasure initialSingle := by
    dsimp [initialSingle]
    infer_instance
  have hinitial : initialCoupled.map timedUpperProjection = initialSingle := by
    dsimp [initialCoupled, initialSingle]
    rw [Measure.map_dirac' measurable_timedUpperProjection]
    rfl
  simpa [timedGlobalAttractiveTrajectoryMeasure,
    GeneralFinitePDMP.timedTrajectoryMeasure,
    homogeneousTrajectoryMeasure, initialCoupled, initialSingle,
    boundedUniformizedTimedCandidateTrajectoryMeasure, coupledK, singleK]
    using
      (AgePDE.homogeneousTrajectoryMeasureFrom_map_path_of_intertwining
        coupledK singleK timedUpperProjection measurable_timedUpperProjection
        initialCoupled initialSingle hinitial
        (timedGlobalAttractiveCandidateKernel_map_upper_eq_bounded
          H coefficient hazard M Λ hΛ hcoefficient hhazard
          hhazardMeasurable hanti hglobal))

/-- Coordinatewise lower projection of a timed path. -/
def timedLowerPath
    (path : ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    ℕ → TimedAgeState V :=
  fun n => timedLowerProjection (path n)

/-- Coordinatewise upper projection of a timed path. -/
def timedUpperPath
    (path : ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    ℕ → TimedAgeState V :=
  fun n => timedUpperProjection (path n)

omit [Fintype V] [DecidableEq V] in
theorem measurable_timedLowerPath :
    Measurable (timedLowerPath :
      (ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V)) →
        ℕ → TimedAgeState V) := by
  apply measurable_pi_iff.2
  intro n
  exact measurable_timedLowerProjection.comp (measurable_pi_apply n)

omit [Fintype V] [DecidableEq V] in
theorem measurable_timedUpperPath :
    Measurable (timedUpperPath :
      (ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V)) →
        ℕ → TimedAgeState V) := by
  apply measurable_pi_iff.2
  intro n
  exact measurable_timedUpperProjection.comp (measurable_pi_apply n)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem timedLowerPath_time
    (path : ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V)) (n : ℕ) :
    (timedLowerPath path n).2 = (path n).2 := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem timedUpperPath_time
    (path : ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V)) (n : ℕ) :
    (timedUpperPath path n).2 = (path n).2 := rfl

omit [Fintype V] [DecidableEq V] in
theorem timedCandidateIndicesUpTo_lowerPath
    (path : ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V)) (T : ℝ) :
    GeneralFinitePDMP.timedCandidateIndicesUpTo (timedLowerPath path) T =
      GeneralFinitePDMP.timedCandidateIndicesUpTo path T := by
  rfl

omit [Fintype V] [DecidableEq V] in
theorem timedCandidateIndicesUpTo_upperPath
    (path : ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V)) (T : ℝ) :
    GeneralFinitePDMP.timedCandidateIndicesUpTo (timedUpperPath path) T =
      GeneralFinitePDMP.timedCandidateIndicesUpTo path T := by
  rfl

omit [Fintype V] [DecidableEq V] in
theorem lastTimedCandidateIndex_lowerPath
    (path : ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V)) (T : ℝ) :
    GeneralFinitePDMP.lastTimedCandidateIndex (timedLowerPath path) T =
      GeneralFinitePDMP.lastTimedCandidateIndex path T := by
  unfold GeneralFinitePDMP.lastTimedCandidateIndex
  rw [timedCandidateIndicesUpTo_lowerPath]

omit [Fintype V] [DecidableEq V] in
theorem lastTimedCandidateIndex_upperPath
    (path : ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V)) (T : ℝ) :
    GeneralFinitePDMP.lastTimedCandidateIndex (timedUpperPath path) T =
      GeneralFinitePDMP.lastTimedCandidateIndex path T := by
  unfold GeneralFinitePDMP.lastTimedCandidateIndex
  rw [timedCandidateIndicesUpTo_upperPath]

/-- One-copy physical-time interpolation of a timed candidate skeleton. -/
def timedSinglePhysicalAge
    (path : ℕ → TimedAgeState V) (T : ℝ) : V → ℝ :=
  GeneralFinitePDMP.interpolatedPhysical
    (fun age gap => ageFlow age gap) path T

omit [Fintype V] [DecidableEq V] in
/-- On a regular candidate interval, physical interpolation commutes with
the lower coordinate projection. -/
theorem timedGlobalAttractivePhysicalState_lower
    (path : ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V))
    (T : ℝ) (hstrict : StrictMono fun n => (path n).2)
    (n : ℕ) (hlower : (path n).2 ≤ T)
    (hupper : T < (path (n + 1)).2) :
    (timedGlobalAttractivePhysicalState path T).1.1 =
      timedSinglePhysicalAge (timedLowerPath path) T := by
  have hstrictLower :
      StrictMono fun k => (timedLowerPath path k).2 := by
    simpa using hstrict
  rw [show timedGlobalAttractivePhysicalState path T =
      globalAttractiveFlow (path n).1 (T - (path n).2) by
    exact GeneralFinitePDMP.interpolatedPhysical_between_candidates
      globalAttractiveFlow path hstrict n T hlower hupper]
  rw [show timedSinglePhysicalAge (timedLowerPath path) T =
      ageFlow (timedLowerPath path n).1 (T - (timedLowerPath path n).2) by
    exact GeneralFinitePDMP.interpolatedPhysical_between_candidates
      (fun age gap => ageFlow age gap) (timedLowerPath path) hstrictLower n T
      hlower hupper]
  simp [globalAttractiveFlow, orderedPairFlow, timedLowerPath,
    timedLowerProjection, max_eq_left (sub_nonneg.mpr hlower)]

omit [Fintype V] [DecidableEq V] in
/-- The analogous physical interpolation identity for the upper
coordinate. -/
theorem timedGlobalAttractivePhysicalState_upper
    (path : ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V))
    (T : ℝ) (hstrict : StrictMono fun n => (path n).2)
    (n : ℕ) (hlower : (path n).2 ≤ T)
    (hupper : T < (path (n + 1)).2) :
    (timedGlobalAttractivePhysicalState path T).1.2 =
      timedSinglePhysicalAge (timedUpperPath path) T := by
  have hstrictUpper :
      StrictMono fun k => (timedUpperPath path k).2 := by
    simpa using hstrict
  rw [show timedGlobalAttractivePhysicalState path T =
      globalAttractiveFlow (path n).1 (T - (path n).2) by
    exact GeneralFinitePDMP.interpolatedPhysical_between_candidates
      globalAttractiveFlow path hstrict n T hlower hupper]
  rw [show timedSinglePhysicalAge (timedUpperPath path) T =
      ageFlow (timedUpperPath path n).1 (T - (timedUpperPath path n).2) by
    exact GeneralFinitePDMP.interpolatedPhysical_between_candidates
      (fun age gap => ageFlow age gap) (timedUpperPath path) hstrictUpper n T
      hlower hupper]
  simp [globalAttractiveFlow, orderedPairFlow, timedUpperPath,
    timedUpperProjection, max_eq_left (sub_nonneg.mpr hlower)]

/-- The one-copy physical interpolation is almost-everywhere measurable
under the original bounded timed candidate law. -/
theorem aemeasurable_timedSinglePhysicalAge
    (H : Hypergraph V)
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    AEMeasurable (fun path =>
      timedSinglePhysicalAge path T)
      (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial) := by
  let μ :=
    boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  apply GeneralFinitePDMP.aemeasurable_interpolatedPhysical_of_regular
    (fun age gap => ageFlow age gap) measurable_ageFlow μ T
  · filter_upwards [
      ae_boundedUniformizedTimedCandidateTrajectory_time_strictMono
        H coefficient hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable
          hglobal initial,
      ae_boundedUniformizedTimedCandidateTrajectory_nonexplosive
        H coefficient hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable
          hglobal initial] with path hstrict hfinite
    constructor
    · exact hstrict
    · simpa [GeneralFinitePDMP.timedCandidateIndicesUpTo,
        FinitePDMP.timedCandidateIndicesUpTo] using hfinite T
  · let K :=
      boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal
    letI : IsMarkovKernel K :=
      boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ
        hΛ hcoefficient hhazard hhazardMeasurable hglobal
    have hzeroMap :
        μ.map (fun path => path 0) = Measure.dirac (initial, 0) := by
      simpa [μ, boundedUniformizedTimedCandidateTrajectoryMeasure, K] using
        (homogeneousTrajectoryMeasure_map_zero K (initial, 0))
    have hzeroSet :
        MeasurableSet {state : TimedAgeState V | state.2 = 0} :=
      measurableSet_eq_fun measurable_snd measurable_const
    have hzero : ∀ᵐ path ∂μ, (path 0).2 = 0 := by
      change ∀ᵐ path ∂μ, path 0 ∈
        {state : TimedAgeState V | state.2 = 0}
      apply (ae_map_iff (measurable_pi_apply 0).aemeasurable hzeroSet).1
      rw [hzeroMap]
      exact (ae_dirac_iff hzeroSet).2 rfl
    filter_upwards [hzero] with path hp
    rw [hp]
    exact hT

/-- At every nonnegative horizon, almost every coupled skeleton has the
unique candidate interval needed for physical interpolation. -/
theorem ae_timedGlobalAttractiveTrajectory_interval
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ path ∂timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ
        hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal initial,
      ∃ n : ℕ, StrictMono (fun k => (path k).2) ∧
        (path n).2 ≤ T ∧ T < (path (n + 1)).2 := by
  let μ :=
    timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal initial
  let K :=
    timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel K :=
    timedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  have hzeroMap :
      μ.map (fun path => path 0) = Measure.dirac (initial, 0) := by
    simpa [μ, timedGlobalAttractiveTrajectoryMeasure,
      GeneralFinitePDMP.timedTrajectoryMeasure, K] using
      (homogeneousTrajectoryMeasure_map_zero K (initial, 0))
  have hzeroSet :
      MeasurableSet
        {state : GeneralFinitePDMP.TimedState (OrderedPairState V) |
          state.2 = 0} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hzero : ∀ᵐ path ∂μ, (path 0).2 = 0 := by
    change ∀ᵐ path ∂μ, path 0 ∈
      {state : GeneralFinitePDMP.TimedState (OrderedPairState V) |
        state.2 = 0}
    apply (ae_map_iff (measurable_pi_apply 0).aemeasurable hzeroSet).1
    rw [hzeroMap]
    exact (ae_dirac_iff hzeroSet).2 rfl
  filter_upwards [
    GeneralFinitePDMP.ae_timedTrajectoryMeasure_time_strictMono
      (fun state event =>
        timedGlobalAttractiveEventRate coefficient hazard state event)
      applyGlobalAttractiveEvent globalAttractiveFlow Λ hΛ
      (fun state event =>
        timedGlobalAttractiveEventRate_nonneg coefficient hazard hcoefficient
          (fun u a => (hhazard u a).1) hanti state event)
      (timedGlobalAttractiveEventRate_le H coefficient hazard M Λ hcoefficient
        hhazard hglobal)
      (fun event =>
        measurable_timedGlobalAttractiveEventRate coefficient hazard
          hhazardMeasurable event)
      (measurable_applyGlobalAttractiveEventMark (H := H))
      measurable_globalAttractiveFlow (initial, 0),
    ae_timedGlobalAttractiveTrajectory_nonexplosive H coefficient hazard M Λ
      hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal initial,
    hzero] with path hstrict hfinite hzeroPath
  obtain ⟨n, hlower, hupper⟩ :=
    GeneralFinitePDMP.exists_timedCandidate_interval path T (hfinite T) (by
      rw [hzeroPath]
      exact hT)
  exact ⟨n, hstrict, hlower, hupper⟩

/-- At fixed physical time, the lower coordinate of the complete all-edge
coupling has exactly the original one-copy physical interpolation law. -/
theorem timedGlobalAttractivePhysicalState_map_lower
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) (T : ℝ) (hT : 0 ≤ T) :
    (timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal initial).map
        (fun path => (timedGlobalAttractivePhysicalState path T).1.1) =
      (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial.1.1).map
        (fun path => timedSinglePhysicalAge path T) := by
  let μc :=
    timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal initial
  let μs :=
    boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial.1.1
  let F := timedLowerPath (V := V)
  let g := fun path : ℕ → TimedAgeState V => timedSinglePhysicalAge path T
  have hF : Measurable F := measurable_timedLowerPath
  have hpath : μc.map F = μs := by
    exact timedGlobalAttractiveTrajectory_map_lower_path H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal initial
  have hg : AEMeasurable g μs :=
    aemeasurable_timedSinglePhysicalAge H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal initial.1.1 T hT
  have hgMap : AEMeasurable g (μc.map F) := by
    rw [hpath]
    exact hg
  have heq : ∀ᵐ path ∂μc,
      (timedGlobalAttractivePhysicalState path T).1.1 =
        g (F path) := by
    filter_upwards [
      ae_timedGlobalAttractiveTrajectory_interval H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial T hT
      ] with path hinterval
    obtain ⟨n, hstrict, hlower, hupper⟩ := hinterval
    exact timedGlobalAttractivePhysicalState_lower path T hstrict n hlower
      hupper
  calc
    μc.map (fun path =>
        (timedGlobalAttractivePhysicalState path T).1.1) =
      μc.map (g ∘ F) := Measure.map_congr heq
    _ = (μc.map F).map g :=
      (hgMap.map_map_of_aemeasurable hF.aemeasurable).symm
    _ = μs.map g := by rw [hpath]

/-- The analogous exact upper physical-time marginal law. -/
theorem timedGlobalAttractivePhysicalState_map_upper
    (H : Hypergraph V)
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) (T : ℝ) (hT : 0 ≤ T) :
    (timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal initial).map
        (fun path => (timedGlobalAttractivePhysicalState path T).1.2) =
      (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial.1.2).map
        (fun path => timedSinglePhysicalAge path T) := by
  let μc :=
    timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal initial
  let μs :=
    boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial.1.2
  let F := timedUpperPath (V := V)
  let g := fun path : ℕ → TimedAgeState V => timedSinglePhysicalAge path T
  have hF : Measurable F := measurable_timedUpperPath
  have hpath : μc.map F = μs := by
    exact timedGlobalAttractiveTrajectory_map_upper_path H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal initial
  have hg : AEMeasurable g μs :=
    aemeasurable_timedSinglePhysicalAge H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal initial.1.2 T hT
  have hgMap : AEMeasurable g (μc.map F) := by
    rw [hpath]
    exact hg
  have heq : ∀ᵐ path ∂μc,
      (timedGlobalAttractivePhysicalState path T).1.2 =
        g (F path) := by
    filter_upwards [
      ae_timedGlobalAttractiveTrajectory_interval H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial T hT
      ] with path hinterval
    obtain ⟨n, hstrict, hlower, hupper⟩ := hinterval
    exact timedGlobalAttractivePhysicalState_upper path T hstrict n hlower
      hupper
  calc
    μc.map (fun path =>
        (timedGlobalAttractivePhysicalState path T).1.2) =
      μc.map (g ∘ F) := Measure.map_congr heq
    _ = (μc.map F).map g :=
      (hgMap.map_map_of_aemeasurable hF.aemeasurable).symm
    _ = μs.map g := by rw [hpath]



end

end Renewal.FinitePDMP
