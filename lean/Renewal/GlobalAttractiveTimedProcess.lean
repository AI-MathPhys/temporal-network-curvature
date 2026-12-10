import Renewal.GlobalAttractiveTrajectory
import Renewal.GeneralFinitePDMP

/-!
# Timed all-edge attractive finite PDMP

The all-edge common/excess coupling is represented as an instance of the
general finite-mark PDMP.  This retains elapsed physical time and prepares
the physical-time cutoff construction.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

set_option maxHeartbeats 12000000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Accepted all-edge event marks: `false` is a common reset and `true` is
the lower-only excess reset.  Rejection is supplied by the outer `Option` in
the general uniformization construction. -/
abbrev GlobalAttractiveEvent (H : Hypergraph V) := ↥H × Bool

def globalAttractiveEventRate
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (state : OrderedPairState V) :
    GlobalAttractiveEvent H → ℝ
  | (edge, false) => edgeIntensity coefficient hazard state.1.2 ↑edge
  | (edge, true) =>
      edgeIntensity coefficient hazard state.1.1 ↑edge -
        edgeIntensity coefficient hazard state.1.2 ↑edge

omit [Fintype V] [DecidableEq V] in
theorem globalAttractiveEventRate_nonneg
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (state : OrderedPairState V) (event : GlobalAttractiveEvent H) :
    0 ≤ globalAttractiveEventRate coefficient hazard state event := by
  rcases event with ⟨edge, mode⟩
  cases mode with
  | false =>
      exact edgeIntensity_nonneg coefficient hazard hcoefficient hhazard
        state.1.2 ↑edge
  | true =>
      exact sub_nonneg.mpr
        (edgeIntensity_antitone coefficient hazard hcoefficient hhazard hanti
          state.1.1 state.1.2 state.property.2 ↑edge)

omit [Fintype V] [DecidableEq V] in
theorem sum_globalAttractiveEventRate
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (state : OrderedPairState V) :
    ∑ event : GlobalAttractiveEvent H,
        globalAttractiveEventRate coefficient hazard state event =
      totalIntensity H coefficient hazard state.1.1 := by
  rw [Fintype.sum_prod_type]
  have hmode (edge : ↥H) :
      ∑ mode : Bool,
          globalAttractiveEventRate coefficient hazard state (edge, mode) =
        edgeIntensity coefficient hazard state.1.1 ↑edge := by
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [huniv]
    simp [globalAttractiveEventRate]
  simp_rw [hmode]
  exact sum_subtype_edgeIntensity H coefficient hazard state.1.1

omit [DecidableEq V] in
theorem measurable_globalAttractiveEventRate
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (event : GlobalAttractiveEvent H) :
    Measurable (fun state : OrderedPairState V =>
      globalAttractiveEventRate coefficient hazard state event) := by
  rcases event with ⟨edge, mode⟩
  cases mode with
  | false =>
      exact
        (measurable_edgeIntensity coefficient hazard hhazardMeasurable
          ↑edge).comp (measurable_snd.comp measurable_subtype_coe)
  | true =>
      exact
        ((measurable_edgeIntensity coefficient hazard hhazardMeasurable
          ↑edge).comp (measurable_fst.comp measurable_subtype_coe)).sub
        ((measurable_edgeIntensity coefficient hazard hhazardMeasurable
          ↑edge).comp (measurable_snd.comp measurable_subtype_coe))

/-- State update of an accepted event mark. -/
def applyGlobalAttractiveEvent
    {H : Hypergraph V}
    (event : GlobalAttractiveEvent H) (state : OrderedPairState V) :
    OrderedPairState V :=
  applyOrderedGlobalAttractiveMark (state, some event)

theorem measurable_applyGlobalAttractiveEventMark
    {H : Hypergraph V}
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)] :
    Measurable (fun pair :
      OrderedPairState V × Option (GlobalAttractiveEvent H) =>
        GeneralFinitePDMP.applyMark applyGlobalAttractiveEvent
          pair.2 pair.1) := by
  rw [show (fun pair :
      OrderedPairState V × Option (GlobalAttractiveEvent H) =>
        GeneralFinitePDMP.applyMark applyGlobalAttractiveEvent
          pair.2 pair.1) =
      (applyOrderedGlobalAttractiveMark :
        OrderedPairState V × GlobalAttractiveMark H → OrderedPairState V) by
    funext pair
    rcases pair with ⟨state, mark⟩
    cases mark with
    | none =>
        apply Subtype.ext
        simp [GeneralFinitePDMP.applyMark, applyOrderedGlobalAttractiveMark,
          GlobalAttractiveMark.operation, applyAttractiveOperation]
    | some event =>
        rfl]
  exact measurable_applyOrderedGlobalAttractiveMark

/-- Total simultaneous aging of an ordered pair during a candidate gap. -/
def globalAttractiveFlow (state : OrderedPairState V) (gap : ℝ) :
    OrderedPairState V :=
  orderedPairFlow (state, gap)

omit [DecidableEq V] in
theorem measurable_globalAttractiveFlow :
    Measurable (fun pair : OrderedPairState V × ℝ =>
      globalAttractiveFlow pair.1 pair.2) :=
  measurable_orderedPairFlow

/- The total accepted coupled-event rate is dominated by the same global
uniformization constant as the lower one-copy process. -/
omit [Fintype V] [DecidableEq V] in
theorem globalAttractiveEventRate_le
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M Λ : ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    GeneralFinitePDMP.totalMarkRate
        (fun (state : OrderedPairState V) (event : GlobalAttractiveEvent H) =>
          globalAttractiveEventRate coefficient hazard state event) state ≤ Λ := by
  rw [GeneralFinitePDMP.totalMarkRate,
    sum_globalAttractiveEventRate H coefficient hazard state]
  exact (totalIntensity_le_bound H coefficient hazard M hcoefficient
    hhazard state.1.1).trans hglobal

/-- General finite-mark PMF underlying the all-edge coupling. -/
noncomputable def generalGlobalAttractiveMarkPMF
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    PMF (GlobalAttractiveMark H) :=
  GeneralFinitePDMP.markPMF
    (fun state event =>
      globalAttractiveEventRate coefficient hazard state event)
    Λ hΛ
    (fun current event =>
      globalAttractiveEventRate_nonneg coefficient hazard hcoefficient
        (fun u a => (hhazard u a).1) hanti current event)
    (globalAttractiveEventRate_le H coefficient hazard M Λ hcoefficient
      hhazard hglobal) state

omit [Fintype V] [DecidableEq V] in
theorem generalGlobalAttractiveMarkProbability_eq
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (Λ : ℝ) (state : OrderedPairState V)
    (mark : GlobalAttractiveMark H) :
    GeneralFinitePDMP.markProbability
        (fun (state : OrderedPairState V) (event : GlobalAttractiveEvent H) =>
          globalAttractiveEventRate coefficient hazard state event)
        Λ state mark =
      globalAttractiveMarkProbability H coefficient hazard
        state.1.1 state.1.2 Λ mark := by
  cases mark with
  | none =>
      simp only [GeneralFinitePDMP.markProbability,
        globalAttractiveMarkProbability]
      rw [GeneralFinitePDMP.totalMarkRate,
        sum_globalAttractiveEventRate H coefficient hazard state]
  | some event =>
      rcases event with ⟨edge, mode⟩
      cases mode <;>
        rfl

/- The generic mark PMF is exactly the previously constructed all-edge
attractive mark PMF. -/
omit [Fintype V] [DecidableEq V] in
theorem generalGlobalAttractiveMarkPMF_eq_bounded
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hanti : ∀ u, Antitone (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : OrderedPairState V) :
    generalGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hanti hglobal state =
      boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
        hcoefficient hhazard hanti hglobal state := by
  apply PMF.ext
  intro mark
  rw [show generalGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
      hcoefficient hhazard hanti hglobal state mark =
      ENNReal.ofReal
        (GeneralFinitePDMP.markProbability
          (fun (current : OrderedPairState V)
              (event : GlobalAttractiveEvent H) =>
            globalAttractiveEventRate coefficient hazard current event)
          Λ state mark) by rfl]
  rw [generalGlobalAttractiveMarkProbability_eq,
    boundedGlobalAttractiveMarkPMF_apply]

/-- General finite-mark reset kernel of the all-edge coupling. -/
noncomputable def generalGlobalAttractiveResetKernel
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
    Kernel (OrderedPairState V) (OrderedPairState V) :=
  GeneralFinitePDMP.resetKernel
    (fun state event =>
      globalAttractiveEventRate coefficient hazard state event)
    applyGlobalAttractiveEvent Λ hΛ
    (fun state event =>
      globalAttractiveEventRate_nonneg coefficient hazard hcoefficient
        (fun u a => (hhazard u a).1) hanti state event)
    (globalAttractiveEventRate_le H coefficient hazard M Λ hcoefficient
      hhazard hglobal)
    (fun event =>
      measurable_globalAttractiveEventRate coefficient hazard
        hhazardMeasurable event)
    (measurable_applyGlobalAttractiveEventMark (H := H))

/-- General exponential-flow kernel of the all-edge coupling. -/
noncomputable def generalGlobalAttractiveFlowKernel
    (Λ : ℝ) :
    Kernel (OrderedPairState V) (OrderedPairState V) :=
  GeneralFinitePDMP.exponentialFlowKernel globalAttractiveFlow Λ
    measurable_globalAttractiveFlow

/-- The generic finite-mark presentation of one untimed all-edge attractive
candidate. -/
noncomputable def generalGlobalAttractiveCandidateKernel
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
    Kernel (OrderedPairState V) (OrderedPairState V) :=
  Kernel.comp
    (generalGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal)
    (generalGlobalAttractiveFlowKernel Λ)

theorem generalGlobalAttractiveCandidateKernel_isMarkov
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
      (generalGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal) := by
  unfold generalGlobalAttractiveCandidateKernel
  letI : IsMarkovKernel
      (generalGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal) := by
    unfold generalGlobalAttractiveResetKernel
    exact GeneralFinitePDMP.resetKernel_isMarkov _ _ Λ hΛ _ _ _ _
  letI : IsMarkovKernel
      (generalGlobalAttractiveFlowKernel (V := V) Λ) := by
    unfold generalGlobalAttractiveFlowKernel
    exact GeneralFinitePDMP.exponentialFlowKernel_isMarkov _ Λ hΛ _
  infer_instance

/- The generic accept/reject application is pointwise the same ordered
graphical operation used by the direct all-edge construction. -/
omit [Fintype V] in
theorem general_applyGlobalAttractiveEvent_eq
    {H : Hypergraph V}
    (state : OrderedPairState V) (mark : GlobalAttractiveMark H) :
    GeneralFinitePDMP.applyMark applyGlobalAttractiveEvent mark state =
      applyOrderedGlobalAttractiveMark (state, mark) := by
  cases mark with
  | none =>
      apply Subtype.ext
      simp [GeneralFinitePDMP.applyMark, applyOrderedGlobalAttractiveMark,
        GlobalAttractiveMark.operation, applyAttractiveOperation]
  | some event =>
      rfl

/-- Fixed-state equality of the generic and direct all-edge reset kernels. -/
theorem generalGlobalAttractiveResetKernel_apply_eq_bounded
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
    (state : OrderedPairState V) :
    generalGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state =
      boundedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state := by
  let rate : OrderedPairState V → GlobalAttractiveEvent H → ℝ :=
    fun state event =>
      globalAttractiveEventRate coefficient hazard state event
  let hrate : ∀ state event, 0 ≤ rate state event :=
    fun state event =>
      globalAttractiveEventRate_nonneg coefficient hazard hcoefficient
        (fun u a => (hhazard u a).1) hanti state event
  let hbound : ∀ state,
      GeneralFinitePDMP.totalMarkRate rate state ≤ Λ :=
    globalAttractiveEventRate_le H coefficient hazard M Λ hcoefficient
      hhazard hglobal
  let hrateMeasurable : ∀ event, Measurable (fun state => rate state event) :=
    fun event =>
      measurable_globalAttractiveEventRate coefficient hazard
        hhazardMeasurable event
  let happly : Measurable (fun pair :
      OrderedPairState V × Option (GlobalAttractiveEvent H) =>
        GeneralFinitePDMP.applyMark applyGlobalAttractiveEvent
          pair.2 pair.1) :=
    measurable_applyGlobalAttractiveEventMark
  unfold generalGlobalAttractiveResetKernel
  rw [GeneralFinitePDMP.resetKernel_apply_eq_map_markPMF
    rate applyGlobalAttractiveEvent Λ hΛ hrate hbound hrateMeasurable happly]
  rw [boundedGlobalAttractiveResetKernel_apply]
  let p := GeneralFinitePDMP.markPMF rate Λ hΛ hrate hbound state
  have hmarkApply : Measurable
      (fun mark : GlobalAttractiveMark H =>
        GeneralFinitePDMP.applyMark applyGlobalAttractiveEvent mark state) :=
    happly.comp (measurable_const.prodMk measurable_id)
  change p.toMeasure.map
      (fun mark =>
        GeneralFinitePDMP.applyMark applyGlobalAttractiveEvent mark state) =
    ((boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
      hcoefficient hhazard hanti hglobal state).map
      (fun mark => applyOrderedGlobalAttractiveMark (state, mark))).toMeasure
  rw [PMF.toMeasure_map
    (fun mark : GlobalAttractiveMark H =>
      GeneralFinitePDMP.applyMark applyGlobalAttractiveEvent mark state)
    p hmarkApply]
  apply congrArg PMF.toMeasure
  rw [show p =
      boundedGlobalAttractiveMarkPMF H coefficient hazard M Λ hΛ
        hcoefficient hhazard hanti hglobal state by
    exact generalGlobalAttractiveMarkPMF_eq_bounded H coefficient hazard M Λ
      hΛ hcoefficient hhazard hanti hglobal state]
  congr 1
  funext mark
  exact general_applyGlobalAttractiveEvent_eq state mark

/-- Kernel-level equality of the generic and direct reset presentations. -/
theorem generalGlobalAttractiveResetKernel_eq_bounded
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
    generalGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal =
      boundedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal := by
  ext state s hs
  rw [generalGlobalAttractiveResetKernel_apply_eq_bounded]

/- The generic exponential-flow presentation is the direct shared-flow
kernel. -/
omit [DecidableEq V] in
theorem generalGlobalAttractiveFlowKernel_eq
    (Λ : ℝ) :
    generalGlobalAttractiveFlowKernel (V := V) Λ =
      attractiveExponentialFlowKernel (V := V) Λ := by
  rfl

/-- Hence the generic finite-mark candidate is exactly the direct all-edge
attractive candidate kernel. -/
theorem generalGlobalAttractiveCandidateKernel_eq_bounded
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
    generalGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal =
      boundedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal := by
  unfold generalGlobalAttractiveCandidateKernel
    boundedGlobalAttractiveCandidateKernel
  rw [generalGlobalAttractiveResetKernel_eq_bounded,
    generalGlobalAttractiveFlowKernel_eq]

/-- Coupled event rate on an elapsed-time state; the rate is autonomous in
the timestamp. -/
def timedGlobalAttractiveEventRate
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V))
    (event : GlobalAttractiveEvent H) : ℝ :=
  globalAttractiveEventRate coefficient hazard state.1 event

omit [Fintype V] [DecidableEq V] in
theorem timedGlobalAttractiveEventRate_nonneg
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V))
    (event : GlobalAttractiveEvent H) :
    0 ≤ timedGlobalAttractiveEventRate coefficient hazard state event :=
  globalAttractiveEventRate_nonneg coefficient hazard hcoefficient hhazard
    hanti state.1 event

omit [Fintype V] [DecidableEq V] in
theorem timedGlobalAttractiveEventRate_le
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M Λ : ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    GeneralFinitePDMP.totalMarkRate
        (fun (current : GeneralFinitePDMP.TimedState (OrderedPairState V))
            (event : GlobalAttractiveEvent H) =>
          timedGlobalAttractiveEventRate coefficient hazard current event)
        state ≤ Λ :=
  globalAttractiveEventRate_le H coefficient hazard M Λ hcoefficient
    hhazard hglobal state.1

omit [DecidableEq V] in
theorem measurable_timedGlobalAttractiveEventRate
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (event : GlobalAttractiveEvent H) :
    Measurable
      (fun state : GeneralFinitePDMP.TimedState (OrderedPairState V) =>
        timedGlobalAttractiveEventRate coefficient hazard state event) :=
  (measurable_globalAttractiveEventRate coefficient hazard
    hhazardMeasurable event).comp measurable_fst

/-- Complete all-edge coupled candidate transition retaining elapsed
physical time. -/
noncomputable def timedGlobalAttractiveCandidateKernel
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
  GeneralFinitePDMP.timedCandidateKernel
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
    measurable_globalAttractiveFlow

theorem timedGlobalAttractiveCandidateKernel_isMarkov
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
      (timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal) := by
  unfold timedGlobalAttractiveCandidateKernel
  exact GeneralFinitePDMP.timedCandidateKernel_isMarkov _ _ _ Λ hΛ _ _ _ _ _

/-- Ionescu--Tulcea law of the complete elapsed-time all-edge coupling. -/
noncomputable def timedGlobalAttractiveTrajectoryMeasure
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
    Measure (ℕ →
      GeneralFinitePDMP.TimedState (OrderedPairState V)) :=
  GeneralFinitePDMP.timedTrajectoryMeasure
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
    measurable_globalAttractiveFlow (initial, 0)

theorem timedGlobalAttractiveTrajectoryMeasure_isProbability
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
    IsProbabilityMeasure
      (timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial) :=
  GeneralFinitePDMP.timedTrajectoryMeasure_isProbability _ _ _ Λ hΛ _ _ _ _ _
    (initial, 0)

/-- The timed all-edge coupling is non-explosive on every real horizon. -/
theorem ae_timedGlobalAttractiveTrajectory_nonexplosive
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
    ∀ᵐ path ∂timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ
        hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal initial,
      ∀ T : ℝ,
        (GeneralFinitePDMP.timedCandidateIndicesUpTo path T).Finite :=
  GeneralFinitePDMP.ae_timedTrajectoryMeasure_nonexplosive _ _ _ Λ hΛ _ _ _ _ _
    (initial, 0)

end

end Renewal.FinitePDMP
