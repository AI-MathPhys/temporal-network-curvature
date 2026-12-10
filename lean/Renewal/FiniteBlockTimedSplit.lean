import Renewal.FiniteBlockGraphicalSplit

/-!
# Timed baseline/residual splitting

The baseline/common-residual/lower-residual mark law is lifted to the timed
finite-PDMP construction.  Forgetting the source of a common reset gives
exactly the previously constructed all-edge attractive timed kernel and,
therefore, exactly the same complete candidate-skeleton law.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

set_option maxHeartbeats 12000000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Split graphical rates on a timestamped ordered state. -/
def timedBlockClockEventRate
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus : ℝ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    BlockClockEvent H → ℝ :=
  blockClockEventRate coefficient hazard qMinus state.1

omit [Fintype V] [DecidableEq V] in
theorem timedBlockClockEventRate_nonneg
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus : ℝ) (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V))
    (event : BlockClockEvent H) :
    0 ≤ timedBlockClockEventRate coefficient hazard qMinus state event :=
  blockClockEventRate_nonneg coefficient hazard qMinus hqMinus
    hcoefficient hhazard hanti hlowerBound state.1 event

omit [Fintype V] [DecidableEq V] in
theorem timedBlockClockEventRate_le
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus Λ : ℝ)
    (hbound : ∀ state : OrderedPairState V,
      totalIntensity H coefficient hazard state.1.1 ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    GeneralFinitePDMP.totalMarkRate
        (timedBlockClockEventRate (H := H) coefficient hazard qMinus)
        state ≤ Λ := by
  rw [GeneralFinitePDMP.totalMarkRate]
  change (∑ event : BlockClockEvent H,
    blockClockEventRate coefficient hazard qMinus state.1 event) ≤ Λ
  rw [
    sum_blockClockEventRate H coefficient hazard qMinus state.1]
  exact hbound state.1

omit [DecidableEq V] in
theorem measurable_timedBlockClockEventRate
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus : ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (event : BlockClockEvent H) :
    Measurable
      (fun state : GeneralFinitePDMP.TimedState (OrderedPairState V) =>
        timedBlockClockEventRate coefficient hazard qMinus state event) := by
  rcases event with ⟨edge, kind⟩
  cases kind with
  | baseline => exact measurable_const
  | commonResidual =>
      exact
        (((measurable_edgeIntensity coefficient hazard hhazardMeasurable
          (edge : Hyperedge V)).comp
            (measurable_snd.comp measurable_subtype_coe)).sub_const
              qMinus).comp measurable_fst
  | lowerResidual =>
      exact
        (((measurable_edgeIntensity coefficient hazard hhazardMeasurable
          (edge : Hyperedge V)).comp
            (measurable_fst.comp measurable_subtype_coe)).sub
          ((measurable_edgeIntensity coefficient hazard hhazardMeasurable
            (edge : Hyperedge V)).comp
              (measurable_snd.comp measurable_subtype_coe))).comp
                measurable_fst

/-- The split accepted-event reset is measurable whenever the finite mark
spaces carry their usual measurable singleton structure. -/
theorem measurable_applyBlockClockEventMark
    {H : Hypergraph V}
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)] :
    Measurable (fun pair :
      OrderedPairState V × Option (BlockClockEvent H) =>
        GeneralFinitePDMP.applyMark applyBlockClockEvent
          pair.2 pair.1) := by
  rw [show
      (fun pair : OrderedPairState V × Option (BlockClockEvent H) =>
        GeneralFinitePDMP.applyMark applyBlockClockEvent pair.2 pair.1) =
      (fun pair : OrderedPairState V × Option (BlockClockEvent H) =>
        GeneralFinitePDMP.applyMark applyGlobalAttractiveEvent
          (blockClockMarkProjection pair.2) pair.1) by
        funext pair
        exact applyMark_applyBlockClockEvent pair.2 pair.1]
  exact
    (measurable_applyGlobalAttractiveEventMark (H := H)).comp
      (measurable_fst.prodMk
        ((measurable_of_finite blockClockMarkProjection).comp measurable_snd))

/-- Reset kernel of the timestamped split presentation. -/
noncomputable def timedBlockClockResetKernel
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (GeneralFinitePDMP.TimedState (OrderedPairState V))
      (GeneralFinitePDMP.TimedState (OrderedPairState V)) :=
  GeneralFinitePDMP.resetKernel
    (timedBlockClockEventRate (H := H) coefficient hazard qMinus)
    (GeneralFinitePDMP.timedReset applyBlockClockEvent)
    Λ hΛ
    (timedBlockClockEventRate_nonneg coefficient hazard qMinus hqMinus
      hcoefficient (fun u a => (hhazard u a).1) hanti hlowerBound)
    (timedBlockClockEventRate_le H coefficient hazard qMinus Λ
      (fun state =>
        (totalIntensity_le_bound H coefficient hazard M hcoefficient
          hhazard state.1.1).trans hglobal))
    (measurable_timedBlockClockEventRate coefficient hazard qMinus
      hhazardMeasurable)
    (GeneralFinitePDMP.measurable_timedApplyMark applyBlockClockEvent
      (measurable_applyBlockClockEventMark (H := H)))

theorem timedBlockClockResetKernel_isMarkov
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (timedBlockClockResetKernel H coefficient hazard M qMinus Λ hΛ
        hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
        hglobal) := by
  unfold timedBlockClockResetKernel
  exact GeneralFinitePDMP.resetKernel_isMarkov _ _ Λ hΛ _ _ _ _

/-- The split and common/excess timed reset kernels agree pointwise. -/
theorem timedBlockClockResetKernel_apply_eq_global
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    timedBlockClockResetKernel H coefficient hazard M qMinus Λ hΛ hqMinus
        hcoefficient hhazard hhazardMeasurable hanti hlowerBound hglobal state =
      timedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal state := by
  let hbound : ∀ current : OrderedPairState V,
      totalIntensity H coefficient hazard current.1.1 ≤ Λ :=
    fun current =>
      (totalIntensity_le_bound H coefficient hazard M hcoefficient
        hhazard current.1.1).trans hglobal
  let split :=
    blockClockMarkPMF H coefficient hazard qMinus Λ hΛ hqMinus
      hcoefficient (fun u a => (hhazard u a).1) hanti hlowerBound
      hbound state.1
  let global :=
    GeneralFinitePDMP.markPMF
      (globalAttractiveEventRate coefficient hazard) Λ hΛ
      (globalAttractiveEventRate_nonneg coefficient hazard hcoefficient
        (fun u a => (hhazard u a).1) hanti)
      (by
        intro current
        rw [GeneralFinitePDMP.totalMarkRate,
          sum_globalAttractiveEventRate H coefficient hazard current]
        exact hbound current)
      state.1
  let splitApply :
      Option (BlockClockEvent H) →
        GeneralFinitePDMP.TimedState (OrderedPairState V) :=
    fun mark =>
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset applyBlockClockEvent) mark state
  let globalApply :
      Option (GlobalAttractiveEvent H) →
        GeneralFinitePDMP.TimedState (OrderedPairState V) :=
    fun mark =>
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset applyGlobalAttractiveEvent) mark state
  have hsplitApply : Measurable splitApply :=
    (GeneralFinitePDMP.measurable_timedApplyMark applyBlockClockEvent
      (measurable_applyBlockClockEventMark (H := H))).comp
        (measurable_const.prodMk measurable_id)
  have hglobalApply : Measurable globalApply :=
    (GeneralFinitePDMP.measurable_timedApplyMark applyGlobalAttractiveEvent
      (measurable_applyGlobalAttractiveEventMark (H := H))).comp
        (measurable_const.prodMk measurable_id)
  have hfun :
      splitApply = globalApply ∘ blockClockMarkProjection := by
    funext mark
    cases mark <;> rfl
  have hpmf : split.map splitApply = global.map globalApply := by
    calc
      split.map splitApply =
          split.map (globalApply ∘ blockClockMarkProjection) := by rw [hfun]
      _ = (split.map blockClockMarkProjection).map globalApply :=
        (PMF.map_comp blockClockMarkProjection split globalApply).symm
      _ = global.map globalApply := by
        rw [show split.map blockClockMarkProjection = global from
          blockClockMarkPMF_map_projection H coefficient hazard qMinus Λ hΛ
            hqMinus hcoefficient (fun u a => (hhazard u a).1) hanti
            hlowerBound hbound state.1]
  unfold timedBlockClockResetKernel timedGlobalAttractiveResetKernel
  rw [GeneralFinitePDMP.resetKernel_apply_eq_map_markPMF,
    GeneralFinitePDMP.resetKernel_apply_eq_map_markPMF]
  change split.toMeasure.map splitApply = global.toMeasure.map globalApply
  rw [PMF.toMeasure_map splitApply split hsplitApply,
    PMF.toMeasure_map globalApply global hglobalApply]
  exact congrArg PMF.toMeasure hpmf

/-- Equality of the full split and common/excess reset kernels. -/
theorem timedBlockClockResetKernel_eq_global
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    timedBlockClockResetKernel H coefficient hazard M qMinus Λ hΛ hqMinus
        hcoefficient hhazard hhazardMeasurable hanti hlowerBound hglobal =
      timedGlobalAttractiveResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal := by
  apply Kernel.ext
  intro state
  exact timedBlockClockResetKernel_apply_eq_global H coefficient hazard
    M qMinus Λ hΛ hqMinus hcoefficient hhazard hhazardMeasurable hanti
    hlowerBound hglobal state

/-- One timestamped candidate step in the split presentation. -/
noncomputable def timedBlockClockCandidateKernel
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (GeneralFinitePDMP.TimedState (OrderedPairState V))
      (GeneralFinitePDMP.TimedState (OrderedPairState V)) :=
  Kernel.comp
    (timedBlockClockResetKernel H coefficient hazard M qMinus Λ hΛ hqMinus
      hcoefficient hhazard hhazardMeasurable hanti hlowerBound hglobal)
    (timedGlobalAttractiveFlowKernel Λ)

/-- The complete split candidate step is definitionally the same process
law after its reset-kernel equality is used. -/
theorem timedBlockClockCandidateKernel_eq_global
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    timedBlockClockCandidateKernel H coefficient hazard M qMinus Λ hΛ
        hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
        hglobal =
      timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal := by
  unfold timedBlockClockCandidateKernel
  rw [timedBlockClockResetKernel_eq_global H coefficient hazard M qMinus Λ
    hΛ hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
    hglobal]
  rfl

/-- The split candidate kernel is Markov. -/
theorem timedBlockClockCandidateKernel_isMarkov
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (timedBlockClockCandidateKernel H coefficient hazard M qMinus Λ hΛ
        hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
        hglobal) := by
  rw [timedBlockClockCandidateKernel_eq_global H coefficient hazard M qMinus
    Λ hΛ hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
    hglobal]
  exact timedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard
    M Λ hΛ hcoefficient hhazard hhazardMeasurable hanti hglobal

/-- Complete timed candidate-skeleton law of the split presentation. -/
noncomputable def timedBlockClockTrajectoryMeasure
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) :
    Measure (ℕ →
      GeneralFinitePDMP.TimedState (OrderedPairState V)) := by
  let K :=
    timedBlockClockCandidateKernel H coefficient hazard M qMinus Λ hΛ
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hglobal
  letI : IsMarkovKernel K :=
    timedBlockClockCandidateKernel_isMarkov H coefficient hazard M qMinus Λ
      hΛ hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hglobal
  exact homogeneousTrajectoryMeasure K (initial, 0)

/-- The entire split timed skeleton has exactly the already established
all-edge attractive trajectory law. -/
theorem timedBlockClockTrajectoryMeasure_eq_global
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : OrderedPairState V) :
    timedBlockClockTrajectoryMeasure H coefficient hazard M qMinus Λ hΛ
        hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
        hglobal initial =
      timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hanti hglobal initial := by
  let Ksplit :=
    timedBlockClockCandidateKernel H coefficient hazard M qMinus Λ hΛ
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hglobal
  let Kglobal :=
    timedGlobalAttractiveCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  letI : IsMarkovKernel Ksplit :=
    timedBlockClockCandidateKernel_isMarkov H coefficient hazard M qMinus Λ
      hΛ hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hglobal
  letI : IsMarkovKernel Kglobal :=
    timedGlobalAttractiveCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hanti hglobal
  have hK : Ksplit = Kglobal :=
    timedBlockClockCandidateKernel_eq_global H coefficient hazard M qMinus Λ
      hΛ hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hglobal
  change homogeneousTrajectoryMeasure Ksplit (initial, 0) =
    homogeneousTrajectoryMeasure Kglobal (initial, 0)
  exact homogeneousTrajectoryMeasure_congr Ksplit Kglobal hK (initial, 0)

end

end Renewal.FinitePDMP
