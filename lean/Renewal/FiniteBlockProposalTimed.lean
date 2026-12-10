import Renewal.FiniteBlockProposalSplit

/-!
# Timed fixed-proposal presentation of the finite-block coupling

The state-independent baseline-edge/aggregate-residual proposal layer is
lifted to the timestamped finite-PDMP kernel.  After collapsing proposal
rejections, its one-step reset law is exactly the existing split-clock reset
law.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

set_option maxHeartbeats 12000000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A refined proposal acts through its accepted split-clock mark. -/
def applyBlockProposalOutcome
    {H : Hypergraph V}
    (outcome : BlockProposalOutcome H) (state : OrderedPairState V) :
    OrderedPairState V :=
  GeneralFinitePDMP.applyMark applyBlockClockEvent
    (blockProposalAcceptedMark outcome) state

omit [Fintype V] in
theorem applyMark_applyBlockProposalOutcome
    {H : Hypergraph V} (mark : Option (BlockProposalOutcome H))
    (state : OrderedPairState V) :
    GeneralFinitePDMP.applyMark applyBlockProposalOutcome mark state =
      GeneralFinitePDMP.applyMark applyBlockClockEvent
        (blockProposalOuterAcceptedMark mark) state := by
  cases mark <;> rfl

/-- Refined proposal rates on timestamped ordered states. -/
def timedBlockProposalOutcomeRate
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    BlockProposalOutcome H → ℝ :=
  blockProposalOutcomeRate H coefficient hazard qMinus residualRate state.1

omit [Fintype V] [DecidableEq V] in
theorem timedBlockProposalOutcomeRate_nonneg
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V))
    (outcome : BlockProposalOutcome H) :
    0 ≤ timedBlockProposalOutcomeRate coefficient hazard qMinus residualRate
      state outcome :=
  blockProposalOutcomeRate_nonneg H coefficient hazard qMinus residualRate
    hqMinus hcoefficient hhazard hanti hlowerBound hresidual state.1 outcome

omit [Fintype V] [DecidableEq V] in
theorem sum_timedBlockProposalOutcomeRate
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    GeneralFinitePDMP.totalMarkRate
        (timedBlockProposalOutcomeRate (H := H) coefficient hazard qMinus
          residualRate) state =
      totalBlockProposalRate H qMinus residualRate := by
  rw [GeneralFinitePDMP.totalMarkRate]
  exact sum_blockProposalOutcomeRate H coefficient hazard qMinus residualRate
    state.1

omit [DecidableEq V] in
theorem measurable_timedBlockProposalOutcomeRate
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (outcome : BlockProposalOutcome H) :
    Measurable (fun state :
      GeneralFinitePDMP.TimedState (OrderedPairState V) =>
        timedBlockProposalOutcomeRate coefficient hazard qMinus residualRate
          state outcome) := by
  rcases outcome with edge | residual
  · exact measurable_const
  · cases residual with
    | none =>
        change Measurable (fun state :
          GeneralFinitePDMP.TimedState (OrderedPairState V) =>
            residualRate -
              totalBlockResidualRate H coefficient hazard qMinus state.1)
        have hsum : Measurable (fun state :
            GeneralFinitePDMP.TimedState (OrderedPairState V) =>
              ∑ edge : ↥H,
                (edgeIntensity coefficient hazard state.1.1.1 edge -
                  qMinus)) :=
          Finset.measurable_sum _ fun edge _ =>
            (((measurable_edgeIntensity coefficient hazard
                hhazardMeasurable (edge : Hyperedge V)).comp
              (measurable_fst.comp measurable_subtype_coe)).sub_const
                qMinus).comp measurable_fst
        convert measurable_const.sub hsum using 1
        funext state
        rw [totalBlockResidualRate_eq]
    | some event =>
        rcases event with ⟨edge, mode⟩
        cases mode with
        | false =>
            exact measurable_timedBlockClockEventRate coefficient hazard
              qMinus hhazardMeasurable (edge, .commonResidual)
        | true =>
            exact measurable_timedBlockClockEventRate coefficient hazard
              qMinus hhazardMeasurable (edge, .lowerResidual)

/-- State-dependent refined mark kernel at a fixed proposal candidate. -/
noncomputable def timedBlockProposalMarkKernel
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate) :
    Kernel (GeneralFinitePDMP.TimedState (OrderedPairState V))
      (Option (BlockProposalOutcome H)) :=
  GeneralFinitePDMP.markKernel
    (timedBlockProposalOutcomeRate (H := H) coefficient hazard qMinus
      residualRate)
    (totalBlockProposalRate H qMinus residualRate) hproposal
    (timedBlockProposalOutcomeRate_nonneg H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hanti hlowerBound hresidual)
    (fun state => (sum_timedBlockProposalOutcomeRate H coefficient hazard
      qMinus residualRate state).le)
    (measurable_timedBlockProposalOutcomeRate H coefficient hazard qMinus
      residualRate hhazardMeasurable)

omit [DecidableEq V] in
theorem timedBlockProposalMarkKernel_isMarkov
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate) :
    IsMarkovKernel
      (timedBlockProposalMarkKernel H coefficient hazard qMinus residualRate
        hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
        hresidual hproposal) := by
  unfold timedBlockProposalMarkKernel
  exact GeneralFinitePDMP.markKernel_isMarkov _
    (totalBlockProposalRate H qMinus residualRate) hproposal _ _ _

/-- At every timestamped pre-reset state, the coarse proposal category has
the same fixed law. -/
theorem timedBlockProposalMarkKernel_map_outerKind
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus) (hresidualRate : 0 ≤ residualRate)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate) :
    (timedBlockProposalMarkKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal).map blockProposalOuterKind =
      Kernel.const
        (GeneralFinitePDMP.TimedState (OrderedPairState V))
        ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
          hproposal).map some).toMeasure := by
  apply Kernel.ext
  intro state
  unfold timedBlockProposalMarkKernel GeneralFinitePDMP.markKernel
  rw [Kernel.map_apply _ (measurable_of_finite blockProposalOuterKind)]
  simp only [Kernel.const_apply]
  change Measure.map blockProposalOuterKind
      (GeneralFinitePDMP.markPMF
        (timedBlockProposalOutcomeRate (H := H) coefficient hazard qMinus
          residualRate)
        (totalBlockProposalRate H qMinus residualRate) hproposal _ _ state
        ).toMeasure =
    ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
      hproposal).map some).toMeasure
  rw [PMF.toMeasure_map blockProposalOuterKind _
    (measurable_of_finite blockProposalOuterKind)]
  exact congrArg PMF.toMeasure
    (blockProposalMarkPMF_map_outerKind H coefficient hazard qMinus
      residualRate hqMinus hresidualRate hcoefficient hhazard hanti
      hlowerBound hresidual hproposal state.1)

/-- Measurability of the refined proposal update. -/
theorem measurable_applyBlockProposalOutcomeMark
    {H : Hypergraph V}
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)] :
    Measurable (fun pair :
      OrderedPairState V × Option (BlockProposalOutcome H) =>
        GeneralFinitePDMP.applyMark applyBlockProposalOutcome
          pair.2 pair.1) := by
  rw [show
      (fun pair : OrderedPairState V × Option (BlockProposalOutcome H) =>
        GeneralFinitePDMP.applyMark applyBlockProposalOutcome pair.2 pair.1) =
      (fun pair : OrderedPairState V × Option (BlockProposalOutcome H) =>
        GeneralFinitePDMP.applyMark applyBlockClockEvent
          (blockProposalOuterAcceptedMark pair.2) pair.1) by
        funext pair
        exact applyMark_applyBlockProposalOutcome pair.2 pair.1]
  exact
    (measurable_applyBlockClockEventMark (H := H)).comp
      (measurable_fst.prodMk
        ((measurable_of_finite blockProposalOuterAcceptedMark).comp
          measurable_snd))

/-- Timestamped reset kernel driven by the fixed proposal clocks. -/
noncomputable def timedBlockProposalResetKernel
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate) :
    Kernel (GeneralFinitePDMP.TimedState (OrderedPairState V))
      (GeneralFinitePDMP.TimedState (OrderedPairState V)) :=
  GeneralFinitePDMP.resetKernel
    (timedBlockProposalOutcomeRate (H := H) coefficient hazard qMinus
      residualRate)
    (GeneralFinitePDMP.timedReset applyBlockProposalOutcome)
    (totalBlockProposalRate H qMinus residualRate) hproposal
    (timedBlockProposalOutcomeRate_nonneg H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hanti hlowerBound hresidual)
    (fun state => (sum_timedBlockProposalOutcomeRate H coefficient hazard
      qMinus residualRate state).le)
    (measurable_timedBlockProposalOutcomeRate H coefficient hazard qMinus
      residualRate hhazardMeasurable)
    (GeneralFinitePDMP.measurable_timedApplyMark applyBlockProposalOutcome
      (measurable_applyBlockProposalOutcomeMark (H := H)))

/-- The fixed-proposal reset kernel is Markov. -/
theorem timedBlockProposalResetKernel_isMarkov
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate) :
    IsMarkovKernel
      (timedBlockProposalResetKernel H coefficient hazard qMinus residualRate
        hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
        hresidual hproposal) := by
  unfold timedBlockProposalResetKernel
  exact GeneralFinitePDMP.resetKernel_isMarkov _ _
    (totalBlockProposalRate H qMinus residualRate) hproposal _ _ _ _

/-- Pointwise equality of the fixed-proposal and split-clock timestamped
reset kernels. -/
theorem timedBlockProposalResetKernel_apply_eq_split
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (hglobal : totalIntensityBound H coefficient M ≤
      totalBlockProposalRate H qMinus residualRate)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    timedBlockProposalResetKernel H coefficient hazard qMinus residualRate
        hqMinus hcoefficient (fun u a => (hhazard u a).1)
        hhazardMeasurable hanti hlowerBound hresidual hproposal state =
      timedBlockClockResetKernel H coefficient hazard M qMinus
        (totalBlockProposalRate H qMinus residualRate) hproposal hqMinus
        hcoefficient hhazard hhazardMeasurable hanti hlowerBound hglobal
        state := by
  let Λ := totalBlockProposalRate H qMinus residualRate
  let hrate :
      ∀ current
        (outcome : BlockProposalOutcome H),
        0 ≤ timedBlockProposalOutcomeRate coefficient hazard qMinus
          residualRate current outcome :=
    timedBlockProposalOutcomeRate_nonneg H coefficient hazard qMinus
      residualRate hqMinus hcoefficient (fun u a => (hhazard u a).1)
      hanti hlowerBound hresidual
  let hproposalBound :
      ∀ current,
        GeneralFinitePDMP.totalMarkRate
          (timedBlockProposalOutcomeRate (H := H) coefficient hazard qMinus
            residualRate) current ≤ Λ :=
    fun current =>
      (sum_timedBlockProposalOutcomeRate H coefficient hazard qMinus
        residualRate current).le
  let hblockBound : ∀ current : OrderedPairState V,
      totalIntensity H coefficient hazard current.1.1 ≤ Λ :=
    fun current =>
      (totalIntensity_le_bound H coefficient hazard M hcoefficient
        hhazard current.1.1).trans hglobal
  let proposal :=
    GeneralFinitePDMP.markPMF
      (timedBlockProposalOutcomeRate (H := H) coefficient hazard qMinus
        residualRate) Λ hproposal hrate hproposalBound state
  let split :=
    blockClockMarkPMF H coefficient hazard qMinus Λ hproposal hqMinus
      hcoefficient (fun u a => (hhazard u a).1) hanti hlowerBound
      hblockBound state.1
  let proposalApply :
      Option (BlockProposalOutcome H) →
        GeneralFinitePDMP.TimedState (OrderedPairState V) :=
    fun mark =>
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset applyBlockProposalOutcome) mark state
  let splitApply :
      Option (BlockClockEvent H) →
        GeneralFinitePDMP.TimedState (OrderedPairState V) :=
    fun mark =>
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset applyBlockClockEvent) mark state
  have hproposalApply : Measurable proposalApply :=
    (GeneralFinitePDMP.measurable_timedApplyMark applyBlockProposalOutcome
      (measurable_applyBlockProposalOutcomeMark (H := H))).comp
        (measurable_const.prodMk measurable_id)
  have hsplitApply : Measurable splitApply :=
    (GeneralFinitePDMP.measurable_timedApplyMark applyBlockClockEvent
      (measurable_applyBlockClockEventMark (H := H))).comp
        (measurable_const.prodMk measurable_id)
  have hfun :
      proposalApply = splitApply ∘ blockProposalOuterAcceptedMark := by
    funext mark
    cases mark with
    | none => rfl
    | some outcome =>
        simp [proposalApply, splitApply, blockProposalOuterAcceptedMark,
          GeneralFinitePDMP.timedReset, applyBlockProposalOutcome]
        rcases outcome with edge | residual
        · rfl
        · cases residual with
          | none => rfl
          | some event =>
              rcases event with ⟨edge, mode⟩
              cases mode <;> rfl
  have hmark : proposal.map blockProposalOuterAcceptedMark = split := by
    exact blockProposalMarkPMF_map_outerAcceptedMark H coefficient hazard
      qMinus residualRate hqMinus hcoefficient
      (fun u a => (hhazard u a).1) hanti hlowerBound hresidual hproposal
      state.1
  have hpmf : proposal.map proposalApply = split.map splitApply := by
    calc
      proposal.map proposalApply =
          proposal.map (splitApply ∘ blockProposalOuterAcceptedMark) := by
            rw [hfun]
      _ = (proposal.map blockProposalOuterAcceptedMark).map splitApply :=
        (PMF.map_comp blockProposalOuterAcceptedMark proposal splitApply).symm
      _ = split.map splitApply := by rw [hmark]
  unfold timedBlockProposalResetKernel timedBlockClockResetKernel
  rw [GeneralFinitePDMP.resetKernel_apply_eq_map_markPMF,
    GeneralFinitePDMP.resetKernel_apply_eq_map_markPMF]
  change proposal.toMeasure.map proposalApply =
    split.toMeasure.map splitApply
  rw [PMF.toMeasure_map proposalApply proposal hproposalApply,
    PMF.toMeasure_map splitApply split hsplitApply]
  exact congrArg PMF.toMeasure hpmf

/-- Equality of the complete fixed-proposal and split-clock reset kernels. -/
theorem timedBlockProposalResetKernel_eq_split
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (hglobal : totalIntensityBound H coefficient M ≤
      totalBlockProposalRate H qMinus residualRate) :
    timedBlockProposalResetKernel H coefficient hazard qMinus residualRate
        hqMinus hcoefficient (fun u a => (hhazard u a).1)
        hhazardMeasurable hanti hlowerBound hresidual hproposal =
      timedBlockClockResetKernel H coefficient hazard M qMinus
        (totalBlockProposalRate H qMinus residualRate) hproposal hqMinus
        hcoefficient hhazard hhazardMeasurable hanti hlowerBound hglobal := by
  apply Kernel.ext
  intro state
  exact timedBlockProposalResetKernel_apply_eq_split H coefficient hazard M
    qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
    hlowerBound hresidual hproposal hglobal state

/-- One complete timestamped candidate driven by the fixed proposal clocks. -/
noncomputable def timedBlockProposalCandidateKernel
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate) :
    Kernel (GeneralFinitePDMP.TimedState (OrderedPairState V))
      (GeneralFinitePDMP.TimedState (OrderedPairState V)) :=
  Kernel.comp
    (timedBlockProposalResetKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal)
    (timedGlobalAttractiveFlowKernel
      (totalBlockProposalRate H qMinus residualRate))

/-- The timed fixed-proposal candidate kernel is exactly the split-clock
candidate kernel. -/
theorem timedBlockProposalCandidateKernel_eq_split
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (hglobal : totalIntensityBound H coefficient M ≤
      totalBlockProposalRate H qMinus residualRate) :
    timedBlockProposalCandidateKernel H coefficient hazard qMinus residualRate
        hqMinus hcoefficient (fun u a => (hhazard u a).1)
        hhazardMeasurable hanti hlowerBound hresidual hproposal =
      timedBlockClockCandidateKernel H coefficient hazard M qMinus
        (totalBlockProposalRate H qMinus residualRate) hproposal hqMinus
        hcoefficient hhazard hhazardMeasurable hanti hlowerBound hglobal := by
  unfold timedBlockProposalCandidateKernel timedBlockClockCandidateKernel
  rw [timedBlockProposalResetKernel_eq_split H coefficient hazard M qMinus
    residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
    hlowerBound hresidual hproposal hglobal]

/-- The timed fixed-proposal candidate kernel is Markov. -/
theorem timedBlockProposalCandidateKernel_isMarkov
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate) :
    IsMarkovKernel
      (timedBlockProposalCandidateKernel H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal) := by
  letI : IsMarkovKernel
      (timedBlockProposalResetKernel H coefficient hazard qMinus residualRate
        hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
        hresidual hproposal) :=
    timedBlockProposalResetKernel_isMarkov H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  letI : IsMarkovKernel
      (timedGlobalAttractiveFlowKernel
        (V := V) (totalBlockProposalRate H qMinus residualRate)) :=
    timedGlobalAttractiveFlowKernel_isMarkov
      (totalBlockProposalRate H qMinus residualRate) hproposal
  unfold timedBlockProposalCandidateKernel
  exact Kernel.IsMarkovKernel.comp _ _

/-- Complete timestamped candidate-skeleton law of the fixed-proposal
presentation. -/
noncomputable def timedBlockProposalTrajectoryMeasure
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V) :
    Measure (ℕ → GeneralFinitePDMP.TimedState (OrderedPairState V)) := by
  let K :=
    timedBlockProposalCandidateKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal
  letI : IsMarkovKernel K :=
    timedBlockProposalCandidateKernel_isMarkov H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  exact homogeneousTrajectoryMeasure K (initial, 0)

/-- The entire fixed-proposal timed skeleton has exactly the split-clock
trajectory law. -/
theorem timedBlockProposalTrajectoryMeasure_eq_split
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (hglobal : totalIntensityBound H coefficient M ≤
      totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V) :
    timedBlockProposalTrajectoryMeasure H coefficient hazard qMinus
        residualRate hqMinus hcoefficient (fun u a => (hhazard u a).1)
        hhazardMeasurable hanti hlowerBound hresidual hproposal initial =
      timedBlockClockTrajectoryMeasure H coefficient hazard M qMinus
        (totalBlockProposalRate H qMinus residualRate) hproposal hqMinus
        hcoefficient hhazard hhazardMeasurable hanti hlowerBound hglobal
        initial := by
  let Kproposal :=
    timedBlockProposalCandidateKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient (fun u a => (hhazard u a).1)
      hhazardMeasurable hanti hlowerBound hresidual hproposal
  let Ksplit :=
    timedBlockClockCandidateKernel H coefficient hazard M qMinus
      (totalBlockProposalRate H qMinus residualRate) hproposal hqMinus
      hcoefficient hhazard hhazardMeasurable hanti hlowerBound hglobal
  letI : IsMarkovKernel Kproposal :=
    timedBlockProposalCandidateKernel_isMarkov H coefficient hazard qMinus
      residualRate hqMinus hcoefficient (fun u a => (hhazard u a).1)
      hhazardMeasurable hanti hlowerBound hresidual hproposal
  letI : IsMarkovKernel Ksplit :=
    timedBlockClockCandidateKernel_isMarkov H coefficient hazard M qMinus
      (totalBlockProposalRate H qMinus residualRate) hproposal hqMinus
      hcoefficient hhazard hhazardMeasurable hanti hlowerBound hglobal
  have hK : Kproposal = Ksplit :=
    timedBlockProposalCandidateKernel_eq_split H coefficient hazard M qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal hglobal
  change homogeneousTrajectoryMeasure Kproposal (initial, 0) =
    homogeneousTrajectoryMeasure Ksplit (initial, 0)
  exact homogeneousTrajectoryMeasure_congr Kproposal Ksplit hK (initial, 0)

/-- Consequently, the fixed-proposal timed skeleton is also exactly the
original all-edge attractive finite-PDMP trajectory law. -/
theorem timedBlockProposalTrajectoryMeasure_eq_global
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (hglobal : totalIntensityBound H coefficient M ≤
      totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V) :
    timedBlockProposalTrajectoryMeasure H coefficient hazard qMinus
        residualRate hqMinus hcoefficient (fun u a => (hhazard u a).1)
        hhazardMeasurable hanti hlowerBound hresidual hproposal initial =
      timedGlobalAttractiveTrajectoryMeasure H coefficient hazard M
        (totalBlockProposalRate H qMinus residualRate) hproposal hcoefficient
        hhazard hhazardMeasurable hanti hglobal initial := by
  calc
    _ = timedBlockClockTrajectoryMeasure H coefficient hazard M qMinus
          (totalBlockProposalRate H qMinus residualRate) hproposal hqMinus
          hcoefficient hhazard hhazardMeasurable hanti hlowerBound hglobal
          initial :=
      timedBlockProposalTrajectoryMeasure_eq_split H coefficient hazard M
        qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
        hanti hlowerBound hresidual hproposal hglobal initial
    _ = _ := timedBlockClockTrajectoryMeasure_eq_global H coefficient hazard
      M qMinus (totalBlockProposalRate H qMinus residualRate) hproposal
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound hglobal
      initial

end

end Renewal.FinitePDMP
