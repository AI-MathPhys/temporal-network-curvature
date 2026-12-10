import Renewal.FiniteBlockProposalTimed
import Mathlib.Probability.Kernel.Composition.KernelLemmas

/-!
# Retained proposal records for the finite-block coupling

This module retains the pre-reset state and refined proposal mark after the
independent exponential flow.  Its coarse proposal-category marginal is the
same fixed law for every incoming state, now as a theorem about the complete
flow-plus-mark kernel.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exponentially flowed pre-reset state together with its refined mark. -/
abbrev TimedBlockProposalPreMark (H : Hypergraph V) :=
  GeneralFinitePDMP.TimedState (OrderedPairState V) ×
    Option (BlockProposalOutcome H)

/-- Flow first, then retain the refined proposal mark sampled at the
pre-reset state. -/
noncomputable def timedBlockProposalPreMarkKernel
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
      (TimedBlockProposalPreMark H) := by
  let S := GeneralFinitePDMP.TimedState (OrderedPairState V)
  let markK :=
    timedBlockProposalMarkKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal
  let jointK := Kernel.compProd (Kernel.id : Kernel S S)
    (Kernel.prodMkLeft S markK)
  exact Kernel.comp jointK
    (timedGlobalAttractiveFlowKernel
      (totalBlockProposalRate H qMinus residualRate))

omit [DecidableEq V] in
theorem timedBlockProposalPreMarkKernel_isMarkov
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
      (timedBlockProposalPreMarkKernel H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal) := by
  let S := GeneralFinitePDMP.TimedState (OrderedPairState V)
  let markK :=
    timedBlockProposalMarkKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal
  letI : IsMarkovKernel markK :=
    timedBlockProposalMarkKernel_isMarkov H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  let jointK := Kernel.compProd (Kernel.id : Kernel S S)
    (Kernel.prodMkLeft S markK)
  letI : IsMarkovKernel jointK := by infer_instance
  let flowK :=
    timedGlobalAttractiveFlowKernel
      (V := V) (totalBlockProposalRate H qMinus residualRate)
  letI : IsMarkovKernel flowK :=
    timedGlobalAttractiveFlowKernel_isMarkov
      (totalBlockProposalRate H qMinus residualRate) hproposal
  change IsMarkovKernel (Kernel.comp jointK flowK)
  infer_instance

/-- Even after inserting the exponential flow, the retained coarse
proposal category has the fixed state-independent law. -/
theorem timedBlockProposalPreMarkKernel_map_outerKind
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
    (timedBlockProposalPreMarkKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal).map
        (blockProposalOuterKind ∘ Prod.snd) =
      Kernel.const
        (GeneralFinitePDMP.TimedState (OrderedPairState V))
        ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
          hproposal).map some).toMeasure := by
  let S := GeneralFinitePDMP.TimedState (OrderedPairState V)
  let markK :=
    timedBlockProposalMarkKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal
  letI : IsMarkovKernel markK :=
    timedBlockProposalMarkKernel_isMarkov H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  let jointK := Kernel.compProd (Kernel.id : Kernel S S)
    (Kernel.prodMkLeft S markK)
  letI : IsMarkovKernel jointK := by infer_instance
  let flowK :=
    timedGlobalAttractiveFlowKernel
      (V := V) (totalBlockProposalRate H qMinus residualRate)
  letI : IsMarkovKernel flowK :=
    timedGlobalAttractiveFlowKernel_isMarkov
      (totalBlockProposalRate H qMinus residualRate) hproposal
  change (Kernel.comp jointK flowK).map
      (blockProposalOuterKind ∘ Prod.snd) = _
  rw [Kernel.map_comp]
  rw [Kernel.map_comp_right jointK measurable_snd
    (measurable_of_finite blockProposalOuterKind)]
  rw [show jointK.map Prod.snd = markK by
    rw [← Kernel.snd_eq]
    unfold jointK
    rw [Kernel.snd_compProd_prodMkLeft, Kernel.comp_id]]
  rw [show markK.map blockProposalOuterKind =
      Kernel.const S
        ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
          hproposal).map some).toMeasure by
    exact timedBlockProposalMarkKernel_map_outerKind H coefficient hazard
      qMinus residualRate hqMinus hresidualRate hcoefficient hhazard
      hhazardMeasurable hanti hlowerBound hresidual hproposal]
  exact Kernel.const_comp' _ _

/-- Mapping the two coordinates of a composition-product through a first
observable and a kernel observable with constant law produces an ordinary
product measure. -/
theorem compProd_map_prod_of_constant_second
    {X Y A B : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : X → A) (g : Y → B)
    (hf : Measurable f) (hg : Measurable g)
    (ν : Measure B) [IsProbabilityMeasure ν]
    (hκ : ∀ x, (κ x).map g = ν) :
    (μ ⊗ₘ κ).map (fun pair => (f pair.1, g pair.2)) =
      (μ.map f).prod ν := by
  apply Measure.ext_prod
  intro s t hs ht
  have hpair : Measurable
      (fun pair : X × Y => (f pair.1, g pair.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  rw [Measure.map_apply hpair (hs.prod ht)]
  change (μ ⊗ₘ κ) ((f ⁻¹' s) ×ˢ (g ⁻¹' t)) =
    ((μ.map f).prod ν) (s ×ˢ t)
  rw [Measure.compProd_apply_prod (hs.preimage hf) (ht.preimage hg),
    Measure.prod_prod, Measure.map_apply hf hs]
  have heval : ∀ x, κ x (g ⁻¹' t) = ν t := by
    intro x
    have hx := congrArg (fun measure : Measure B => measure t) (hκ x)
    change (Measure.map g (κ x)) t = ν t at hx
    rw [Measure.map_apply hg ht] at hx
    exact hx
  simp_rw [heval]
  rw [setLIntegral_const]
  exact mul_comm _ _

/-- At one proposal step, the exponential gap and the coarse proposal
category have the exact product law. -/
theorem timedBlockProposalPreMarkKernel_gap_outerKind_map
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    (timedBlockProposalPreMarkKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal state).map
        (fun pair => (pair.1.2 - state.2,
          blockProposalOuterKind pair.2)) =
      (expMeasure (totalBlockProposalRate H qMinus residualRate)).prod
        ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
          hproposal).map some).toMeasure := by
  let S := GeneralFinitePDMP.TimedState (OrderedPairState V)
  let Λ := totalBlockProposalRate H qMinus residualRate
  let flowK := timedGlobalAttractiveFlowKernel (V := V) Λ
  let markK :=
    timedBlockProposalMarkKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal
  let flowμ := flowK state
  let ν : Measure (Option (BlockProposalKind H)) :=
    ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
      hproposal).map some).toMeasure
  letI : IsMarkovKernel flowK :=
    timedGlobalAttractiveFlowKernel_isMarkov Λ hproposal
  letI : IsMarkovKernel markK :=
    timedBlockProposalMarkKernel_isMarkov H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  letI : IsProbabilityMeasure flowμ := by
    dsimp [flowμ]
    infer_instance
  letI : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have hgap :
      flowμ.map (fun flowed : S => flowed.2 - state.2) =
        expMeasure Λ := by
    rw [show flowμ = flowK state by rfl]
    rw [show flowK = timedGlobalAttractiveFlowKernel (V := V) Λ by rfl]
    rw [timedGlobalAttractiveFlowKernel_apply Λ hproposal]
    have htimed :
        Measurable
          (GeneralFinitePDMP.timedFlow globalAttractiveFlow state) := by
      exact (GeneralFinitePDMP.measurable_timedFlow globalAttractiveFlow
        (measurable_globalAttractiveFlow (V := V))).comp
          (measurable_const.prodMk measurable_id)
    rw [Measure.map_map (by fun_prop) htimed]
    have hfun :
        (fun flowed : S => flowed.2 - state.2) ∘
          GeneralFinitePDMP.timedFlow globalAttractiveFlow state = id := by
      funext gap
      simp [GeneralFinitePDMP.timedFlow]
    rw [hfun, Measure.map_id]
  have hmark (flowed : S) :
      (markK flowed).map blockProposalOuterKind = ν := by
    have hkernel :=
      timedBlockProposalMarkKernel_map_outerKind H coefficient hazard qMinus
        residualRate hqMinus hresidualRate hcoefficient hhazard
        hhazardMeasurable hanti hlowerBound hresidual hproposal
    have happly := congrArg
      (fun kernel : Kernel S (Option (BlockProposalKind H)) =>
        kernel flowed) hkernel
    rw [← Kernel.map_apply markK
      (measurable_of_finite blockProposalOuterKind) flowed]
    simpa [markK, ν] using happly
  have hproduct :=
    compProd_map_prod_of_constant_second flowμ markK
      (fun flowed : S => flowed.2 - state.2)
      blockProposalOuterKind (by fun_prop)
      (measurable_of_finite blockProposalOuterKind) ν hmark
  rw [hgap] at hproduct
  unfold timedBlockProposalPreMarkKernel
  change
    ((Kernel.compProd (Kernel.id : Kernel S S)
      (Kernel.prodMkLeft S markK) ∘ₖ flowK) state).map
        (fun pair => (pair.1.2 - state.2,
          blockProposalOuterKind pair.2)) =
      (expMeasure Λ).prod ν
  rw [Kernel.compProd_prodMkLeft_eq_comp, Kernel.comp_id]
  rw [Kernel.comp_apply]
  rw [← Measure.compProd_eq_comp_prod]
  exact hproduct

/-- A complete fixed-proposal record stores the post-reset state, the
pre-reset state, and the refined proposal outcome. -/
abbrev TimedBlockProposalRecord (H : Hypergraph V) :=
  (GeneralFinitePDMP.TimedState (OrderedPairState V) ×
    GeneralFinitePDMP.TimedState (OrderedPairState V)) ×
    Option (BlockProposalOutcome H)

def timedBlockProposalRecordPost {H : Hypergraph V}
    (record : TimedBlockProposalRecord H) :
    GeneralFinitePDMP.TimedState (OrderedPairState V) :=
  record.1.1

def timedBlockProposalRecordPre {H : Hypergraph V}
    (record : TimedBlockProposalRecord H) :
    GeneralFinitePDMP.TimedState (OrderedPairState V) :=
  record.1.2

def timedBlockProposalRecordMark {H : Hypergraph V}
    (record : TimedBlockProposalRecord H) :
    Option (BlockProposalOutcome H) :=
  record.2

omit [Fintype V] [DecidableEq V] in
@[fun_prop] theorem measurable_timedBlockProposalRecordPost
    {H : Hypergraph V}
    [MeasurableSpace (Option (BlockProposalOutcome H))] :
    Measurable
      (timedBlockProposalRecordPost :
        TimedBlockProposalRecord H →
          GeneralFinitePDMP.TimedState (OrderedPairState V)) :=
  measurable_fst.comp measurable_fst

omit [Fintype V] [DecidableEq V] in
@[fun_prop] theorem measurable_timedBlockProposalRecordPre
    {H : Hypergraph V}
    [MeasurableSpace (Option (BlockProposalOutcome H))] :
    Measurable
      (timedBlockProposalRecordPre :
        TimedBlockProposalRecord H →
          GeneralFinitePDMP.TimedState (OrderedPairState V)) :=
  measurable_snd.comp measurable_fst

omit [Fintype V] [DecidableEq V] in
@[fun_prop] theorem measurable_timedBlockProposalRecordMark
    {H : Hypergraph V}
    [MeasurableSpace (Option (BlockProposalOutcome H))] :
    Measurable
      (timedBlockProposalRecordMark :
        TimedBlockProposalRecord H → Option (BlockProposalOutcome H)) :=
  measurable_snd

/-- Apply the sampled refined proposal to a retained pre-reset state and
retain all three pieces of information. -/
def timedBlockProposalRecordOfPreMark
    {H : Hypergraph V} (pair : TimedBlockProposalPreMark H) :
    TimedBlockProposalRecord H :=
  ((GeneralFinitePDMP.applyMark
      (GeneralFinitePDMP.timedReset applyBlockProposalOutcome)
      pair.2 pair.1,
    pair.1),
   pair.2)

theorem measurable_timedBlockProposalRecordOfPreMark
    {H : Hypergraph V}
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)] :
    Measurable
      (timedBlockProposalRecordOfPreMark :
        TimedBlockProposalPreMark H → TimedBlockProposalRecord H) := by
  exact
    ((GeneralFinitePDMP.measurable_timedApplyMark
      applyBlockProposalOutcome
      (measurable_applyBlockProposalOutcomeMark (H := H))).prodMk
      measurable_fst).prodMk measurable_snd

omit [Fintype V] in
@[simp] theorem timedBlockProposalRecordPost_ofPreMark
    {H : Hypergraph V} (pair : TimedBlockProposalPreMark H) :
    timedBlockProposalRecordPost
        (timedBlockProposalRecordOfPreMark pair) =
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset applyBlockProposalOutcome)
        pair.2 pair.1 :=
  rfl

omit [Fintype V] in
@[simp] theorem timedBlockProposalRecordPre_ofPreMark
    {H : Hypergraph V} (pair : TimedBlockProposalPreMark H) :
    timedBlockProposalRecordPre
        (timedBlockProposalRecordOfPreMark pair) =
      pair.1 :=
  rfl

omit [Fintype V] in
@[simp] theorem timedBlockProposalRecordMark_ofPreMark
    {H : Hypergraph V} (pair : TimedBlockProposalPreMark H) :
    timedBlockProposalRecordMark
        (timedBlockProposalRecordOfPreMark pair) =
      pair.2 :=
  rfl

/-- From a post-proposal state, sample the next exponential pre-reset state,
its refined proposal outcome, and the resulting post-reset state. -/
noncomputable def timedBlockProposalRecordKernel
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
      (TimedBlockProposalRecord H) :=
  Kernel.map
    (timedBlockProposalPreMarkKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal)
    timedBlockProposalRecordOfPreMark

theorem timedBlockProposalRecordKernel_isMarkov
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
      (timedBlockProposalRecordKernel H coefficient hazard qMinus residualRate
        hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
        hresidual hproposal) := by
  letI : IsMarkovKernel
      (timedBlockProposalPreMarkKernel H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal) :=
    timedBlockProposalPreMarkKernel_isMarkov H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  unfold timedBlockProposalRecordKernel
  exact Kernel.IsMarkovKernel.map _
    measurable_timedBlockProposalRecordOfPreMark

/-- Forgetting the retained pre-reset state and mark recovers exactly the
fixed-proposal timed candidate kernel. -/
theorem timedBlockProposalRecordKernel_post_map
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
    (timedBlockProposalRecordKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal).map timedBlockProposalRecordPost =
    timedBlockProposalCandidateKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal := by
  unfold timedBlockProposalRecordKernel timedBlockProposalPreMarkKernel
    timedBlockProposalCandidateKernel timedBlockProposalResetKernel
    timedBlockProposalMarkKernel
  rw [← Kernel.map_comp_right _ measurable_timedBlockProposalRecordOfPreMark
    measurable_timedBlockProposalRecordPost]
  rw [show timedBlockProposalRecordPost ∘
      (timedBlockProposalRecordOfPreMark :
        TimedBlockProposalPreMark H → TimedBlockProposalRecord H) =
      fun pair : TimedBlockProposalPreMark H =>
        GeneralFinitePDMP.applyMark
          (GeneralFinitePDMP.timedReset applyBlockProposalOutcome)
          pair.2 pair.1 by rfl]
  rw [Kernel.map_comp]
  congr

/-- Marked transition on complete proposal records, reading only the current
post-reset state. -/
noncomputable def timedBlockProposalRecordTransitionKernel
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
    Kernel (TimedBlockProposalRecord H) (TimedBlockProposalRecord H) :=
  Kernel.comap
    (timedBlockProposalRecordKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal)
    timedBlockProposalRecordPost measurable_timedBlockProposalRecordPost

theorem timedBlockProposalRecordTransitionKernel_isMarkov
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
      (timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal) := by
  letI : IsMarkovKernel
      (timedBlockProposalRecordKernel H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal) :=
    timedBlockProposalRecordKernel_isMarkov H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  unfold timedBlockProposalRecordTransitionKernel
  infer_instance

/-- The post-state marginal of a complete record transition is the existing
fixed-proposal timed candidate kernel, read at the current post-state. -/
theorem timedBlockProposalRecordTransitionKernel_post_map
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
    (timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal).map timedBlockProposalRecordPost =
    Kernel.comap
      (timedBlockProposalCandidateKernel H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal)
      timedBlockProposalRecordPost measurable_timedBlockProposalRecordPost := by
  unfold timedBlockProposalRecordTransitionKernel
  rw [← Kernel.comap_map_comm _ measurable_timedBlockProposalRecordPost
    measurable_timedBlockProposalRecordPost]
  rw [timedBlockProposalRecordKernel_post_map]

/-- Every fixed-proposal candidate has a rate-`totalBlockProposalRate`
exponential physical-time gap. -/
theorem timedBlockProposalCandidateKernel_gap_map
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
    (state : GeneralFinitePDMP.TimedState (OrderedPairState V)) :
    (timedBlockProposalCandidateKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal state).map
        (fun next => next.2 - state.2) =
      expMeasure (totalBlockProposalRate H qMinus residualRate) := by
  simpa [timedBlockProposalCandidateKernel,
    timedBlockProposalResetKernel, timedGlobalAttractiveFlowKernel,
    GeneralFinitePDMP.timedCandidateKernel,
    GeneralFinitePDMP.candidateKernel] using
    (GeneralFinitePDMP.timedCandidateKernel_gap_map
      (timedBlockProposalOutcomeRate (H := H) coefficient hazard qMinus
        residualRate)
      applyBlockProposalOutcome globalAttractiveFlow
      (totalBlockProposalRate H qMinus residualRate) hproposal
      (timedBlockProposalOutcomeRate_nonneg H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hanti hlowerBound
        hresidual)
      (fun candidate =>
        (sum_timedBlockProposalOutcomeRate H coefficient hazard qMinus
          residualRate candidate).le)
      (measurable_timedBlockProposalOutcomeRate H coefficient hazard qMinus
        residualRate hhazardMeasurable)
      (measurable_applyBlockProposalOutcomeMark (H := H))
      (measurable_globalAttractiveFlow (V := V)) state)

/-- The same exponential-gap law holds for every complete record
transition. -/
theorem timedBlockProposalRecordTransitionKernel_gap_map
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
    (record : TimedBlockProposalRecord H) :
    ((timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal) record).map
        (fun next => (timedBlockProposalRecordPost next).2 -
          (timedBlockProposalRecordPost record).2) =
      expMeasure (totalBlockProposalRate H qMinus residualRate) := by
  let recordK :=
    timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  let timedK :=
    timedBlockProposalCandidateKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  have hpostKernel :=
    timedBlockProposalRecordTransitionKernel_post_map H coefficient hazard
      qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
      hanti hlowerBound hresidual hproposal
  have hpost :
      (recordK record).map timedBlockProposalRecordPost =
        timedK (timedBlockProposalRecordPost record) := by
    have happly := congrArg
      (fun kernel :
        Kernel (TimedBlockProposalRecord H)
          (GeneralFinitePDMP.TimedState (OrderedPairState V)) =>
        kernel record) hpostKernel
    rw [← Kernel.map_apply recordK
      measurable_timedBlockProposalRecordPost record]
    simpa [recordK, timedK] using happly
  calc
    (recordK record).map
        (fun next => (timedBlockProposalRecordPost next).2 -
          (timedBlockProposalRecordPost record).2) =
      ((recordK record).map timedBlockProposalRecordPost).map
        (fun next => next.2 -
          (timedBlockProposalRecordPost record).2) := by
        rw [Measure.map_map]
        · rfl
        · fun_prop
        · exact measurable_timedBlockProposalRecordPost
    _ = (timedK (timedBlockProposalRecordPost record)).map
        (fun next => next.2 -
          (timedBlockProposalRecordPost record).2) := by rw [hpost]
    _ = expMeasure (totalBlockProposalRate H qMinus residualRate) :=
      timedBlockProposalCandidateKernel_gap_map H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal
        (timedBlockProposalRecordPost record)

/-- The next complete record retains an exponential gap and coarse proposal
category with their exact product law. -/
theorem timedBlockProposalRecordTransitionKernel_gap_outerKind_map
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (record : TimedBlockProposalRecord H) :
    ((timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal) record).map
        (fun next =>
          ((timedBlockProposalRecordPost next).2 -
              (timedBlockProposalRecordPost record).2,
            blockProposalOuterKind
              (timedBlockProposalRecordMark next))) =
      (expMeasure
        (totalBlockProposalRate H qMinus residualRate)).prod
        ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
          hproposal).map some).toMeasure := by
  let preK :=
    timedBlockProposalPreMarkKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal
  let constructor :=
    (timedBlockProposalRecordOfPreMark :
      TimedBlockProposalPreMark H → TimedBlockProposalRecord H)
  let observable : TimedBlockProposalRecord H →
      ℝ × Option (BlockProposalKind H) :=
    fun next =>
      ((timedBlockProposalRecordPost next).2 -
          (timedBlockProposalRecordPost record).2,
        blockProposalOuterKind (timedBlockProposalRecordMark next))
  have hconstructor : Measurable constructor :=
    measurable_timedBlockProposalRecordOfPreMark
  have hobservable : Measurable observable :=
    ((measurable_snd.comp measurable_timedBlockProposalRecordPost).sub_const
      (timedBlockProposalRecordPost record).2).prodMk
      ((measurable_of_finite blockProposalOuterKind).comp
        measurable_timedBlockProposalRecordMark)
  unfold timedBlockProposalRecordTransitionKernel Kernel.comap
    timedBlockProposalRecordKernel
  change ((Kernel.map preK constructor)
      (timedBlockProposalRecordPost record)).map observable =
    (expMeasure
      (totalBlockProposalRate H qMinus residualRate)).prod
      ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
        hproposal).map some).toMeasure
  rw [Kernel.map_apply preK hconstructor]
  rw [Measure.map_map hobservable hconstructor]
  rw [show observable ∘ constructor =
      fun pair : TimedBlockProposalPreMark H =>
        (pair.1.2 - (timedBlockProposalRecordPost record).2,
          blockProposalOuterKind pair.2) by
    funext pair
    rcases pair with ⟨pre, mark⟩
    cases mark <;> rfl]
  exact timedBlockProposalPreMarkKernel_gap_outerKind_map H coefficient
    hazard qMinus residualRate hqMinus hresidualRate hcoefficient hhazard
    hhazardMeasurable hanti hlowerBound hresidual hproposal
    (timedBlockProposalRecordPost record)

/-- The coarse category retained by a complete record has the fixed proposal
law, independently of the incoming post-reset state. -/
theorem timedBlockProposalRecordKernel_map_outerKind
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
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
    (timedBlockProposalRecordKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal).map
        (blockProposalOuterKind ∘ timedBlockProposalRecordMark) =
      Kernel.const
        (GeneralFinitePDMP.TimedState (OrderedPairState V))
        ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
          hproposal).map some).toMeasure := by
  unfold timedBlockProposalRecordKernel
  rw [← Kernel.map_comp_right _
    measurable_timedBlockProposalRecordOfPreMark
    ((measurable_of_finite blockProposalOuterKind).comp
      measurable_timedBlockProposalRecordMark)]
  rw [show (blockProposalOuterKind ∘ timedBlockProposalRecordMark) ∘
      (timedBlockProposalRecordOfPreMark :
        TimedBlockProposalPreMark H → TimedBlockProposalRecord H) =
      blockProposalOuterKind ∘ Prod.snd by rfl]
  exact timedBlockProposalPreMarkKernel_map_outerKind H coefficient hazard
    qMinus residualRate hqMinus hresidualRate hcoefficient hhazard
    hhazardMeasurable hanti hlowerBound hresidual hproposal

/-- Therefore the coarse category of the next complete record has the same
fixed law after every record history. -/
theorem timedBlockProposalRecordTransitionKernel_map_outerKind
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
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
    (timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal).map
        (blockProposalOuterKind ∘ timedBlockProposalRecordMark) =
      Kernel.const (TimedBlockProposalRecord H)
        ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
          hproposal).map some).toMeasure := by
  unfold timedBlockProposalRecordTransitionKernel
  rw [← Kernel.comap_map_comm _
    measurable_timedBlockProposalRecordPost
    ((measurable_of_finite blockProposalOuterKind).comp
      measurable_timedBlockProposalRecordMark)]
  rw [timedBlockProposalRecordKernel_map_outerKind H coefficient hazard
    qMinus residualRate hqMinus hresidualRate hcoefficient hhazard
    hhazardMeasurable hanti hlowerBound hresidual hproposal]
  apply Kernel.ext
  intro record
  simp only [Kernel.comap_apply, Kernel.const_apply]

/-- Deterministic time-zero record.  Its dummy `none` mark precedes the first
actual fixed-clock proposal. -/
def initialTimedBlockProposalRecord
    {H : Hypergraph V} (initial : OrderedPairState V) :
    TimedBlockProposalRecord H :=
  (((initial, 0), (initial, 0)), none)

/-- Infinite trajectory of complete fixed-proposal records. -/
noncomputable def timedBlockProposalRecordTrajectoryMeasure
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
    Measure (ℕ → TimedBlockProposalRecord H) :=
  @homogeneousTrajectoryMeasure (TimedBlockProposalRecord H) inferInstance
    (timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal)
    (timedBlockProposalRecordTransitionKernel_isMarkov H coefficient hazard
      qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
      hanti hlowerBound hresidual hproposal)
    (initialTimedBlockProposalRecord initial)

theorem timedBlockProposalRecordTrajectoryMeasure_isProbability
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
    IsProbabilityMeasure
      (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal initial) := by
  let K :=
    timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  letI : IsMarkovKernel K :=
    timedBlockProposalRecordTransitionKernel_isMarkov H coefficient hazard
      qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
      hanti hlowerBound hresidual hproposal
  change IsProbabilityMeasure
    (homogeneousTrajectoryMeasure K
      (initialTimedBlockProposalRecord initial))
  exact homogeneousTrajectoryMeasure_isProbability K
    (initialTimedBlockProposalRecord initial)

/-- The coarse category attached to the proposal following record `n`. -/
def timedBlockProposalRecordKind
    {H : Hypergraph V} (path : ℕ → TimedBlockProposalRecord H) (n : ℕ) :
    Option (BlockProposalKind H) :=
  blockProposalOuterKind (timedBlockProposalRecordMark (path (n + 1)))

/-- Inter-proposal physical-time gap read from complete records. -/
def timedBlockProposalRecordGap
    {H : Hypergraph V} (path : ℕ → TimedBlockProposalRecord H) (n : ℕ) :
    ℝ :=
  (timedBlockProposalRecordPost (path (n + 1))).2 -
    (timedBlockProposalRecordPost (path n)).2

/-- The inter-proposal gap together with the coarse proposal category retained
by the same complete transition record. -/
def timedBlockProposalRecordGapKind
    {H : Hypergraph V} (path : ℕ → TimedBlockProposalRecord H) (n : ℕ) :
    ℝ × Option (BlockProposalKind H) :=
  (timedBlockProposalRecordGap path n,
    timedBlockProposalRecordKind path n)

/-- The complete sequence of gap/category pairs is iid with the product of
the exponential clock law and the fixed coarse proposal law.  In particular,
the proposal category attached to every arrival is independent of its
inter-arrival time, jointly over the whole trajectory. -/
theorem timedBlockProposalRecordTrajectory_gapKind_law
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V) :
    (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial).map
        (fun path n => timedBlockProposalRecordGapKind path n) =
      Measure.infinitePi (fun _ : ℕ =>
        (expMeasure
          (totalBlockProposalRate H qMinus residualRate)).prod
          ((blockProposalKindPMF H qMinus residualRate hqMinus
            hresidualRate hproposal).map some).toMeasure) := by
  let K :=
    timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  letI : IsMarkovKernel K :=
    timedBlockProposalRecordTransitionKernel_isMarkov H coefficient hazard
      qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
      hanti hlowerBound hresidual hproposal
  let ν : Measure (Option (BlockProposalKind H)) :=
    ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
      hproposal).map some).toMeasure
  let pairν : Measure (ℝ × Option (BlockProposalKind H)) :=
    (expMeasure
      (totalBlockProposalRate H qMinus residualRate)).prod ν
  letI : IsProbabilityMeasure
      (expMeasure (totalBlockProposalRate H qMinus residualRate)) :=
    isProbabilityMeasure_expMeasure hproposal
  letI : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  letI : IsProbabilityMeasure pairν := by
    dsimp [pairν]
    infer_instance
  change (homogeneousTrajectoryMeasure K
      (initialTimedBlockProposalRecord initial)).map
        (fun path n => timedBlockProposalRecordGapKind path n) =
      Measure.infinitePi (fun _ : ℕ => pairν)
  simpa [timedBlockProposalRecordGapKind, timedBlockProposalRecordGap,
    timedBlockProposalRecordKind, transitionObservable, pairν, ν] using
    (homogeneousTrajectoryMeasure_transition_law K
      (initialTimedBlockProposalRecord initial)
      (fun current next : TimedBlockProposalRecord H =>
        ((timedBlockProposalRecordPost next).2 -
            (timedBlockProposalRecordPost current).2,
          blockProposalOuterKind
            (timedBlockProposalRecordMark next)))
      (by fun_prop)
      pairν
      (timedBlockProposalRecordTransitionKernel_gap_outerKind_map H
        coefficient hazard qMinus residualRate hqMinus hresidualRate
        hcoefficient hhazard hhazardMeasurable hanti hlowerBound hresidual
        hproposal))

/-- Every finite prefix of the retained gap/category sequence has the exact
finite product law.  This is the cylinder form needed for the subsequent
marked-Poisson count calculation. -/
theorem timedBlockProposalRecordTrajectory_gapKind_prefix_law
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V) (n : ℕ) :
    (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial).map
        (fun path => fun i : ↥(Finset.range n) =>
          timedBlockProposalRecordGapKind path i) =
      Measure.pi (fun _ : ↥(Finset.range n) =>
        (expMeasure
          (totalBlockProposalRate H qMinus residualRate)).prod
          ((blockProposalKindPMF H qMinus residualRate hqMinus
            hresidualRate hproposal).map some).toMeasure) := by
  let μ :=
    timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial
  let pairν : Measure (ℝ × Option (BlockProposalKind H)) :=
    (expMeasure
      (totalBlockProposalRate H qMinus residualRate)).prod
      ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
        hproposal).map some).toMeasure
  let ν : Measure (Option (BlockProposalKind H)) :=
    ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
      hproposal).map some).toMeasure
  letI : IsProbabilityMeasure
      (expMeasure (totalBlockProposalRate H qMinus residualRate)) :=
    isProbabilityMeasure_expMeasure hproposal
  letI : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  letI : IsProbabilityMeasure pairν := by
    change IsProbabilityMeasure
      ((expMeasure
        (totalBlockProposalRate H qMinus residualRate)).prod ν)
    infer_instance
  have hfull :
      μ.map (fun path k => timedBlockProposalRecordGapKind path k) =
        Measure.infinitePi (fun _ : ℕ => pairν) := by
    simpa [μ, pairν] using
      timedBlockProposalRecordTrajectory_gapKind_law H coefficient hazard
        qMinus residualRate hqMinus hresidualRate hcoefficient hhazard
        hhazardMeasurable hanti hlowerBound hresidual hproposal initial
  have hobservable :
      Measurable
        (fun path : ℕ → TimedBlockProposalRecord H =>
          fun k => timedBlockProposalRecordGapKind path k) := by
    apply measurable_pi_lambda
    intro k
    unfold timedBlockProposalRecordGapKind timedBlockProposalRecordGap
      timedBlockProposalRecordKind
    exact
      (((measurable_snd.comp measurable_timedBlockProposalRecordPost).comp
          (measurable_pi_apply (k + 1))).sub
        ((measurable_snd.comp measurable_timedBlockProposalRecordPost).comp
          (measurable_pi_apply k))).prodMk
        (((measurable_of_finite blockProposalOuterKind).comp
          measurable_timedBlockProposalRecordMark).comp
            (measurable_pi_apply (k + 1)))
  calc
    μ.map (fun path => fun i : ↥(Finset.range n) =>
        timedBlockProposalRecordGapKind path i) =
        (μ.map
          (fun path k => timedBlockProposalRecordGapKind path k)).map
            (Finset.range n).restrict := by
          rw [Measure.map_map]
          · rfl
          · fun_prop
          · exact hobservable
    _ = (Measure.infinitePi (fun _ : ℕ => pairν)).map
          (Finset.range n).restrict := by rw [hfull]
    _ = Measure.pi (fun _ : ↥(Finset.range n) => pairν) := by
      exact
        Measure.infinitePi_map_restrict
          (μ := fun _ : ℕ => pairν) (I := Finset.range n)
    _ = Measure.pi (fun _ : ↥(Finset.range n) =>
        (expMeasure
          (totalBlockProposalRate H qMinus residualRate)).prod
          ((blockProposalKindPMF H qMinus residualRate hqMinus
            hresidualRate hproposal).map some).toMeasure) := by
      rfl

/-- Unzipping a finite prefix separates it into an exponential gap vector
and an independent coarse-category vector.  Unlike a coordinatewise
statement, this is equality with the binary product of the two complete
finite-dimensional laws. -/
theorem timedBlockProposalRecordTrajectory_gap_kind_prefix_independent
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V) (n : ℕ) :
    (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial).map
        (fun path =>
          ((fun i : ↥(Finset.range n) =>
              timedBlockProposalRecordGap path i),
            fun i : ↥(Finset.range n) =>
              timedBlockProposalRecordKind path i)) =
      (Measure.pi (fun _ : ↥(Finset.range n) =>
        expMeasure
          (totalBlockProposalRate H qMinus residualRate))).prod
        (Measure.pi (fun _ : ↥(Finset.range n) =>
          ((blockProposalKindPMF H qMinus residualRate hqMinus
            hresidualRate hproposal).map some).toMeasure)) := by
  let μ :=
    timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial
  let gapν : Measure ℝ :=
    expMeasure (totalBlockProposalRate H qMinus residualRate)
  let kindν : Measure (Option (BlockProposalKind H)) :=
    ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
      hproposal).map some).toMeasure
  letI : IsProbabilityMeasure gapν := by
    dsimp [gapν]
    exact isProbabilityMeasure_expMeasure hproposal
  letI : IsProbabilityMeasure kindν := by
    dsimp [kindν]
    infer_instance
  let pairObservable :=
    fun path : ℕ → TimedBlockProposalRecord H =>
      fun i : ↥(Finset.range n) =>
        timedBlockProposalRecordGapKind path i
  have hpair :
      μ.map pairObservable =
        Measure.pi (fun _ : ↥(Finset.range n) => gapν.prod kindν) := by
    simpa [μ, pairObservable, gapν, kindν] using
      timedBlockProposalRecordTrajectory_gapKind_prefix_law H coefficient
        hazard qMinus residualRate hqMinus hresidualRate hcoefficient
        hhazard hhazardMeasurable hanti hlowerBound hresidual hproposal
        initial n
  let unzip :=
    MeasurableEquiv.arrowProdEquivProdArrow ℝ
      (Option (BlockProposalKind H)) ↥(Finset.range n)
  have hpreserving :
      MeasurePreserving unzip
        (Measure.pi (fun _ : ↥(Finset.range n) => gapν.prod kindν))
        ((Measure.pi (fun _ : ↥(Finset.range n) => gapν)).prod
          (Measure.pi (fun _ : ↥(Finset.range n) => kindν))) :=
    measurePreserving_arrowProdEquivProdArrow ℝ
      (Option (BlockProposalKind H)) ↥(Finset.range n)
      (fun _ => gapν) (fun _ => kindν)
  calc
    μ.map
        (fun path =>
          ((fun i : ↥(Finset.range n) =>
              timedBlockProposalRecordGap path i),
            fun i : ↥(Finset.range n) =>
              timedBlockProposalRecordKind path i)) =
        (μ.map pairObservable).map unzip := by
          rw [Measure.map_map]
          · rfl
          · exact unzip.measurable
          · dsimp only [pairObservable]
            apply measurable_pi_lambda
            intro i
            unfold timedBlockProposalRecordGapKind
              timedBlockProposalRecordGap timedBlockProposalRecordKind
            exact
              (((measurable_snd.comp
                    measurable_timedBlockProposalRecordPost).comp
                  (measurable_pi_apply ((i : ℕ) + 1))).sub
                ((measurable_snd.comp
                    measurable_timedBlockProposalRecordPost).comp
                  (measurable_pi_apply (i : ℕ)))).prodMk
                (((measurable_of_finite blockProposalOuterKind).comp
                    measurable_timedBlockProposalRecordMark).comp
                  (measurable_pi_apply ((i : ℕ) + 1)))
    _ = (Measure.pi
          (fun _ : ↥(Finset.range n) => gapν.prod kindν)).map unzip := by
      rw [hpair]
    _ = (Measure.pi (fun _ : ↥(Finset.range n) => gapν)).prod
          (Measure.pi (fun _ : ↥(Finset.range n) => kindν)) :=
      hpreserving.map_eq
    _ = (Measure.pi (fun _ : ↥(Finset.range n) =>
        expMeasure
          (totalBlockProposalRate H qMinus residualRate))).prod
        (Measure.pi (fun _ : ↥(Finset.range n) =>
          ((blockProposalKindPMF H qMinus residualRate hqMinus
            hresidualRate hproposal).map some).toMeasure)) := by
      rfl

/-- A finite marked-arrival cylinder: each retained gap lies in its assigned
measurable window and the corresponding coarse category equals its assigned
label. -/
def timedBlockProposalGapKindPrefixEvent
    {H : Hypergraph V} (n : ℕ)
    (window : ↥(Finset.range n) → Set ℝ)
    (label : ↥(Finset.range n) → Option (BlockProposalKind H)) :
    Set (ℕ → TimedBlockProposalRecord H) :=
  {path | ∀ i : ↥(Finset.range n),
    timedBlockProposalRecordGap path i ∈ window i ∧
      timedBlockProposalRecordKind path i = label i}

omit [DecidableEq V] in
theorem measurableSet_timedBlockProposalGapKindPrefixEvent
    {H : Hypergraph V}
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (n : ℕ) (window : ↥(Finset.range n) → Set ℝ)
    (label : ↥(Finset.range n) → Option (BlockProposalKind H))
    (hwindow : ∀ i, MeasurableSet (window i)) :
    MeasurableSet
      (timedBlockProposalGapKindPrefixEvent n window label) := by
  have hobservable :
      Measurable
        (fun path : ℕ → TimedBlockProposalRecord H =>
          fun i : ↥(Finset.range n) =>
            timedBlockProposalRecordGapKind path i) := by
    apply measurable_pi_lambda
    intro i
    unfold timedBlockProposalRecordGapKind timedBlockProposalRecordGap
      timedBlockProposalRecordKind
    exact
      (((measurable_snd.comp measurable_timedBlockProposalRecordPost).comp
          (measurable_pi_apply ((i : ℕ) + 1))).sub
        ((measurable_snd.comp measurable_timedBlockProposalRecordPost).comp
          (measurable_pi_apply (i : ℕ)))).prodMk
        (((measurable_of_finite blockProposalOuterKind).comp
          measurable_timedBlockProposalRecordMark).comp
            (measurable_pi_apply ((i : ℕ) + 1)))
  have hcylinder : MeasurableSet
      (Set.pi Set.univ fun i : ↥(Finset.range n) =>
        window i ×ˢ ({label i} :
          Set (Option (BlockProposalKind H)))) :=
    MeasurableSet.pi (Set.toFinite Set.univ).to_countable fun i _ =>
      (hwindow i).prod (MeasurableSet.singleton (label i))
  have hevent :
      timedBlockProposalGapKindPrefixEvent n window label =
        (fun path : ℕ → TimedBlockProposalRecord H =>
          fun i : ↥(Finset.range n) =>
            timedBlockProposalRecordGapKind path i) ⁻¹'
          (Set.pi Set.univ fun i : ↥(Finset.range n) =>
            window i ×ˢ ({label i} :
              Set (Option (BlockProposalKind H)))) := by
    ext path
    simp [timedBlockProposalGapKindPrefixEvent,
      timedBlockProposalRecordGapKind]
  rw [hevent]
  exact hcylinder.preimage hobservable

/-- Exact finite-cylinder probability in the actual retained proposal
trajectory.  This is the multiplicative marked-renewal identity from which
the category-specific Poisson count laws can be obtained by summing over
arrival counts. -/
theorem timedBlockProposalRecordTrajectory_gapKind_prefix_event
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V) (n : ℕ)
    (window : ↥(Finset.range n) → Set ℝ)
    (label : ↥(Finset.range n) → Option (BlockProposalKind H))
    (hwindow : ∀ i, MeasurableSet (window i)) :
    timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal initial
        (timedBlockProposalGapKindPrefixEvent n window label) =
      ∏ i : ↥(Finset.range n),
        expMeasure (totalBlockProposalRate H qMinus residualRate)
            (window i) *
          ((blockProposalKindPMF H qMinus residualRate hqMinus
            hresidualRate hproposal).map some).toMeasure
              ({label i} : Set (Option (BlockProposalKind H))) := by
  let μ :=
    timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial
  let ν : Measure (Option (BlockProposalKind H)) :=
    ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
      hproposal).map some).toMeasure
  let pairν : Measure (ℝ × Option (BlockProposalKind H)) :=
    (expMeasure
      (totalBlockProposalRate H qMinus residualRate)).prod ν
  letI : IsProbabilityMeasure
      (expMeasure (totalBlockProposalRate H qMinus residualRate)) :=
    isProbabilityMeasure_expMeasure hproposal
  letI : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  letI : IsProbabilityMeasure pairν := by
    dsimp [pairν]
    infer_instance
  let observable :=
    fun path : ℕ → TimedBlockProposalRecord H =>
      fun i : ↥(Finset.range n) =>
        timedBlockProposalRecordGapKind path i
  let cylinder :=
    Set.pi Set.univ fun i : ↥(Finset.range n) =>
      window i ×ˢ ({label i} : Set (Option (BlockProposalKind H)))
  have hobservable : Measurable observable := by
    dsimp only [observable]
    apply measurable_pi_lambda
    intro i
    unfold timedBlockProposalRecordGapKind timedBlockProposalRecordGap
      timedBlockProposalRecordKind
    exact
      (((measurable_snd.comp measurable_timedBlockProposalRecordPost).comp
          (measurable_pi_apply ((i : ℕ) + 1))).sub
        ((measurable_snd.comp measurable_timedBlockProposalRecordPost).comp
          (measurable_pi_apply (i : ℕ)))).prodMk
        (((measurable_of_finite blockProposalOuterKind).comp
          measurable_timedBlockProposalRecordMark).comp
            (measurable_pi_apply ((i : ℕ) + 1)))
  have hcylinder : MeasurableSet cylinder := by
    dsimp only [cylinder]
    exact MeasurableSet.pi (Set.toFinite Set.univ).to_countable fun i _ =>
      (hwindow i).prod (MeasurableSet.singleton (label i))
  have hevent :
      timedBlockProposalGapKindPrefixEvent n window label =
        observable ⁻¹' cylinder := by
    ext path
    simp [timedBlockProposalGapKindPrefixEvent, observable, cylinder,
      timedBlockProposalRecordGapKind]
  have hmap :
      μ.map observable = Measure.pi (fun _ : ↥(Finset.range n) => pairν) := by
    simpa [μ, observable, pairν, ν] using
      timedBlockProposalRecordTrajectory_gapKind_prefix_law H coefficient
        hazard qMinus residualRate hqMinus hresidualRate hcoefficient
        hhazard hhazardMeasurable hanti hlowerBound hresidual hproposal
        initial n
  change μ (timedBlockProposalGapKindPrefixEvent n window label) = _
  rw [hevent, ← Measure.map_apply hobservable hcylinder, hmap]
  dsimp only [cylinder]
  rw [Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [pairν]
  rw [Measure.prod_prod]

/-- The complete gap sequence of the fixed-proposal record process is the
canonical independent product of exponential laws. -/
theorem timedBlockProposalRecordTrajectory_gap_law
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
    (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial).map
        (fun path n => timedBlockProposalRecordGap path n) =
      Measure.infinitePi (fun _ : ℕ =>
        expMeasure (totalBlockProposalRate H qMinus residualRate)) := by
  let K :=
    timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  letI : IsMarkovKernel K :=
    timedBlockProposalRecordTransitionKernel_isMarkov H coefficient hazard
      qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
      hanti hlowerBound hresidual hproposal
  letI : IsProbabilityMeasure
      (expMeasure (totalBlockProposalRate H qMinus residualRate)) :=
    isProbabilityMeasure_expMeasure hproposal
  change (homogeneousTrajectoryMeasure K
      (initialTimedBlockProposalRecord initial)).map
        (fun path n => timedBlockProposalRecordGap path n) =
      Measure.infinitePi (fun _ : ℕ =>
        expMeasure (totalBlockProposalRate H qMinus residualRate))
  simpa [timedBlockProposalRecordGap, transitionObservable] using
    (homogeneousTrajectoryMeasure_transition_law K
      (initialTimedBlockProposalRecord initial)
      (fun current next : TimedBlockProposalRecord H =>
        (timedBlockProposalRecordPost next).2 -
          (timedBlockProposalRecordPost current).2)
      (by fun_prop)
      (expMeasure (totalBlockProposalRate H qMinus residualRate))
      (timedBlockProposalRecordTransitionKernel_gap_map H coefficient hazard
        qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
        hanti hlowerBound hresidual hproposal))

/-- The complete coarse proposal sequence is iid with the fixed
baseline-edge/aggregate-residual law.  This is stronger than one-step
state-independence: every finite collection of proposal categories has the
corresponding product law. -/
theorem timedBlockProposalRecordTrajectory_kind_law
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V) :
    (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial).map
        (fun path n => timedBlockProposalRecordKind path n) =
      Measure.infinitePi (fun _ : ℕ =>
        ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
          hproposal).map some).toMeasure) := by
  let K :=
    timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  letI : IsMarkovKernel K :=
    timedBlockProposalRecordTransitionKernel_isMarkov H coefficient hazard
      qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
      hanti hlowerBound hresidual hproposal
  let ν : Measure (Option (BlockProposalKind H)) :=
    ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
      hproposal).map some).toMeasure
  letI : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have hobservable : Measurable
      (blockProposalOuterKind ∘ timedBlockProposalRecordMark :
        TimedBlockProposalRecord H → Option (BlockProposalKind H)) :=
    (measurable_of_finite blockProposalOuterKind).comp
      measurable_timedBlockProposalRecordMark
  have hmap (record : TimedBlockProposalRecord H) :
      (K record).map
          (fun next =>
            blockProposalOuterKind
              (timedBlockProposalRecordMark next)) = ν := by
    change (K record).map
      (blockProposalOuterKind ∘ timedBlockProposalRecordMark) = ν
    have hkernel :=
      timedBlockProposalRecordTransitionKernel_map_outerKind H coefficient
        hazard qMinus residualRate hqMinus hresidualRate hcoefficient
        hhazard hhazardMeasurable hanti hlowerBound hresidual hproposal
    have happly := congrArg
      (fun kernel :
        Kernel (TimedBlockProposalRecord H)
          (Option (BlockProposalKind H)) =>
        kernel record) hkernel
    rw [← Kernel.map_apply K hobservable record]
    simpa [K, ν] using happly
  change (homogeneousTrajectoryMeasure K
      (initialTimedBlockProposalRecord initial)).map
        (fun path n => timedBlockProposalRecordKind path n) =
      Measure.infinitePi (fun _ : ℕ => ν)
  simpa [timedBlockProposalRecordKind, transitionObservable] using
    (homogeneousTrajectoryMeasure_transition_law K
      (initialTimedBlockProposalRecord initial)
      (fun _ next : TimedBlockProposalRecord H =>
        blockProposalOuterKind (timedBlockProposalRecordMark next))
      (hobservable.comp measurable_snd) ν hmap)

/-- Cylinder event that the first `coverSize` coarse proposals are exactly
the prescribed baseline edges, in the prescribed order. -/
def orderedBaselineCoverCategoryEvent
    {H : Hypergraph V} {coverSize : ℕ}
    (cover : Fin coverSize → ↥H) :
    Set (ℕ → Option (BlockProposalKind H)) :=
  Set.pi (Finset.range coverSize) fun n =>
    {if hn : n < coverSize then
      some (.inl (cover ⟨n, hn⟩))
    else none}

omit [Fintype V] [DecidableEq V] in
theorem measurableSet_orderedBaselineCoverCategoryEvent
    {H : Hypergraph V} {coverSize : ℕ}
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    (cover : Fin coverSize → ↥H) :
    MeasurableSet (orderedBaselineCoverCategoryEvent cover) := by
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ =>
    MeasurableSet.singleton _

omit [Fintype V] [DecidableEq V] in
theorem mappedBlockProposalKindPMF_baseline_singleton
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus) (hresidualRate : 0 ≤ residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (edge : ↥H) :
    ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
      hproposal).map some).toMeasure
        ({some (.inl edge)} : Set (Option (BlockProposalKind H))) =
      ENNReal.ofReal
        (qMinus / totalBlockProposalRate H qMinus residualRate) := by
  classical
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  simp only [PMF.map_apply, blockProposalKindPMF_apply,
    blockProposalKindProbability, Option.some.injEq]
  rw [tsum_eq_single (Sum.inl edge)]
  · simp
  · intro other hne
    simp [Ne.symm hne]

omit [Fintype V] [DecidableEq V] in
/-- The aggregate residual proposal category has probability
`residualRate / totalBlockProposalRate`. -/
theorem mappedBlockProposalKindPMF_residual_singleton
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus) (hresidualRate : 0 ≤ residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate) :
    ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
      hproposal).map some).toMeasure
        ({some (.inr ())} : Set (Option (BlockProposalKind H))) =
      ENNReal.ofReal
        (residualRate /
          totalBlockProposalRate H qMinus residualRate) := by
  classical
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  simp only [PMF.map_apply, blockProposalKindPMF_apply,
    blockProposalKindProbability, Option.some.injEq]
  rw [tsum_eq_single (Sum.inr ())]
  · simp
  · intro other hne
    simp [Ne.symm hne]

omit [Fintype V] [DecidableEq V] in
/-- Exact product probability of the prescribed ordered baseline-cover
category event under the fixed iid coarse proposal law. -/
theorem orderedBaselineCoverCategoryEvent_probability
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus) (hresidualRate : 0 ≤ residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    {coverSize : ℕ} (cover : Fin coverSize → ↥H) :
    Measure.infinitePi (fun _ : ℕ =>
      ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
        hproposal).map some).toMeasure)
        (orderedBaselineCoverCategoryEvent cover) =
      (ENNReal.ofReal
        (qMinus / totalBlockProposalRate H qMinus residualRate)) ^
          coverSize := by
  unfold orderedBaselineCoverCategoryEvent
  rw [Measure.infinitePi_pi]
  calc
    (∏ n ∈ Finset.range coverSize,
      ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
        hproposal).map some).toMeasure
        {if hn : n < coverSize then
          some (.inl (cover ⟨n, hn⟩))
        else none}) =
      ∏ _n ∈ Finset.range coverSize,
        ENNReal.ofReal
          (qMinus / totalBlockProposalRate H qMinus residualRate) := by
      apply Finset.prod_congr rfl
      intro n hn
      have hnlt : n < coverSize := Finset.mem_range.1 hn
      rw [dif_pos hnlt]
      exact mappedBlockProposalKindPMF_baseline_singleton H qMinus
        residualRate hqMinus hresidualRate hproposal (cover ⟨n, hnlt⟩)
    _ = (ENNReal.ofReal
        (qMinus / totalBlockProposalRate H qMinus residualRate)) ^
          coverSize := by simp
  · intro n hn
    exact MeasurableSet.singleton _

/-- In the actual complete-record trajectory, the first prescribed baseline
cover has exactly the same positive product probability. -/
theorem timedBlockProposalRecordTrajectory_orderedCover_probability
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V)
    {coverSize : ℕ} (cover : Fin coverSize → ↥H) :
    (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial)
        ((fun path n => timedBlockProposalRecordKind path n) ⁻¹'
          orderedBaselineCoverCategoryEvent cover) =
      (ENNReal.ofReal
        (qMinus / totalBlockProposalRate H qMinus residualRate)) ^
          coverSize := by
  let P :=
    timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial
  let F : (ℕ → TimedBlockProposalRecord H) →
      (ℕ → Option (BlockProposalKind H)) :=
    fun path n => timedBlockProposalRecordKind path n
  have hF : Measurable F := by
    apply measurable_pi_iff.2
    intro n
    exact ((measurable_of_finite blockProposalOuterKind).comp
      measurable_timedBlockProposalRecordMark).comp
        (measurable_pi_apply (n + 1))
  have hevent :=
    measurableSet_orderedBaselineCoverCategoryEvent cover
  rw [← Measure.map_apply hF hevent]
  rw [show P.map F =
      Measure.infinitePi (fun _ : ℕ =>
        ((blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
          hproposal).map some).toMeasure) by
    simpa [P, F] using
      timedBlockProposalRecordTrajectory_kind_law H coefficient hazard
        qMinus residualRate hqMinus hresidualRate hcoefficient hhazard
        hhazardMeasurable hanti hlowerBound hresidual hproposal initial]
  exact orderedBaselineCoverCategoryEvent_probability H qMinus residualRate
    hqMinus hresidualRate hproposal cover

/-! ## Almost-sure chronological consistency -/

/-- A complete record is chronologically consistent with its predecessor
when its retained pre-state is the deterministic flow of the predecessor's
post-state through the recorded time increment, and its post-state is the
refined proposal update of that pre-state. -/
def TimedBlockProposalRecordConsistent
    {H : Hypergraph V}
    (current next : TimedBlockProposalRecord H) : Prop :=
  (timedBlockProposalRecordPre next).1.val =
      (globalAttractiveFlow (timedBlockProposalRecordPost current).1
        ((timedBlockProposalRecordPre next).2 -
          (timedBlockProposalRecordPost current).2)).val ∧
    ((timedBlockProposalRecordPost next).1.val,
      (timedBlockProposalRecordPost next).2) =
      let updated :=
        GeneralFinitePDMP.applyMark
          (GeneralFinitePDMP.timedReset applyBlockProposalOutcome)
          (timedBlockProposalRecordMark next)
          (timedBlockProposalRecordPre next)
      (updated.1.val, updated.2)

theorem measurableSet_timedBlockProposalRecordConsistent
    {H : Hypergraph V}
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)] :
    MeasurableSet {pair : TimedBlockProposalRecord H ×
        TimedBlockProposalRecord H |
      TimedBlockProposalRecordConsistent pair.1 pair.2} := by
  let prePhysical :
      TimedBlockProposalRecord H × TimedBlockProposalRecord H →
        (V → ℝ) × (V → ℝ) :=
    fun pair => (timedBlockProposalRecordPre pair.2).1.val
  let flowedPhysical :
      TimedBlockProposalRecord H × TimedBlockProposalRecord H →
        (V → ℝ) × (V → ℝ) :=
    fun pair =>
      (globalAttractiveFlow (timedBlockProposalRecordPost pair.1).1
        ((timedBlockProposalRecordPre pair.2).2 -
          (timedBlockProposalRecordPost pair.1).2)).val
  let post :
      TimedBlockProposalRecord H × TimedBlockProposalRecord H →
        ((V → ℝ) × (V → ℝ)) × ℝ :=
    fun pair =>
      ((timedBlockProposalRecordPost pair.2).1.val,
       (timedBlockProposalRecordPost pair.2).2)
  let updated :
      TimedBlockProposalRecord H × TimedBlockProposalRecord H →
        ((V → ℝ) × (V → ℝ)) × ℝ :=
    fun pair => by
      let state := GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset applyBlockProposalOutcome)
        (timedBlockProposalRecordMark pair.2)
        (timedBlockProposalRecordPre pair.2)
      exact (state.1.val, state.2)
  have hprePhysical : Measurable prePhysical := by
    exact measurable_subtype_coe.comp (measurable_fst.comp
      (measurable_timedBlockProposalRecordPre.comp measurable_snd)
      )
  have hflowedPhysical : Measurable flowedPhysical := by
    exact measurable_subtype_coe.comp (measurable_globalAttractiveFlow.comp
      ((measurable_fst.comp
        (measurable_timedBlockProposalRecordPost.comp measurable_fst)).prodMk
        ((measurable_snd.comp
          (measurable_timedBlockProposalRecordPre.comp measurable_snd)).sub
          (measurable_snd.comp
            (measurable_timedBlockProposalRecordPost.comp measurable_fst)))))
  have hpost : Measurable post := by
    exact (measurable_subtype_coe.comp (measurable_fst.comp
      (measurable_timedBlockProposalRecordPost.comp measurable_snd))).prodMk
      (measurable_snd.comp
        (measurable_timedBlockProposalRecordPost.comp measurable_snd))
  have hupdated : Measurable updated := by
    have hinput : Measurable (fun pair :
        TimedBlockProposalRecord H × TimedBlockProposalRecord H =>
      (timedBlockProposalRecordPre pair.2,
        timedBlockProposalRecordMark pair.2)) :=
      (measurable_timedBlockProposalRecordPre.comp measurable_snd).prodMk
        (measurable_timedBlockProposalRecordMark.comp measurable_snd)
    have happly : Measurable (fun pair :
        TimedBlockProposalRecord H × TimedBlockProposalRecord H =>
      GeneralFinitePDMP.applyMark
        (GeneralFinitePDMP.timedReset applyBlockProposalOutcome)
        (timedBlockProposalRecordMark pair.2)
        (timedBlockProposalRecordPre pair.2)) :=
      (GeneralFinitePDMP.measurable_timedApplyMark
      applyBlockProposalOutcome
      (measurable_applyBlockProposalOutcomeMark (H := H))).comp hinput
    exact (measurable_subtype_coe.comp
      (measurable_fst.comp happly)).prodMk
      (measurable_snd.comp happly)
  exact (measurableSet_eq_fun hprePhysical hflowedPhysical).inter
    (measurableSet_eq_fun hpost hupdated)

/-- Every one-step complete-record transition is chronologically consistent
almost surely.  This closes the measure-theoretic gap between the retained
record and its deterministic flow-then-proposal interpretation. -/
theorem ae_timedBlockProposalRecordTransitionKernel_consistent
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
    (current : TimedBlockProposalRecord H) :
    ∀ᵐ next ∂
      timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal current,
      TimedBlockProposalRecordConsistent current next := by
  let S := GeneralFinitePDMP.TimedState (OrderedPairState V)
  let markK :=
    timedBlockProposalMarkKernel H coefficient hazard qMinus residualRate
      hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
      hresidual hproposal
  let jointK := Kernel.compProd (Kernel.id : Kernel S S)
    (Kernel.prodMkLeft S markK)
  let flowK :=
    timedGlobalAttractiveFlowKernel
      (V := V) (totalBlockProposalRate H qMinus residualRate)
  let preK := Kernel.comp jointK flowK
  letI : IsMarkovKernel markK :=
    timedBlockProposalMarkKernel_isMarkov H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  letI : IsMarkovKernel jointK := by
    dsimp [jointK]
    infer_instance
  letI : IsMarkovKernel flowK :=
    timedGlobalAttractiveFlowKernel_isMarkov
      (totalBlockProposalRate H qMinus residualRate) hproposal
  have hsection :
      MeasurableSet {next : TimedBlockProposalRecord H |
        TimedBlockProposalRecordConsistent current next} := by
    have hpair :=
      measurableSet_timedBlockProposalRecordConsistent (H := H)
    exact hpair.preimage (measurable_const.prodMk measurable_id)
  have hconstructor :=
    measurable_timedBlockProposalRecordOfPreMark (H := H)
  unfold timedBlockProposalRecordTransitionKernel Kernel.comap
  change ∀ᵐ next ∂
      timedBlockProposalRecordKernel H coefficient hazard qMinus residualRate
        hqMinus hcoefficient hhazard hhazardMeasurable hanti hlowerBound
        hresidual hproposal (timedBlockProposalRecordPost current),
    TimedBlockProposalRecordConsistent current next
  unfold timedBlockProposalRecordKernel
  rw [Kernel.map_apply _ hconstructor]
  apply (ae_map_iff hconstructor.aemeasurable hsection).2
  change ∀ᵐ pair ∂preK (timedBlockProposalRecordPost current),
    TimedBlockProposalRecordConsistent current
      (timedBlockProposalRecordOfPreMark pair)
  let flowedFrom (flowed : S) : Prop :=
    flowed.1.val =
      (globalAttractiveFlow (timedBlockProposalRecordPost current).1
        (flowed.2 - (timedBlockProposalRecordPost current).2)).val
  have hflowedFrom : MeasurableSet {flowed : S | flowedFrom flowed} := by
    apply measurableSet_eq_fun
    · exact measurable_subtype_coe.comp measurable_fst
    · exact measurable_subtype_coe.comp
        (measurable_globalAttractiveFlow.comp
          (measurable_const.prodMk
            (measurable_snd.sub measurable_const)))
  have hflow :
      ∀ᵐ flowed ∂flowK (timedBlockProposalRecordPost current),
        flowedFrom flowed := by
    rw [show flowK =
        timedGlobalAttractiveFlowKernel
          (V := V) (totalBlockProposalRate H qMinus residualRate) by rfl]
    rw [timedGlobalAttractiveFlowKernel_apply
      (totalBlockProposalRate H qMinus residualRate) hproposal]
    let timedFlowFrom :=
      GeneralFinitePDMP.timedFlow globalAttractiveFlow
        (timedBlockProposalRecordPost current)
    have htimedFlowFrom : Measurable timedFlowFrom := by
      exact (GeneralFinitePDMP.measurable_timedFlow globalAttractiveFlow
        (measurable_globalAttractiveFlow (V := V))).comp
          (measurable_const.prodMk measurable_id)
    apply (ae_map_iff htimedFlowFrom.aemeasurable hflowedFrom).2
    filter_upwards [] with gap
    simp [flowedFrom, timedFlowFrom, GeneralFinitePDMP.timedFlow]
  have hpreMeasurable :
      MeasurableSet {pair : TimedBlockProposalPreMark H |
        TimedBlockProposalRecordConsistent current
          (timedBlockProposalRecordOfPreMark pair)} :=
    hsection.preimage hconstructor
  change ∀ᵐ pair ∂jointK ∘ₘ
      (flowK (timedBlockProposalRecordPost current)),
    TimedBlockProposalRecordConsistent current
      (timedBlockProposalRecordOfPreMark pair)
  apply Measure.ae_comp_of_ae_ae hpreMeasurable
  filter_upwards [hflow] with flowed hflowed
  have hfirstMap :
      (jointK flowed).map Prod.fst = Measure.dirac flowed := by
    rw [← Kernel.map_apply jointK measurable_fst flowed]
    rw [show jointK.map Prod.fst = (Kernel.id : Kernel S S) by
      dsimp [jointK]
      rw [← Kernel.fst_eq, Kernel.fst_compProd]]
    exact Kernel.id_apply flowed
  let timedVal : S → ((V → ℝ) × (V → ℝ)) × ℝ :=
    fun state => (state.1.val, state.2)
  have htimedVal : Measurable timedVal :=
    measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd
  have hfirstValMap :
      (jointK flowed).map (timedVal ∘ Prod.fst) =
        Measure.dirac (timedVal flowed) := by
    calc
      (jointK flowed).map (timedVal ∘ Prod.fst) =
          ((jointK flowed).map Prod.fst).map timedVal := by
        rw [Measure.map_map htimedVal measurable_fst]
      _ = (Measure.dirac flowed).map timedVal := by rw [hfirstMap]
      _ = Measure.dirac (timedVal flowed) := by
        rw [Measure.map_dirac' htimedVal]
  have hfirstVal : ∀ᵐ pair ∂jointK flowed,
      timedVal pair.1 = timedVal flowed := by
    apply (ae_map_iff
      (htimedVal.comp measurable_fst).aemeasurable
      (measurableSet_singleton (timedVal flowed))).1
    rw [hfirstValMap]
    exact (ae_dirac_iff
      (measurableSet_singleton (timedVal flowed))).2 rfl
  filter_upwards [hfirstVal] with pair hpair
  constructor
  · change pair.1.1.val =
      (globalAttractiveFlow (timedBlockProposalRecordPost current).1
        (pair.1.2 - (timedBlockProposalRecordPost current).2)).val
    have hphysical := congrArg Prod.fst hpair
    have htime := congrArg Prod.snd hpair
    change pair.1.1.val = flowed.1.val at hphysical
    change pair.1.2 = flowed.2 at htime
    rw [hphysical, htime]
    exact hflowed
  · rfl

/-- Every adjacent pair of the complete record trajectory is
chronologically consistent almost surely. -/
theorem ae_timedBlockProposalRecordTrajectory_consistent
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
    (initial : OrderedPairState V) (n : ℕ) :
    ∀ᵐ path ∂
      timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal initial,
      TimedBlockProposalRecordConsistent (path n) (path (n + 1)) := by
  let K :=
    timedBlockProposalRecordTransitionKernel H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal
  letI : IsMarkovKernel K :=
    timedBlockProposalRecordTransitionKernel_isMarkov H coefficient hazard
      qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
      hanti hlowerBound hresidual hproposal
  have hstep := ae_homogeneousTrajectoryMeasure_step K
    (initialTimedBlockProposalRecord initial)
    TimedBlockProposalRecordConsistent
    (measurableSet_timedBlockProposalRecordConsistent (H := H))
    (ae_timedBlockProposalRecordTransitionKernel_consistent H coefficient
      hazard qMinus residualRate hqMinus hcoefficient hhazard
      hhazardMeasurable hanti hlowerBound hresidual hproposal) n
  simpa only [timedBlockProposalRecordTrajectoryMeasure, K] using hstep

omit [Fintype V] [DecidableEq V] in
theorem blockProposalOuterKind_eq_baseline_iff
    {H : Hypergraph V}
    (mark : Option (BlockProposalOutcome H)) (edge : ↥H) :
    blockProposalOuterKind mark = some (.inl edge) ↔
      mark = some (.inl edge) := by
  rcases mark with _ | outcome
  · simp [blockProposalOuterKind]
  · rcases outcome with other | residual
    · simp [blockProposalOuterKind, blockProposalKind]
    · simp [blockProposalOuterKind, blockProposalKind]

omit [Fintype V] in
/-- A chronologically consistent baseline proposal preserves every
coordinate that was already coupled and couples every coordinate of its
edge. -/
theorem timedBlockProposalRecordConsistent_baseline
    {H : Hypergraph V}
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    (current next : TimedBlockProposalRecord H)
    (edge : ↥H)
    (hconsistent : TimedBlockProposalRecordConsistent current next)
    (hkind :
      blockProposalOuterKind (timedBlockProposalRecordMark next) =
        some (.inl edge))
    (u : V)
    (hu : (timedBlockProposalRecordPost current).1.val.1 u =
          (timedBlockProposalRecordPost current).1.val.2 u ∨
        u ∈ (edge : Hyperedge V)) :
    (timedBlockProposalRecordPost next).1.val.1 u =
      (timedBlockProposalRecordPost next).1.val.2 u := by
  have hmark :
      timedBlockProposalRecordMark next = some (.inl edge) :=
    (blockProposalOuterKind_eq_baseline_iff
      (timedBlockProposalRecordMark next) edge).1 hkind
  have hpre := hconsistent.1
  have hpost := congrArg Prod.fst hconsistent.2
  change (timedBlockProposalRecordPost next).1.val =
    (GeneralFinitePDMP.applyMark
      (GeneralFinitePDMP.timedReset applyBlockProposalOutcome)
      (timedBlockProposalRecordMark next)
      (timedBlockProposalRecordPre next)).1.val at hpost
  rw [hmark] at hpost
  change (timedBlockProposalRecordPost next).1.val =
    (applyBlockProposalOutcome (.inl edge)
      (timedBlockProposalRecordPre next).1).val at hpost
  have hpreState :
      (timedBlockProposalRecordPre next).1 =
        globalAttractiveFlow (timedBlockProposalRecordPost current).1
          ((timedBlockProposalRecordPre next).2 -
            (timedBlockProposalRecordPost current).2) :=
    Subtype.ext hpre
  rw [hpreState] at hpost
  rw [show (timedBlockProposalRecordPost next).1.val.1 u =
      (applyBlockProposalOutcome (.inl edge)
        (globalAttractiveFlow (timedBlockProposalRecordPost current).1
          ((timedBlockProposalRecordPre next).2 -
            (timedBlockProposalRecordPost current).2))).val.1 u by
    exact congrFun (congrArg Prod.fst hpost) u]
  rw [show (timedBlockProposalRecordPost next).1.val.2 u =
      (applyBlockProposalOutcome (.inl edge)
        (globalAttractiveFlow (timedBlockProposalRecordPost current).1
          ((timedBlockProposalRecordPre next).2 -
            (timedBlockProposalRecordPost current).2))).val.2 u by
    exact congrFun (congrArg Prod.snd hpost) u]
  rcases hu with hu | hu
  · simp only [applyBlockProposalOutcome, blockProposalAcceptedMark,
      GeneralFinitePDMP.applyMark_some, applyBlockClockEvent,
      blockClockEventProjection, applyGlobalAttractiveEvent,
      applyOrderedGlobalAttractiveMark,
      GlobalAttractiveMark.operation, applyAttractiveOperation,
      globalAttractiveFlow, orderedPairFlow]
    by_cases hue : u ∈ (edge : Hyperedge V)
    · simp [resetEdge, hue]
    · simp [resetEdge, hue, FinitePDMP.ageFlow, hu]
  · simp only [applyBlockProposalOutcome, blockProposalAcceptedMark,
      GeneralFinitePDMP.applyMark_some, applyBlockClockEvent,
      blockClockEventProjection, applyGlobalAttractiveEvent,
      applyOrderedGlobalAttractiveMark,
      GlobalAttractiveMark.operation, applyAttractiveOperation,
      globalAttractiveFlow, orderedPairFlow]
    simp [resetEdge, hu]

omit [Fintype V] in
/-- Pathwise ordered-cover theorem: chronological consistency plus the
prescribed first `K` baseline categories forces equality of the two copies
after proposal `K`. -/
theorem timedBlockProposalRecord_orderedCover_coalesces
    {H : Hypergraph V} {coverSize : ℕ}
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    (cover : Fin coverSize → ↥H)
    (hcover : ∀ u : V, ∃ i, u ∈ (cover i : Hyperedge V))
    (path : ℕ → TimedBlockProposalRecord H)
    (hconsistent : ∀ i : Fin coverSize,
      TimedBlockProposalRecordConsistent
        (path i.val) (path (i.val + 1)))
    (hkind : ∀ i : Fin coverSize,
      timedBlockProposalRecordKind path i.val =
        some (.inl (cover i))) :
    (timedBlockProposalRecordPost (path coverSize)).1.val.1 =
      (timedBlockProposalRecordPost (path coverSize)).1.val.2 := by
  have hclaim : ∀ n ≤ coverSize, ∀ u : V,
      (∃ i : Fin coverSize, i.val < n ∧
        u ∈ (cover i : Hyperedge V)) →
      (timedBlockProposalRecordPost (path n)).1.val.1 u =
        (timedBlockProposalRecordPost (path n)).1.val.2 u := by
    intro n hn
    induction n with
    | zero =>
        intro u hu
        obtain ⟨i, hi, _⟩ := hu
        omega
    | succ n ih =>
        intro u hu
        obtain ⟨i, hi, hui⟩ := hu
        have hnlt : n < coverSize := by omega
        let last : Fin coverSize := ⟨n, hnlt⟩
        apply timedBlockProposalRecordConsistent_baseline
          (path n) (path (n + 1)) (cover last)
          (hconsistent last)
        · simpa [timedBlockProposalRecordKind, last] using hkind last
        · by_cases hin : i.val = n
          · right
            have hiLast : i = last := Fin.ext hin
            simpa [hiLast] using hui
          · left
            apply ih (by omega) u
            exact ⟨i, by omega, hui⟩
  funext u
  apply hclaim coverSize le_rfl u
  obtain ⟨i, hui⟩ := hcover u
  exact ⟨i, i.isLt, hui⟩

/-- The actual complete-record trajectory coalesces by proposal `K` with at
least the exact positive ordered-cover cylinder probability. -/
theorem timedBlockProposalRecordTrajectory_coalescence_lower_bound
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (initial : OrderedPairState V)
    {coverSize : ℕ} (cover : Fin coverSize → ↥H)
    (hcover : ∀ u : V, ∃ i, u ∈ (cover i : Hyperedge V)) :
    (ENNReal.ofReal
      (qMinus / totalBlockProposalRate H qMinus residualRate)) ^
        coverSize ≤
      (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal initial)
        {path |
          (timedBlockProposalRecordPost (path coverSize)).1.val.1 =
          (timedBlockProposalRecordPost (path coverSize)).1.val.2} := by
  let P :=
    timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
      residualRate hqMinus hcoefficient hhazard hhazardMeasurable hanti
      hlowerBound hresidual hproposal initial
  let success : Set (ℕ → TimedBlockProposalRecord H) :=
    (fun path n => timedBlockProposalRecordKind path n) ⁻¹'
      orderedBaselineCoverCategoryEvent cover
  let coalesced : Set (ℕ → TimedBlockProposalRecord H) :=
    {path |
      (timedBlockProposalRecordPost (path coverSize)).1.val.1 =
      (timedBlockProposalRecordPost (path coverSize)).1.val.2}
  have hconsistent : ∀ i : Fin coverSize,
      ∀ᵐ path ∂P,
        TimedBlockProposalRecordConsistent
          (path i.val) (path (i.val + 1)) := by
    intro i
    exact ae_timedBlockProposalRecordTrajectory_consistent H coefficient
      hazard qMinus residualRate hqMinus hcoefficient hhazard
      hhazardMeasurable hanti hlowerBound hresidual hproposal initial i.val
  have hall : ∀ᵐ path ∂P, ∀ i : Fin coverSize,
      TimedBlockProposalRecordConsistent
        (path i.val) (path (i.val + 1)) :=
    ae_all_iff.2 hconsistent
  have hsuccess : success ≤ᵐ[P] coalesced := by
    filter_upwards [hall] with path hpath
    intro hmember
    apply timedBlockProposalRecord_orderedCover_coalesces cover hcover path
      hpath
    intro i
    have hi := hmember i.val (Finset.mem_range.2 i.isLt)
    simpa [orderedBaselineCoverCategoryEvent, dif_pos i.isLt] using hi
  calc
    (ENNReal.ofReal
      (qMinus / totalBlockProposalRate H qMinus residualRate)) ^
        coverSize = P success := by
      symm
      simpa [P, success] using
        timedBlockProposalRecordTrajectory_orderedCover_probability H
          coefficient hazard qMinus residualRate hqMinus hresidualRate
          hcoefficient hhazard hhazardMeasurable hanti hlowerBound hresidual
          hproposal initial cover
    _ ≤ P coalesced := measure_mono_ae hsuccess
    _ = (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard
        qMinus residualRate hqMinus hcoefficient hhazard hhazardMeasurable
        hanti hlowerBound hresidual hproposal initial)
        {path |
          (timedBlockProposalRecordPost (path coverSize)).1.val.1 =
          (timedBlockProposalRecordPost (path coverSize)).1.val.2} := rfl

/-- Hence the finite ordered pair coalesces after finitely many proposal
records with strictly positive probability whenever the baseline rate is
positive. -/
theorem timedBlockProposalRecordTrajectory_coalescence_pos
    (H : Hypergraph V)
    [MeasurableSpace (Option (BlockProposalOutcome H))]
    [MeasurableSingletonClass (Option (BlockProposalOutcome H))]
    [MeasurableSpace (Option (BlockProposalKind H))]
    [MeasurableSingletonClass (Option (BlockProposalKind H))]
    [MeasurableSpace (Option (BlockClockEvent H))]
    [MeasurableSingletonClass (Option (BlockClockEvent H))]
    [MeasurableSpace (Option (GlobalAttractiveEvent H))]
    [MeasurableSingletonClass (Option (GlobalAttractiveEvent H))]
    [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 < qMinus) (hresidualRate : 0 ≤ residualRate)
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
    (initial : OrderedPairState V)
    {coverSize : ℕ} (cover : Fin coverSize → ↥H)
    (hcover : ∀ u : V, ∃ i, u ∈ (cover i : Hyperedge V)) :
    0 <
      (timedBlockProposalRecordTrajectoryMeasure H coefficient hazard qMinus
        residualRate hqMinus.le hcoefficient hhazard hhazardMeasurable hanti
        hlowerBound hresidual hproposal initial)
        {path |
          (timedBlockProposalRecordPost (path coverSize)).1.val.1 =
          (timedBlockProposalRecordPost (path coverSize)).1.val.2} := by
  have hlower :=
    timedBlockProposalRecordTrajectory_coalescence_lower_bound H coefficient
      hazard qMinus residualRate hqMinus.le hresidualRate hcoefficient
      hhazard hhazardMeasurable hanti hlowerBound hresidual hproposal initial
      cover hcover
  have hbase :
      0 < ENNReal.ofReal
        (qMinus / totalBlockProposalRate H qMinus residualRate) :=
    ENNReal.ofReal_pos.mpr (div_pos hqMinus hproposal)
  have hpow :
      0 < (ENNReal.ofReal
        (qMinus / totalBlockProposalRate H qMinus residualRate)) ^
          coverSize := by
    rw [pos_iff_ne_zero]
    exact pow_ne_zero _ hbase.ne'
  exact lt_of_lt_of_le
    hpow hlower

end

end Renewal.FinitePDMP
