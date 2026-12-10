import Renewal.FiniteBlockCoalescence
import Renewal.GlobalAttractiveTimedMarginal

/-!
# Baseline/residual splitting for finite-block coalescence

The manuscript's finite-block minorization separates every ordered
common/excess edge clock into a state-independent baseline clock of rate
`qMinus` and two residual clocks.  This file carries out that splitting
exactly and proves the uniform aggregate residual-rate bound used by the
successful-cover event.
-/

open scoped BigOperators
open Finset

namespace Renewal.FinitePDMP

noncomputable section

set_option maxHeartbeats 12000000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Three independent accepted-clock types in the baseline/residual
decomposition. -/
inductive BlockClockKind
  | baseline
  | commonResidual
  | lowerResidual
  deriving DecidableEq, Fintype

/-- An edge together with its baseline/common-residual/lower-residual clock
type. -/
abbrev BlockClockEvent (H : Hypergraph V) := ↥H × BlockClockKind

/-- Statewise rate of a split finite-block clock. -/
def blockClockEventRate
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus : ℝ) (state : OrderedPairState V) :
    BlockClockEvent H → ℝ
  | (_edge, .baseline) => qMinus
  | (edge, .commonResidual) =>
      edgeIntensity coefficient hazard state.1.2 edge - qMinus
  | (edge, .lowerResidual) =>
      edgeIntensity coefficient hazard state.1.1 edge -
        edgeIntensity coefficient hazard state.1.2 edge

omit [Fintype V] [DecidableEq V] in
theorem blockClockEventRate_nonneg
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus : ℝ) (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (state : OrderedPairState V) (event : BlockClockEvent H) :
    0 ≤ blockClockEventRate coefficient hazard qMinus state event := by
  rcases event with ⟨edge, kind⟩
  cases kind with
  | baseline => exact hqMinus
  | commonResidual =>
      exact sub_nonneg.mpr (hlowerBound state.1.2 edge)
  | lowerResidual =>
      exact sub_nonneg.mpr
        (edgeIntensity_antitone coefficient hazard hcoefficient hhazard hanti
          state.1.1 state.1.2 state.property.2 edge)

omit [Fintype V] [DecidableEq V] in
theorem sum_blockClockKind_rate
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus : ℝ) (state : OrderedPairState V) (edge : ↥H) :
    ∑ kind : BlockClockKind,
        blockClockEventRate coefficient hazard qMinus state (edge, kind) =
      edgeIntensity coefficient hazard state.1.1 edge := by
  have huniv :
      (Finset.univ : Finset BlockClockKind) =
        {.baseline, .commonResidual, .lowerResidual} := by
    decide
  rw [huniv]
  simp [blockClockEventRate]

omit [Fintype V] [DecidableEq V] in
/-- The split clocks reproduce the lower-copy total accepted intensity
exactly. -/
theorem sum_blockClockEventRate
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus : ℝ) (state : OrderedPairState V) :
    ∑ event : BlockClockEvent H,
        blockClockEventRate coefficient hazard qMinus state event =
      totalIntensity H coefficient hazard state.1.1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_blockClockKind_rate]
  exact sum_subtype_edgeIntensity H coefficient hazard state.1.1

/-- Aggregate rate of every non-baseline split clock. -/
def totalBlockResidualRate
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus : ℝ) (state : OrderedPairState V) : ℝ :=
  ∑ edge : ↥H, (
    (edgeIntensity coefficient hazard state.1.2 edge - qMinus) +
      (edgeIntensity coefficient hazard state.1.1 edge -
        edgeIntensity coefficient hazard state.1.2 edge))

omit [Fintype V] [DecidableEq V] in
theorem totalBlockResidualRate_eq
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus : ℝ) (state : OrderedPairState V) :
    totalBlockResidualRate H coefficient hazard qMinus state =
      ∑ edge : ↥H,
        (edgeIntensity coefficient hazard state.1.1 edge - qMinus) := by
  unfold totalBlockResidualRate
  apply Finset.sum_congr rfl
  intro edge _
  ring

omit [Fintype V] [DecidableEq V] in
/-- The total residual clock rate is bounded uniformly by
`|H| * (qPlus - qMinus)`. -/
theorem totalBlockResidualRate_le
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus qPlus : ℝ)
    (hupperBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      edgeIntensity coefficient hazard age edge ≤ qPlus)
    (state : OrderedPairState V) :
    totalBlockResidualRate H coefficient hazard qMinus state ≤
      (H.card : ℝ) * (qPlus - qMinus) := by
  rw [totalBlockResidualRate_eq]
  calc
    (∑ edge : ↥H,
        (edgeIntensity coefficient hazard state.1.1 edge - qMinus)) ≤
        ∑ _edge : ↥H, (qPlus - qMinus) := by
      apply Finset.sum_le_sum
      intro edge _
      linarith [hupperBound state.1.1 edge]
    _ = (H.card : ℝ) * (qPlus - qMinus) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      simp

/-- Operation induced by a split accepted clock.  Both the baseline and the
common residual reset the two copies together; only the last clock is
unmatched. -/
def blockClockOperation
    {H : Hypergraph V} : BlockClockEvent H → AttractiveOperation V
  | (edge, .baseline) => .commonReset edge
  | (edge, .commonResidual) => .commonReset edge
  | (edge, .lowerResidual) => .lowerReset edge

omit [Fintype V] [DecidableEq V] in
theorem blockClockOperation_baseline
    {H : Hypergraph V} (edge : ↥H) :
    blockClockOperation (edge, BlockClockKind.baseline) =
      AttractiveOperation.commonReset edge := rfl

omit [Fintype V] in
/-- A list consisting solely of prescribed baseline cover rings is exactly
the deterministic common-reset cover schedule already proved to coalesce. -/
theorem applyBlockBaselineCover_coalesces
    {H : Hypergraph V} {coverSize : ℕ}
    (cover : Fin coverSize → ↥H)
    (hcover : ∀ u : V, ∃ i, u ∈ (cover i : Hyperedge V))
    (pair : (V → ℝ) × (V → ℝ)) :
    (applyAttractiveSchedule
      ((List.ofFn fun i =>
        blockClockOperation
          (cover i, BlockClockKind.baseline))) pair).1 =
      (applyAttractiveSchedule
        ((List.ofFn fun i =>
          blockClockOperation
            (cover i, BlockClockKind.baseline))) pair).2 := by
  simpa [blockClockOperation,
    FiniteBlockCoalescence.commonResetCoverSchedule] using
    (FiniteBlockCoalescence.commonResetCoverSchedule_coalesces
      (fun i => (cover i : Hyperedge V)) hcover pair)

/-! ## The split accepted-mark law -/

/-- Forget whether a common reset came from the baseline or the residual
clock.  This maps the split graphical marks to the already constructed
common/excess marks. -/
def blockClockEventProjection
    {H : Hypergraph V} : BlockClockEvent H → GlobalAttractiveEvent H
  | (edge, .baseline) => (edge, false)
  | (edge, .commonResidual) => (edge, false)
  | (edge, .lowerResidual) => (edge, true)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem blockClockEventProjection_baseline
    {H : Hypergraph V} (edge : ↥H) :
    blockClockEventProjection (edge, BlockClockKind.baseline) =
      (edge, false) := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem blockClockEventProjection_commonResidual
    {H : Hypergraph V} (edge : ↥H) :
    blockClockEventProjection (edge, BlockClockKind.commonResidual) =
      (edge, false) := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem blockClockEventProjection_lowerResidual
    {H : Hypergraph V} (edge : ↥H) :
    blockClockEventProjection (edge, BlockClockKind.lowerResidual) =
      (edge, true) := rfl

omit [Fintype V] in
/-- The total split rate over the fiber of a common/excess mark is exactly
the original common/excess rate. -/
theorem sum_blockClockEventRate_fiber
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus : ℝ) (state : OrderedPairState V)
    (target : GlobalAttractiveEvent H) :
    (∑ event : BlockClockEvent H,
        if target = blockClockEventProjection event then
          blockClockEventRate coefficient hazard qMinus state event
        else 0) =
      globalAttractiveEventRate coefficient hazard state target := by
  rcases target with ⟨targetEdge, targetMode⟩
  rw [Fintype.sum_prod_type]
  have huniv :
      (Finset.univ : Finset BlockClockKind) =
        {.baseline, .commonResidual, .lowerResidual} := by
    decide
  have hinner (edge : ↥H) :
      (∑ kind : BlockClockKind,
          if (targetEdge, targetMode) =
              blockClockEventProjection (edge, kind) then
            blockClockEventRate coefficient hazard qMinus state (edge, kind)
          else 0) =
        if targetEdge = edge then
          globalAttractiveEventRate coefficient hazard state
            (targetEdge, targetMode)
        else 0 := by
    by_cases hedge : targetEdge = edge
    · subst edge
      rw [huniv]
      cases targetMode <;>
        simp [blockClockEventProjection, blockClockEventRate,
          globalAttractiveEventRate]
    · rw [huniv]
      cases targetMode <;>
        simp [blockClockEventProjection, blockClockEventRate,
          Prod.mk.injEq, hedge]
  calc
    (∑ edge : ↥H, ∑ kind : BlockClockKind,
        if (targetEdge, targetMode) =
            blockClockEventProjection (edge, kind) then
          blockClockEventRate coefficient hazard qMinus state (edge, kind)
        else 0) =
        ∑ edge : ↥H,
          if targetEdge = edge then
            globalAttractiveEventRate coefficient hazard state
              (targetEdge, targetMode)
          else 0 := by
            apply Finset.sum_congr rfl
            intro edge _
            exact hinner edge
    _ = _ := by simp

/-- The split graphical accept/reject law at one common dominating clock. -/
noncomputable def blockClockMarkPMF
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hbound : ∀ state : OrderedPairState V,
      totalIntensity H coefficient hazard state.1.1 ≤ Λ)
    (state : OrderedPairState V) :
    PMF (Option (BlockClockEvent H)) :=
  GeneralFinitePDMP.markPMF
    (blockClockEventRate coefficient hazard qMinus) Λ hΛ
    (blockClockEventRate_nonneg coefficient hazard qMinus hqMinus
      hcoefficient hhazard hanti hlowerBound)
    (by
      intro current
      rw [GeneralFinitePDMP.totalMarkRate,
        sum_blockClockEventRate H coefficient hazard qMinus current]
      exact hbound current)
    state

omit [Fintype V] [DecidableEq V] in
@[simp] theorem blockClockMarkPMF_apply
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hbound : ∀ state : OrderedPairState V,
      totalIntensity H coefficient hazard state.1.1 ≤ Λ)
    (state : OrderedPairState V) (mark : Option (BlockClockEvent H)) :
    blockClockMarkPMF H coefficient hazard qMinus Λ hΛ hqMinus
        hcoefficient hhazard hanti hlowerBound hbound state mark =
      ENNReal.ofReal
        (GeneralFinitePDMP.markProbability
          (blockClockEventRate coefficient hazard qMinus) Λ state mark) :=
  rfl

/-- Projection of a rejected split mark remains rejected; accepted split
marks forget only the baseline/common-residual distinction. -/
def blockClockMarkProjection
    {H : Hypergraph V} :
    Option (BlockClockEvent H) → GlobalAttractiveMark H :=
  Option.map blockClockEventProjection

omit [Fintype V] in
theorem blockClockMarkProbability_fiber
    {H : Hypergraph V}
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus Λ : ℝ) (state : OrderedPairState V)
    (target : GlobalAttractiveMark H) :
    (∑ mark : Option (BlockClockEvent H),
        if target = blockClockMarkProjection mark then
          GeneralFinitePDMP.markProbability
            (blockClockEventRate coefficient hazard qMinus) Λ state mark
        else 0) =
      GeneralFinitePDMP.markProbability
        (globalAttractiveEventRate coefficient hazard) Λ state target := by
  classical
  cases target with
  | none =>
      rw [Fintype.sum_option]
      simp only [blockClockMarkProjection, Option.map_none,
        Option.map_some, reduceCtorEq, ite_true, ite_false,
        GeneralFinitePDMP.markProbability]
      rw [GeneralFinitePDMP.totalMarkRate,
        sum_blockClockEventRate H coefficient hazard qMinus state,
        GeneralFinitePDMP.totalMarkRate,
        sum_globalAttractiveEventRate H coefficient hazard state]
      simp
  | some target =>
      rw [Fintype.sum_option]
      simp only [blockClockMarkProjection, Option.map_none,
        Option.map_some, Option.some.injEq, reduceCtorEq, ite_false,
        GeneralFinitePDMP.markProbability, zero_add]
      calc
        (∑ event : BlockClockEvent H,
            if target = blockClockEventProjection event then
              blockClockEventRate coefficient hazard qMinus state event / Λ
            else 0) =
            (∑ event : BlockClockEvent H,
              if target = blockClockEventProjection event then
                blockClockEventRate coefficient hazard qMinus state event
              else 0) / Λ := by
                rw [Finset.sum_div]
                apply Finset.sum_congr rfl
                intro event _
                split <;> simp
        _ = globalAttractiveEventRate coefficient hazard state target / Λ := by
          rw [sum_blockClockEventRate_fiber]

omit [Fintype V] in
/-- After forgetting the source of a common ring, the split mark PMF is
exactly the common/excess mark PMF used by the all-edge attractive process. -/
theorem blockClockMarkPMF_map_projection
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hbound : ∀ state : OrderedPairState V,
      totalIntensity H coefficient hazard state.1.1 ≤ Λ)
    (state : OrderedPairState V) :
    (blockClockMarkPMF H coefficient hazard qMinus Λ hΛ hqMinus
      hcoefficient hhazard hanti hlowerBound hbound state).map
        blockClockMarkProjection =
      GeneralFinitePDMP.markPMF
        (globalAttractiveEventRate coefficient hazard) Λ hΛ
        (globalAttractiveEventRate_nonneg coefficient hazard hcoefficient
          hhazard hanti)
        (by
          intro current
          rw [GeneralFinitePDMP.totalMarkRate,
            sum_globalAttractiveEventRate H coefficient hazard current]
          exact hbound current)
        state := by
  classical
  apply PMF.ext
  intro target
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [blockClockMarkPMF_apply, GeneralFinitePDMP.markPMF_apply]
  calc
    (∑ mark,
        if target = blockClockMarkProjection mark then
          ENNReal.ofReal
            (GeneralFinitePDMP.markProbability
              (blockClockEventRate coefficient hazard qMinus) Λ state mark)
        else 0) =
        ∑ mark, ENNReal.ofReal
          (if target = blockClockMarkProjection mark then
            GeneralFinitePDMP.markProbability
              (blockClockEventRate coefficient hazard qMinus) Λ state mark
          else 0) := by
      apply Finset.sum_congr rfl
      intro mark _
      split <;> simp
    _ = ENNReal.ofReal
        (∑ mark,
          if target = blockClockMarkProjection mark then
            GeneralFinitePDMP.markProbability
              (blockClockEventRate coefficient hazard qMinus) Λ state mark
          else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro mark _
      split
      · exact
          (GeneralFinitePDMP.markProbability_nonneg_sum
            (blockClockEventRate coefficient hazard qMinus) Λ hΛ
            (blockClockEventRate_nonneg coefficient hazard qMinus hqMinus
              hcoefficient hhazard hanti hlowerBound)
            (by
              intro current
              rw [GeneralFinitePDMP.totalMarkRate,
                sum_blockClockEventRate H coefficient hazard qMinus current]
              exact hbound current)
            state).1 mark
      · exact le_rfl
    _ = _ := by
      rw [blockClockMarkProbability_fiber]

/-! ## Equality of the split and common/excess reset laws -/

/-- State update of an accepted split clock. -/
def applyBlockClockEvent
    {H : Hypergraph V}
    (event : BlockClockEvent H) (state : OrderedPairState V) :
    OrderedPairState V :=
  applyGlobalAttractiveEvent (blockClockEventProjection event) state

omit [Fintype V] in
theorem applyBlockClockEvent_eq_operation
    {H : Hypergraph V}
    (event : BlockClockEvent H) (state : OrderedPairState V) :
    applyBlockClockEvent event state =
      applyOrderedGlobalAttractiveMark
        (state, some (blockClockEventProjection event)) := rfl

omit [Fintype V] in
theorem applyMark_applyBlockClockEvent
    {H : Hypergraph V}
    (mark : Option (BlockClockEvent H)) (state : OrderedPairState V) :
    GeneralFinitePDMP.applyMark applyBlockClockEvent mark state =
      GeneralFinitePDMP.applyMark applyGlobalAttractiveEvent
        (blockClockMarkProjection mark) state := by
  cases mark <;> rfl

/-- Push the split accept/reject law through its state update. -/
noncomputable def blockClockResetPMF
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hbound : ∀ state : OrderedPairState V,
      totalIntensity H coefficient hazard state.1.1 ≤ Λ)
    (state : OrderedPairState V) :
    PMF (OrderedPairState V) :=
  (blockClockMarkPMF H coefficient hazard qMinus Λ hΛ hqMinus
    hcoefficient hhazard hanti hlowerBound hbound state).map
      (fun mark =>
        GeneralFinitePDMP.applyMark applyBlockClockEvent mark state)

omit [Fintype V] in
/-- At every state the split graphical reset law is exactly the previously
constructed all-edge common/excess reset law. -/
theorem blockClockResetPMF_eq_global
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus Λ : ℝ) (hΛ : 0 < Λ)
    (hqMinus : 0 ≤ qMinus)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hbound : ∀ state : OrderedPairState V,
      totalIntensity H coefficient hazard state.1.1 ≤ Λ)
    (state : OrderedPairState V) :
    blockClockResetPMF H coefficient hazard qMinus Λ hΛ hqMinus
        hcoefficient hhazard hanti hlowerBound hbound state =
      (GeneralFinitePDMP.markPMF
        (globalAttractiveEventRate coefficient hazard) Λ hΛ
        (globalAttractiveEventRate_nonneg coefficient hazard hcoefficient
          hhazard hanti)
        (by
          intro current
          rw [GeneralFinitePDMP.totalMarkRate,
            sum_globalAttractiveEventRate H coefficient hazard current]
          exact hbound current)
        state).map
        (fun mark =>
          GeneralFinitePDMP.applyMark applyGlobalAttractiveEvent mark state) := by
  let split :=
    blockClockMarkPMF H coefficient hazard qMinus Λ hΛ hqMinus
      hcoefficient hhazard hanti hlowerBound hbound state
  let projected :=
    GeneralFinitePDMP.markPMF
      (globalAttractiveEventRate coefficient hazard) Λ hΛ
      (globalAttractiveEventRate_nonneg coefficient hazard hcoefficient
        hhazard hanti)
      (by
        intro current
        rw [GeneralFinitePDMP.totalMarkRate,
          sum_globalAttractiveEventRate H coefficient hazard current]
        exact hbound current)
      state
  let globalApply : GlobalAttractiveMark H → OrderedPairState V :=
    fun mark =>
      GeneralFinitePDMP.applyMark applyGlobalAttractiveEvent mark state
  have hfun :
      (fun mark : Option (BlockClockEvent H) =>
        GeneralFinitePDMP.applyMark applyBlockClockEvent mark state) =
        globalApply ∘ blockClockMarkProjection := by
    funext mark
    exact applyMark_applyBlockClockEvent mark state
  unfold blockClockResetPMF
  change split.map
      (fun mark =>
        GeneralFinitePDMP.applyMark applyBlockClockEvent mark state) =
    projected.map globalApply
  calc
    split.map
        (fun mark =>
          GeneralFinitePDMP.applyMark applyBlockClockEvent mark state) =
      split.map (globalApply ∘ blockClockMarkProjection) := by rw [hfun]
    _ = (split.map blockClockMarkProjection).map globalApply :=
      (PMF.map_comp blockClockMarkProjection split globalApply).symm
    _ = projected.map globalApply := by
      rw [show split.map blockClockMarkProjection = projected from
        blockClockMarkPMF_map_projection H coefficient hazard qMinus Λ hΛ
          hqMinus hcoefficient hhazard hanti hlowerBound hbound state]

end

end Renewal.FinitePDMP
