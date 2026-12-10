import Renewal.FiniteBlockPoissonCounts

/-!
# Fixed proposal layer for the finite-block graphical split

The split graphical mark law is refined into a state-independent proposal:
either one baseline edge proposes, or one aggregate residual clock proposes.
Only the conditional outcome of the residual proposal depends on the current
state.  Forgetting this refinement recovers the exact split mark PMF.
-/

open scoped BigOperators ENNReal
open Finset

namespace Renewal.FinitePDMP

noncomputable section

set_option maxHeartbeats 12000000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A fixed proposal is either a baseline edge, or an aggregate residual
proposal carrying an optional accepted common/lower residual mark. -/
abbrev BlockProposalOutcome (H : Hypergraph V) :=
  Sum ↥H (Option (GlobalAttractiveEvent H))

/-- Fixed coarse proposal category: a chosen baseline edge, or the aggregate
residual clock. -/
abbrev BlockProposalKind (H : Hypergraph V) := Sum ↥H Unit

/-- Forget the conditional outcome of the aggregate residual proposal. -/
def blockProposalKind
    {H : Hypergraph V} : BlockProposalOutcome H → BlockProposalKind H
  | .inl edge => .inl edge
  | .inr _ => .inr ()

/-- Convert a refined proposal outcome to the baseline/residual accepted mark
used by `blockClockMarkPMF`. -/
def blockProposalAcceptedMark
    {H : Hypergraph V} :
    BlockProposalOutcome H → Option (BlockClockEvent H)
  | .inl edge => some (edge, .baseline)
  | .inr none => none
  | .inr (some (edge, false)) => some (edge, .commonResidual)
  | .inr (some (edge, true)) => some (edge, .lowerResidual)

/-- Collapse the outer uniformization rejection together with the refined
proposal rejection into the ordinary split-clock accepted mark. -/
def blockProposalOuterAcceptedMark
    {H : Hypergraph V} :
    Option (BlockProposalOutcome H) → Option (BlockClockEvent H)
  | none => none
  | some outcome => blockProposalAcceptedMark outcome

/-- Coarse proposal category, retaining the zero-mass outer uniformization
rejection as `none`. -/
def blockProposalOuterKind
    {H : Hypergraph V} :
    Option (BlockProposalOutcome H) → Option (BlockProposalKind H)
  | none => none
  | some outcome => some (blockProposalKind outcome)

/-- Total fixed proposal rate: all baseline edges plus one aggregate
residual proposal clock. -/
def totalBlockProposalRate
    (H : Hypergraph V) (qMinus residualRate : ℝ) : ℝ :=
  (H.card : ℝ) * qMinus + residualRate

/-- Raw rate of a refined proposal outcome.  Baseline outcomes have fixed
rate `qMinus`; the aggregate residual clock is split into a rejection mass
and the state-dependent accepted residual marks. -/
def blockProposalOutcomeRate
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ) (state : OrderedPairState V) :
    BlockProposalOutcome H → ℝ
  | .inl _edge => qMinus
  | .inr none =>
      residualRate -
        totalBlockResidualRate H coefficient hazard qMinus state
  | .inr (some (edge, false)) =>
      blockClockEventRate coefficient hazard qMinus state
        (edge, .commonResidual)
  | .inr (some (edge, true)) =>
      blockClockEventRate coefficient hazard qMinus state
        (edge, .lowerResidual)

/-- Real probability assigned to a refined proposal outcome. -/
def blockProposalOutcomeProbability
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ) (state : OrderedPairState V) :
    BlockProposalOutcome H → ℝ
  | .inl _edge =>
      qMinus / totalBlockProposalRate H qMinus residualRate
  | .inr none =>
      (residualRate -
        totalBlockResidualRate H coefficient hazard qMinus state) /
          totalBlockProposalRate H qMinus residualRate
  | .inr (some (edge, false)) =>
      blockClockEventRate coefficient hazard qMinus state
        (edge, .commonResidual) /
          totalBlockProposalRate H qMinus residualRate
  | .inr (some (edge, true)) =>
      blockClockEventRate coefficient hazard qMinus state
        (edge, .lowerResidual) /
          totalBlockProposalRate H qMinus residualRate

omit [Fintype V] [DecidableEq V] in
theorem blockProposalOutcomeProbability_eq_rate_div
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ) (state : OrderedPairState V)
    (outcome : BlockProposalOutcome H) :
    blockProposalOutcomeProbability H coefficient hazard qMinus residualRate
        state outcome =
      blockProposalOutcomeRate H coefficient hazard qMinus residualRate
        state outcome /
          totalBlockProposalRate H qMinus residualRate := by
  rcases outcome with edge | residual
  · rfl
  · cases residual with
    | none => rfl
    | some event =>
        rcases event with ⟨edge, mode⟩
        cases mode <;> rfl

omit [Fintype V] [DecidableEq V] in
theorem sum_residualBlockProposalRate
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ) (state : OrderedPairState V) :
    ((residualRate -
        totalBlockResidualRate H coefficient hazard qMinus state) +
      ∑ event : GlobalAttractiveEvent H, (
        match event.2 with
        | false =>
            blockClockEventRate coefficient hazard qMinus state
              (event.1, .commonResidual)
        | true =>
            blockClockEventRate coefficient hazard qMinus state
              (event.1, .lowerResidual))) =
      residualRate := by
  rw [Fintype.sum_prod_type]
  have hbool :
      ∀ edge : ↥H,
        (∑ mode : Bool,
          match mode with
          | false =>
              blockClockEventRate coefficient hazard qMinus state
                (edge, .commonResidual)
          | true =>
              blockClockEventRate coefficient hazard qMinus state
                (edge, .lowerResidual)) =
          (edgeIntensity coefficient hazard state.1.2 edge - qMinus) +
            (edgeIntensity coefficient hazard state.1.1 edge -
              edgeIntensity coefficient hazard state.1.2 edge) := by
    intro edge
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [huniv]
    simp [blockClockEventRate]
  simp_rw [hbool]
  unfold totalBlockResidualRate
  ring

omit [Fintype V] [DecidableEq V] in
theorem sum_residualBlockProposalOutcomeRate
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ) (state : OrderedPairState V) :
    blockProposalOutcomeRate H coefficient hazard qMinus residualRate
        state (.inr none) +
      ∑ event : GlobalAttractiveEvent H,
        blockProposalOutcomeRate H coefficient hazard qMinus residualRate
          state (.inr (some event)) =
      residualRate := by
  have hnone :
      blockProposalOutcomeRate H coefficient hazard qMinus residualRate
          state (.inr none) =
        residualRate -
          totalBlockResidualRate H coefficient hazard qMinus state := rfl
  have haccepted (event : GlobalAttractiveEvent H) :
      blockProposalOutcomeRate H coefficient hazard qMinus residualRate
          state (.inr (some event)) =
        match event.2 with
        | false =>
            blockClockEventRate coefficient hazard qMinus state
              (event.1, .commonResidual)
        | true =>
            blockClockEventRate coefficient hazard qMinus state
              (event.1, .lowerResidual) := by
    rcases event with ⟨edge, mode⟩
    cases mode <;> rfl
  rw [hnone]
  simp_rw [haccepted]
  exact sum_residualBlockProposalRate H coefficient hazard qMinus
    residualRate state

omit [Fintype V] [DecidableEq V] in
theorem sum_blockProposalOutcomeRate
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ) (state : OrderedPairState V) :
    ∑ outcome : BlockProposalOutcome H,
      blockProposalOutcomeRate H coefficient hazard qMinus residualRate
        state outcome =
      totalBlockProposalRate H qMinus residualRate := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  have hbaseline :
      (∑ edge : ↥H,
        blockProposalOutcomeRate H coefficient hazard qMinus residualRate
          state (.inl edge)) =
        (H.card : ℝ) * qMinus := by
    simp only [blockProposalOutcomeRate, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_coe]
  rw [hbaseline]
  rw [sum_residualBlockProposalOutcomeRate H coefficient hazard qMinus
    residualRate state]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem sum_residualBlockProposalOutcomeProbability
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ) (state : OrderedPairState V) :
    blockProposalOutcomeProbability H coefficient hazard qMinus residualRate
        state (.inr none) +
      ∑ event : GlobalAttractiveEvent H,
        blockProposalOutcomeProbability H coefficient hazard qMinus
          residualRate state (.inr (some event)) =
      residualRate / totalBlockProposalRate H qMinus residualRate := by
  have hnone :
      blockProposalOutcomeProbability H coefficient hazard qMinus residualRate
          state (.inr none) =
        (residualRate -
          totalBlockResidualRate H coefficient hazard qMinus state) /
            totalBlockProposalRate H qMinus residualRate := rfl
  have haccepted (event : GlobalAttractiveEvent H) :
      blockProposalOutcomeProbability H coefficient hazard qMinus residualRate
          state (.inr (some event)) =
        (match event.2 with
        | false =>
            blockClockEventRate coefficient hazard qMinus state
              (event.1, .commonResidual)
        | true =>
            blockClockEventRate coefficient hazard qMinus state
              (event.1, .lowerResidual)) /
          totalBlockProposalRate H qMinus residualRate := by
    rcases event with ⟨edge, mode⟩
    cases mode <;> rfl
  rw [hnone]
  simp_rw [haccepted]
  rw [← Finset.sum_div, ← add_div,
    sum_residualBlockProposalRate H coefficient hazard qMinus residualRate
      state]

omit [Fintype V] [DecidableEq V] in
theorem sum_blockProposalOutcomeProbability
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ) (state : OrderedPairState V)
    (hproposal : totalBlockProposalRate H qMinus residualRate ≠ 0) :
    ∑ outcome : BlockProposalOutcome H,
      blockProposalOutcomeProbability H coefficient hazard qMinus
        residualRate state outcome = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  have hbaseline :
      (∑ edge : ↥H,
        blockProposalOutcomeProbability H coefficient hazard qMinus
          residualRate state (.inl edge)) =
        (H.card : ℝ) * qMinus /
          totalBlockProposalRate H qMinus residualRate := by
    simp only [blockProposalOutcomeProbability, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  rw [hbaseline]
  rw [sum_residualBlockProposalOutcomeProbability H coefficient hazard
    qMinus residualRate state]
  rw [← add_div]
  change totalBlockProposalRate H qMinus residualRate /
      totalBlockProposalRate H qMinus residualRate = 1
  exact div_self hproposal

omit [Fintype V] [DecidableEq V] in
theorem blockProposalOutcomeProbability_nonneg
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (state : OrderedPairState V) :
    ∀ outcome : BlockProposalOutcome H,
      0 ≤ blockProposalOutcomeProbability H coefficient hazard qMinus
        residualRate state outcome := by
  intro outcome
  rcases outcome with edge | residual
  · exact div_nonneg hqMinus hproposal.le
  · cases residual with
    | none =>
        exact div_nonneg (sub_nonneg.mpr (hresidual state)) hproposal.le
    | some event =>
        rcases event with ⟨edge, mode⟩
        cases mode with
        | false =>
            exact div_nonneg
              (blockClockEventRate_nonneg coefficient hazard qMinus hqMinus
                hcoefficient hhazard hanti hlowerBound state
                  (edge, .commonResidual))
              hproposal.le
        | true =>
            exact div_nonneg
              (blockClockEventRate_nonneg coefficient hazard qMinus hqMinus
                hcoefficient hhazard hanti hlowerBound state
                  (edge, .lowerResidual))
              hproposal.le

omit [Fintype V] [DecidableEq V] in
theorem blockProposalOutcomeRate_nonneg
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
    (state : OrderedPairState V) :
    ∀ outcome : BlockProposalOutcome H,
      0 ≤ blockProposalOutcomeRate H coefficient hazard qMinus residualRate
        state outcome := by
  intro outcome
  rcases outcome with edge | residual
  · exact hqMinus
  · cases residual with
    | none => exact sub_nonneg.mpr (hresidual state)
    | some event =>
        rcases event with ⟨edge, mode⟩
        cases mode with
        | false =>
            exact blockClockEventRate_nonneg coefficient hazard qMinus
              hqMinus hcoefficient hhazard hanti hlowerBound state
                (edge, .commonResidual)
        | true =>
            exact blockClockEventRate_nonneg coefficient hazard qMinus
              hqMinus hcoefficient hhazard hanti hlowerBound state
                (edge, .lowerResidual)

/-- Normalized refined proposal PMF. -/
noncomputable def blockProposalOutcomePMF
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (state : OrderedPairState V) :
    PMF (BlockProposalOutcome H) :=
  PMF.ofFintype
    (fun outcome => ENNReal.ofReal
      (blockProposalOutcomeProbability H coefficient hazard qMinus
        residualRate state outcome))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · rw [sum_blockProposalOutcomeProbability H coefficient hazard qMinus
          residualRate state hproposal.ne']
        simp
      · intro outcome _
        exact blockProposalOutcomeProbability_nonneg H coefficient hazard
          qMinus residualRate hqMinus hcoefficient hhazard hanti hlowerBound
          hresidual hproposal state outcome)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem blockProposalOutcomePMF_apply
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (state : OrderedPairState V) (outcome : BlockProposalOutcome H) :
    blockProposalOutcomePMF H coefficient hazard qMinus residualRate hqMinus
        hcoefficient hhazard hanti hlowerBound hresidual hproposal state
        outcome =
      ENNReal.ofReal
        (blockProposalOutcomeProbability H coefficient hazard qMinus
          residualRate state outcome) := rfl

omit [Fintype V] in
/-- Because the refined raw rates sum to the proposal rate, the outer
uniformization rejection has zero mass.  The resulting mark PMF is exactly
the refined outcome PMF embedded by `some`. -/
theorem blockProposalMarkPMF_eq_map_some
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (state : OrderedPairState V) :
    GeneralFinitePDMP.markPMF
        (blockProposalOutcomeRate H coefficient hazard qMinus residualRate)
        (totalBlockProposalRate H qMinus residualRate) hproposal
        (blockProposalOutcomeRate_nonneg H coefficient hazard qMinus
          residualRate hqMinus hcoefficient hhazard hanti hlowerBound
          hresidual)
        (by
          intro current
          rw [GeneralFinitePDMP.totalMarkRate,
            sum_blockProposalOutcomeRate H coefficient hazard qMinus
              residualRate current])
        state =
      (blockProposalOutcomePMF H coefficient hazard qMinus residualRate
        hqMinus hcoefficient hhazard hanti hlowerBound hresidual hproposal
        state).map some := by
  classical
  apply PMF.ext
  intro target
  cases target with
  | none =>
      rw [GeneralFinitePDMP.markPMF_apply, PMF.map_apply, tsum_fintype]
      simp [GeneralFinitePDMP.markProbability,
        GeneralFinitePDMP.totalMarkRate,
        sum_blockProposalOutcomeRate H coefficient hazard qMinus residualRate,
        hproposal.ne']
  | some outcome =>
      rw [GeneralFinitePDMP.markPMF_apply, PMF.map_apply, tsum_fintype]
      simp only [Option.some.injEq]
      rw [Finset.sum_eq_single outcome]
      · rw [blockProposalOutcomePMF_apply, if_pos rfl]
        simp only [GeneralFinitePDMP.markProbability]
        congr 1
        exact (blockProposalOutcomeProbability_eq_rate_div H coefficient
          hazard qMinus residualRate state outcome).symm
      · intro other _ hne
        rw [if_neg (Ne.symm hne)]
      · simp

omit [Fintype V] in
/-- The coarse proposal category has a state-independent law: each baseline
edge has probability `qMinus/Λ`, and the single residual clock has
probability `residualRate/Λ`. -/
theorem blockProposalOutcomeProbability_kind_fiber
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ) (state : OrderedPairState V)
    (target : BlockProposalKind H) :
    (∑ outcome : BlockProposalOutcome H,
      if target = blockProposalKind outcome then
        blockProposalOutcomeProbability H coefficient hazard qMinus
          residualRate state outcome
      else 0) =
      match target with
      | .inl _ => qMinus / totalBlockProposalRate H qMinus residualRate
      | .inr _ =>
          residualRate / totalBlockProposalRate H qMinus residualRate := by
  rcases target with edge | residualKind
  · rw [Fintype.sum_sum_type]
    simp [blockProposalKind, blockProposalOutcomeProbability]
  · rw [Fintype.sum_sum_type, Fintype.sum_option]
    simp only [blockProposalKind, reduceCtorEq, ite_false, ite_true,
      sum_const_zero, zero_add]
    exact sum_residualBlockProposalOutcomeProbability H coefficient hazard
      qMinus residualRate state

omit [Fintype V] [DecidableEq V] in
/-- State-independent probability of a coarse baseline-edge or aggregate
residual proposal. -/
def blockProposalKindProbability
    (H : Hypergraph V) (qMinus residualRate : ℝ) :
    BlockProposalKind H → ℝ
  | .inl _ => qMinus / totalBlockProposalRate H qMinus residualRate
  | .inr _ => residualRate / totalBlockProposalRate H qMinus residualRate

omit [Fintype V] [DecidableEq V] in
theorem sum_blockProposalKindProbability
    (H : Hypergraph V) (qMinus residualRate : ℝ)
    (hproposal : totalBlockProposalRate H qMinus residualRate ≠ 0) :
    ∑ kind : BlockProposalKind H,
      blockProposalKindProbability H qMinus residualRate kind = 1 := by
  rw [Fintype.sum_sum_type]
  have hbaseline :
      (∑ _edge : ↥H,
        qMinus / totalBlockProposalRate H qMinus residualRate) =
        (H.card : ℝ) * qMinus /
          totalBlockProposalRate H qMinus residualRate := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.card_univ, Fintype.card_coe]
    ring
  simp only [blockProposalKindProbability]
  rw [hbaseline]
  simp only [Fintype.sum_unique]
  rw [← add_div]
  change totalBlockProposalRate H qMinus residualRate /
      totalBlockProposalRate H qMinus residualRate = 1
  exact div_self hproposal

omit [Fintype V] [DecidableEq V] in
theorem blockProposalKindProbability_nonneg
    (H : Hypergraph V) (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus) (hresidualRate : 0 ≤ residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate) :
    ∀ kind : BlockProposalKind H,
      0 ≤ blockProposalKindProbability H qMinus residualRate kind := by
  intro kind
  rcases kind with edge | residual
  · exact div_nonneg hqMinus hproposal.le
  · exact div_nonneg hresidualRate hproposal.le

omit [Fintype V] [DecidableEq V] in
/-- The fixed, state-independent coarse proposal PMF. -/
noncomputable def blockProposalKindPMF
    (H : Hypergraph V) (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus) (hresidualRate : 0 ≤ residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate) :
    PMF (BlockProposalKind H) :=
  PMF.ofFintype
    (fun kind =>
      ENNReal.ofReal
        (blockProposalKindProbability H qMinus residualRate kind))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · rw [sum_blockProposalKindProbability H qMinus residualRate
          hproposal.ne']
        simp
      · intro kind _
        exact blockProposalKindProbability_nonneg H qMinus residualRate
          hqMinus hresidualRate hproposal kind)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem blockProposalKindPMF_apply
    (H : Hypergraph V) (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus) (hresidualRate : 0 ≤ residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (kind : BlockProposalKind H) :
    blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
        hproposal kind =
      ENNReal.ofReal
        (blockProposalKindProbability H qMinus residualRate kind) := rfl

omit [Fintype V] in
/-- The coarse category of a refined proposal has the fixed proposal law,
independently of the current ordered age state. -/
theorem blockProposalOutcomePMF_map_kind
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus) (hresidualRate : 0 ≤ residualRate)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (state : OrderedPairState V) :
    (blockProposalOutcomePMF H coefficient hazard qMinus residualRate hqMinus
      hcoefficient hhazard hanti hlowerBound hresidual hproposal state).map
        blockProposalKind =
      blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
        hproposal := by
  classical
  apply PMF.ext
  intro target
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [blockProposalOutcomePMF_apply, blockProposalKindPMF_apply]
  calc
    (∑ outcome,
        if target = blockProposalKind outcome then
          ENNReal.ofReal
            (blockProposalOutcomeProbability H coefficient hazard qMinus
              residualRate state outcome)
        else 0) =
        ∑ outcome, ENNReal.ofReal
          (if target = blockProposalKind outcome then
            blockProposalOutcomeProbability H coefficient hazard qMinus
              residualRate state outcome
          else 0) := by
      apply Finset.sum_congr rfl
      intro outcome _
      split <;> simp
    _ = ENNReal.ofReal
        (∑ outcome,
          if target = blockProposalKind outcome then
            blockProposalOutcomeProbability H coefficient hazard qMinus
              residualRate state outcome
          else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro outcome _
      split
      · exact blockProposalOutcomeProbability_nonneg H coefficient hazard
          qMinus residualRate hqMinus hcoefficient hhazard hanti hlowerBound
          hresidual hproposal state outcome
      · exact le_rfl
    _ = _ := by
      rw [blockProposalOutcomeProbability_kind_fiber H coefficient hazard
        qMinus residualRate state]
      cases target <;> rfl

omit [Fintype V] in
/-- Summing refined proposal probabilities over an accepted-mark fiber
recovers the corresponding split-clock mark probability. -/
theorem blockProposalOutcomeProbability_acceptedMark_fiber
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ) (state : OrderedPairState V)
    (hproposal : totalBlockProposalRate H qMinus residualRate ≠ 0)
    (target : Option (BlockClockEvent H)) :
    (∑ outcome : BlockProposalOutcome H,
      if target = blockProposalAcceptedMark outcome then
        blockProposalOutcomeProbability H coefficient hazard qMinus
          residualRate state outcome
      else 0) =
      GeneralFinitePDMP.markProbability
        (blockClockEventRate coefficient hazard qMinus)
        (totalBlockProposalRate H qMinus residualRate) state target := by
  cases target with
  | none =>
      rw [Fintype.sum_sum_type, Fintype.sum_option,
        Fintype.sum_prod_type]
      simp [blockProposalAcceptedMark, blockProposalOutcomeProbability,
        GeneralFinitePDMP.markProbability, GeneralFinitePDMP.totalMarkRate,
        sum_blockClockEventRate, totalBlockProposalRate]
      rw [totalBlockResidualRate_eq]
      rw [← sum_subtype_edgeIntensity H coefficient hazard state.1.1]
      rw [Finset.sum_sub_distrib]
      have hbaseline :
          (∑ _edge : ↥H, qMinus) = (H.card : ℝ) * qMinus := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        simp
      rw [hbaseline]
      have hdenom :
          residualRate + (H.card : ℝ) * qMinus ≠ 0 := by
        rw [add_comm]
        exact hproposal
      rw [add_comm ((H.card : ℝ) * qMinus) residualRate]
      simp only [div_eq_mul_inv]
      calc
        (residualRate -
            ((∑ edge : ↥H,
                edgeIntensity coefficient hazard state.1.1 edge) -
              (H.card : ℝ) * qMinus)) *
              (residualRate + (H.card : ℝ) * qMinus)⁻¹ =
            (residualRate + (H.card : ℝ) * qMinus) *
                (residualRate + (H.card : ℝ) * qMinus)⁻¹ -
              (∑ edge : ↥H,
                  edgeIntensity coefficient hazard state.1.1 edge) *
                (residualRate + (H.card : ℝ) * qMinus)⁻¹ := by ring
        _ = 1 -
              (∑ edge : ↥H,
                  edgeIntensity coefficient hazard state.1.1 edge) *
                (residualRate + (H.card : ℝ) * qMinus)⁻¹ := by
              rw [mul_inv_cancel₀ hdenom]
  | some event =>
      rcases event with ⟨edge, kind⟩
      cases kind with
      | baseline =>
          rw [Fintype.sum_sum_type, Fintype.sum_option,
            Fintype.sum_prod_type]
          simp [blockProposalAcceptedMark, blockProposalOutcomeProbability,
            GeneralFinitePDMP.markProbability, blockClockEventRate]
      | commonResidual =>
          rw [Fintype.sum_sum_type, Fintype.sum_option,
            Fintype.sum_prod_type]
          simp [blockProposalAcceptedMark, blockProposalOutcomeProbability,
            GeneralFinitePDMP.markProbability, blockClockEventRate]
      | lowerResidual =>
          rw [Fintype.sum_sum_type, Fintype.sum_option,
            Fintype.sum_prod_type]
          simp [blockProposalAcceptedMark, blockProposalOutcomeProbability,
            GeneralFinitePDMP.markProbability, blockClockEventRate]

omit [Fintype V] in
/-- Forgetting the proposal refinement gives exactly the split
baseline/common-residual/lower-residual accept/reject law. -/
theorem blockProposalOutcomePMF_map_acceptedMark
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (state : OrderedPairState V) :
    (blockProposalOutcomePMF H coefficient hazard qMinus residualRate hqMinus
      hcoefficient hhazard hanti hlowerBound hresidual hproposal state).map
        blockProposalAcceptedMark =
      blockClockMarkPMF H coefficient hazard qMinus
        (totalBlockProposalRate H qMinus residualRate) hproposal hqMinus
        hcoefficient hhazard hanti hlowerBound
        (by
          intro current
          have hres := hresidual current
          rw [totalBlockResidualRate_eq] at hres
          unfold totalBlockProposalRate
          rw [← sum_subtype_edgeIntensity]
          have hbaseline :
              (∑ _edge : ↥H, qMinus) = (H.card : ℝ) * qMinus := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            simp
          calc
            (∑ edge : ↥H,
                edgeIntensity coefficient hazard current.1.1 edge) =
                (H.card : ℝ) * qMinus +
                  ∑ edge : ↥H,
                    (edgeIntensity coefficient hazard current.1.1 edge -
                      qMinus) := by
                  rw [← hbaseline, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro edge _
                  ring
            _ ≤ (H.card : ℝ) * qMinus + residualRate :=
              add_le_add_right hres ((H.card : ℝ) * qMinus))
        state := by
  classical
  apply PMF.ext
  intro target
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [blockProposalOutcomePMF_apply, blockClockMarkPMF_apply]
  calc
    (∑ outcome,
        if target = blockProposalAcceptedMark outcome then
          ENNReal.ofReal
            (blockProposalOutcomeProbability H coefficient hazard qMinus
              residualRate state outcome)
        else 0) =
        ∑ outcome, ENNReal.ofReal
          (if target = blockProposalAcceptedMark outcome then
            blockProposalOutcomeProbability H coefficient hazard qMinus
              residualRate state outcome
          else 0) := by
      apply Finset.sum_congr rfl
      intro outcome _
      split <;> simp
    _ = ENNReal.ofReal
        (∑ outcome,
          if target = blockProposalAcceptedMark outcome then
            blockProposalOutcomeProbability H coefficient hazard qMinus
              residualRate state outcome
          else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro outcome _
      split
      · exact blockProposalOutcomeProbability_nonneg H coefficient hazard
          qMinus residualRate hqMinus hcoefficient hhazard hanti hlowerBound
          hresidual hproposal state outcome
      · exact le_rfl
    _ = _ := by
      rw [blockProposalOutcomeProbability_acceptedMark_fiber H coefficient
        hazard qMinus residualRate state hproposal.ne']

omit [Fintype V] in
/-- The full refined uniformization mark, after collapsing both rejection
layers, is exactly the split baseline/residual mark law. -/
theorem blockProposalMarkPMF_map_outerAcceptedMark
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
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (state : OrderedPairState V) :
    (GeneralFinitePDMP.markPMF
      (blockProposalOutcomeRate H coefficient hazard qMinus residualRate)
      (totalBlockProposalRate H qMinus residualRate) hproposal
      (blockProposalOutcomeRate_nonneg H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hanti hlowerBound hresidual)
      (by
        intro current
        rw [GeneralFinitePDMP.totalMarkRate,
          sum_blockProposalOutcomeRate H coefficient hazard qMinus
            residualRate current])
      state).map blockProposalOuterAcceptedMark =
      blockClockMarkPMF H coefficient hazard qMinus
        (totalBlockProposalRate H qMinus residualRate) hproposal hqMinus
        hcoefficient hhazard hanti hlowerBound
        (by
          intro current
          have hres := hresidual current
          rw [totalBlockResidualRate_eq] at hres
          unfold totalBlockProposalRate
          rw [← sum_subtype_edgeIntensity]
          have hbaseline :
              (∑ _edge : ↥H, qMinus) = (H.card : ℝ) * qMinus := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            simp
          calc
            (∑ edge : ↥H,
                edgeIntensity coefficient hazard current.1.1 edge) =
                (H.card : ℝ) * qMinus +
                  ∑ edge : ↥H,
                    (edgeIntensity coefficient hazard current.1.1 edge -
                      qMinus) := by
                  rw [← hbaseline, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro edge _
                  ring
            _ ≤ (H.card : ℝ) * qMinus + residualRate :=
              add_le_add_right hres ((H.card : ℝ) * qMinus))
        state := by
  rw [blockProposalMarkPMF_eq_map_some H coefficient hazard qMinus
    residualRate hqMinus hcoefficient hhazard hanti hlowerBound hresidual
    hproposal state]
  calc
    ((blockProposalOutcomePMF H coefficient hazard qMinus residualRate
        hqMinus hcoefficient hhazard hanti hlowerBound hresidual hproposal
        state).map some).map blockProposalOuterAcceptedMark =
        (blockProposalOutcomePMF H coefficient hazard qMinus residualRate
          hqMinus hcoefficient hhazard hanti hlowerBound hresidual hproposal
          state).map blockProposalAcceptedMark := by
            rw [PMF.map_comp]
            rfl
    _ = _ := blockProposalOutcomePMF_map_acceptedMark H coefficient hazard
      qMinus residualRate hqMinus hcoefficient hhazard hanti hlowerBound
      hresidual hproposal state

omit [Fintype V] in
/-- The coarse category of the full uniformization mark is a fixed law,
independent of the current state; its outer rejection has zero mass. -/
theorem blockProposalMarkPMF_map_outerKind
    (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (qMinus residualRate : ℝ)
    (hqMinus : 0 ≤ qMinus) (hresidualRate : 0 ≤ residualRate)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (hlowerBound : ∀ age : V → ℝ, ∀ edge : ↥H,
      qMinus ≤ edgeIntensity coefficient hazard age edge)
    (hresidual : ∀ state,
      totalBlockResidualRate H coefficient hazard qMinus state ≤
        residualRate)
    (hproposal : 0 < totalBlockProposalRate H qMinus residualRate)
    (state : OrderedPairState V) :
    (GeneralFinitePDMP.markPMF
      (blockProposalOutcomeRate H coefficient hazard qMinus residualRate)
      (totalBlockProposalRate H qMinus residualRate) hproposal
      (blockProposalOutcomeRate_nonneg H coefficient hazard qMinus
        residualRate hqMinus hcoefficient hhazard hanti hlowerBound hresidual)
      (by
        intro current
        rw [GeneralFinitePDMP.totalMarkRate,
          sum_blockProposalOutcomeRate H coefficient hazard qMinus
            residualRate current])
      state).map blockProposalOuterKind =
      (blockProposalKindPMF H qMinus residualRate hqMinus hresidualRate
        hproposal).map some := by
  rw [blockProposalMarkPMF_eq_map_some H coefficient hazard qMinus
    residualRate hqMinus hcoefficient hhazard hanti hlowerBound hresidual
    hproposal state]
  calc
    ((blockProposalOutcomePMF H coefficient hazard qMinus residualRate
        hqMinus hcoefficient hhazard hanti hlowerBound hresidual hproposal
        state).map some).map blockProposalOuterKind =
        ((blockProposalOutcomePMF H coefficient hazard qMinus residualRate
          hqMinus hcoefficient hhazard hanti hlowerBound hresidual hproposal
          state).map blockProposalKind).map some := by
            rw [PMF.map_comp, PMF.map_comp]
            rfl
    _ = _ := by
      rw [blockProposalOutcomePMF_map_kind H coefficient hazard qMinus
        residualRate hqMinus hresidualRate hcoefficient hhazard hanti
        hlowerBound hresidual hproposal state]

end

end Renewal.FinitePDMP
