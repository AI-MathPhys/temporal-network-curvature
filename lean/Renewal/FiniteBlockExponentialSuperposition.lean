import Renewal.ExponentialRace
import Renewal.FiniteBlockProposalRecords

/-!
# Independent-clock realization of the finite block proposal law

The fixed block proposal categories are one positive-rate exponential clock
per baseline edge plus one positive-rate residual clock.  This module
instantiates the generic finite exponential-race theorem and identifies its
winner law exactly with the proposal PMF used by the finite PDMP.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Raw independent-clock rate of a coarse block proposal category. -/
def blockProposalKindRate
    {H : Hypergraph V} (qMinus residualRate : ℝ) :
    BlockProposalKind H → ℝ
  | .inl _ => qMinus
  | .inr _ => residualRate

omit [Fintype V] [DecidableEq V] in
theorem sum_blockProposalKindRate
    (H : Hypergraph V) (qMinus residualRate : ℝ) :
    ∑ kind : BlockProposalKind H,
        blockProposalKindRate qMinus residualRate kind =
      totalBlockProposalRate H qMinus residualRate := by
  simp [Fintype.sum_sum_type, blockProposalKindRate,
    totalBlockProposalRate, Finset.sum_const, nsmul_eq_mul]

/-- Canonical enumeration used only to instantiate the generic finite race;
all resulting probabilities are proved independent of this enumeration. -/
noncomputable def blockProposalKindEquivFin (H : Hypergraph V) :
    BlockProposalKind H ≃ Fin (H.card + 1) :=
  Fintype.equivFinOfCardEq (by
    simp [BlockProposalKind])

omit [Fintype V] [DecidableEq V] in
theorem blockProposalKindRate_pos
    {H : Hypergraph V} (qMinus residualRate : ℝ)
    (hqMinus : 0 < qMinus) (hresidualRate : 0 < residualRate) :
    ∀ kind : BlockProposalKind H,
      0 < blockProposalKindRate qMinus residualRate kind := by
  intro kind
  rcases kind with edge | residual <;>
    simp [blockProposalKindRate, hqMinus, hresidualRate]

omit [Fintype V] [DecidableEq V] in
theorem totalBlockProposalRate_pos_of_pos
    (H : Hypergraph V) (qMinus residualRate : ℝ)
    (hqMinus : 0 < qMinus) (hresidualRate : 0 < residualRate) :
    0 < totalBlockProposalRate H qMinus residualRate := by
  unfold totalBlockProposalRate
  have hcard : 0 ≤ (H.card : ℝ) := by positivity
  positivity

omit [DecidableEq V] in
/-- The categorical winner law of the independent baseline/residual
exponential clocks is exactly the fixed coarse proposal PMF. -/
theorem finiteClockWinnerMeasureEquiv_eq_blockProposalKindPMF
    (H : Hypergraph V) (qMinus residualRate : ℝ)
    [MeasurableSpace (BlockProposalKind H)]
    [MeasurableSingletonClass (BlockProposalKind H)]
    (hqMinus : 0 < qMinus) (hresidualRate : 0 < residualRate) :
    Renewal.ExponentialRace.finiteClockWinnerMeasureEquiv
        (blockProposalKindEquivFin H)
        (blockProposalKindRate qMinus residualRate) =
      (blockProposalKindPMF H qMinus residualRate hqMinus.le
        hresidualRate.le
        (totalBlockProposalRate_pos_of_pos H qMinus residualRate
          hqMinus hresidualRate)).toMeasure := by
  apply Measure.ext_of_singleton
  intro kind
  rw [Renewal.ExponentialRace.finiteClockWinnerMeasureEquiv_singleton
    (blockProposalKindEquivFin H)
    (blockProposalKindRate qMinus residualRate)
    (blockProposalKindRate_pos qMinus residualRate
      hqMinus hresidualRate) kind]
  rw [PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _)]
  rw [blockProposalKindPMF_apply]
  rw [sum_blockProposalKindRate]
  rcases kind with edge | residual <;>
    rfl

omit [DecidableEq V] in
/-- One independent exponential clock per baseline edge and one independent
residual clock superpose to the exact `(proposal gap, coarse category)` law
used by the finite block construction. -/
theorem blockProposal_independentClocks_oneStep_law
    (H : Hypergraph V) (qMinus residualRate : ℝ)
    [MeasurableSpace (BlockProposalKind H)]
    [MeasurableSingletonClass (BlockProposalKind H)]
    (hqMinus : 0 < qMinus) (hresidualRate : 0 < residualRate) :
    (Measure.pi (fun kind : BlockProposalKind H =>
      expMeasure (blockProposalKindRate qMinus residualRate kind))).map
        (Renewal.ExponentialRace.finiteClockOutcomeEquiv
          (blockProposalKindEquivFin H)) =
      (expMeasure
        (totalBlockProposalRate H qMinus residualRate)).prod
        (blockProposalKindPMF H qMinus residualRate hqMinus.le
          hresidualRate.le
          (totalBlockProposalRate_pos_of_pos H qMinus residualRate
            hqMinus hresidualRate)).toMeasure := by
  rw [Renewal.ExponentialRace.pi_expMeasure_map_finiteClockOutcomeEquiv
    (blockProposalKindEquivFin H)
    (blockProposalKindRate qMinus residualRate)
    (blockProposalKindRate_pos qMinus residualRate
      hqMinus hresidualRate)]
  rw [sum_blockProposalKindRate,
    finiteClockWinnerMeasureEquiv_eq_blockProposalKindPMF
      H qMinus residualRate hqMinus hresidualRate]

omit [DecidableEq V] in
/-- Restarting all category-clock families independently gives the exact iid
infinite sequence of finite-block proposal gaps and categories. -/
theorem blockProposal_independentClocks_restart_law
    (H : Hypergraph V) (qMinus residualRate : ℝ)
    [MeasurableSpace (BlockProposalKind H)]
    [MeasurableSingletonClass (BlockProposalKind H)]
    (hqMinus : 0 < qMinus) (hresidualRate : 0 < residualRate) :
    (Measure.infinitePi (fun _ : ℕ =>
      Measure.pi (fun kind : BlockProposalKind H =>
        expMeasure
          (blockProposalKindRate qMinus residualRate kind)))).map
        (fun clockVectors k =>
          Renewal.ExponentialRace.finiteClockOutcomeEquiv
            (blockProposalKindEquivFin H) (clockVectors k)) =
      Measure.infinitePi (fun _ : ℕ =>
        (expMeasure
          (totalBlockProposalRate H qMinus residualRate)).prod
          (blockProposalKindPMF H qMinus residualRate hqMinus.le
            hresidualRate.le
            (totalBlockProposalRate_pos_of_pos H qMinus residualRate
              hqMinus hresidualRate)).toMeasure) := by
  rw [Renewal.ExponentialRace.infinitePi_pi_expMeasure_map_finiteClockOutcomeEquiv
    (blockProposalKindEquivFin H)
    (blockProposalKindRate qMinus residualRate)
    (blockProposalKindRate_pos qMinus residualRate
      hqMinus hresidualRate)]
  congr 1
  funext k
  rw [sum_blockProposalKindRate,
    finiteClockWinnerMeasureEquiv_eq_blockProposalKindPMF
      H qMinus residualRate hqMinus hresidualRate]

end

end Renewal.FinitePDMP
