import Renewal.FinitePDMPFuture

/-! # History-dependent stopped transition laws

The stopped-index theorem is strengthened from a fixed next-state set to a
measurable event depending on the complete stopped history.  This is the form
needed for physical waiting-time survival events whose threshold is measured
from the random stopped timestamp.
-/

open scoped ENNReal
open Set MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

variable {S : Type*} [MeasurableSpace S]

/-- At an adapted natural-valued stopping index, a measurable
history-dependent event of the next state disintegrates against the original
one-step kernel on every stopping atom. -/
theorem homogeneousTrajectoryMeasureFrom_stoppingIndex_historyDependent_next
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial]
    (stop : (ℕ → S) → ℕ)
    (historyEvent : (n : ℕ) → Set ((i : Finset.Iic n) → S))
    (hhistory : ∀ n, MeasurableSet (historyEvent n))
    (hstop : ∀ n,
      {path : ℕ → S | stop path = n} =
        {path : ℕ → S |
          Preorder.frestrictLe n path ∈ historyEvent n})
    (target : (n : ℕ) → Set (((i : Finset.Iic n) → S) × S))
    (htarget : ∀ n, MeasurableSet (target n)) :
    let μ := homogeneousTrajectoryMeasureFrom K initial
    μ {path | (Preorder.frestrictLe (stop path) path,
          path (stop path + 1)) ∈ target (stop path)} =
      ∑' n : ℕ, ∫⁻ history in historyEvent n,
        K (history ⟨n, by simp⟩) (Prod.mk history ⁻¹' target n)
        ∂(μ.map (Preorder.frestrictLe n)) := by
  dsimp only
  let μ := homogeneousTrajectoryMeasureFrom K initial
  let stoppedTarget : Set (ℕ → S) :=
    {path | (Preorder.frestrictLe (stop path) path,
      path (stop path + 1)) ∈ target (stop path)}
  let atom : ℕ → Set (ℕ → S) := fun n =>
    {path | stop path = n} ∩
      {path | (Preorder.frestrictLe n path, path (n + 1)) ∈ target n}
  have hatomMeasurable (n : ℕ) : MeasurableSet (atom n) := by
    have hstopMeasurable : MeasurableSet {path : ℕ → S | stop path = n} := by
      rw [hstop n]
      exact (hhistory n).preimage (Preorder.measurable_frestrictLe n)
    exact hstopMeasurable.inter <|
      (htarget n).preimage <|
        (Preorder.measurable_frestrictLe n).prodMk
          (measurable_pi_apply (n + 1))
  have hatomDisjoint : Pairwise (fun i j => Disjoint (atom i) (atom j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro path hi hj
    exact hij (hi.1.symm.trans hj.1)
  have hunion : stoppedTarget = ⋃ n, atom n := by
    ext path
    constructor
    · intro hpath
      exact Set.mem_iUnion.2 ⟨stop path, rfl, hpath⟩
    · intro hpath
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hpath
      change stop path = n ∧
        (Preorder.frestrictLe n path, path (n + 1)) ∈ target n at hn
      change (Preorder.frestrictLe (stop path) path,
        path (stop path + 1)) ∈ target (stop path)
      rw [hn.1]
      exact hn.2
  change μ stoppedTarget = _
  rw [hunion, measure_iUnion hatomDisjoint hatomMeasurable]
  apply tsum_congr
  intro n
  let combined : Set (((i : Finset.Iic n) → S) × S) :=
    {pair | pair.1 ∈ historyEvent n ∧ pair ∈ target n}
  have hcombined : MeasurableSet combined :=
    ((hhistory n).preimage measurable_fst).inter (htarget n)
  have hatomCombined : atom n =
      {path : ℕ → S |
        (Preorder.frestrictLe n path, path (n + 1)) ∈ combined} := by
    change ({path : ℕ → S | stop path = n} ∩
      {path | (Preorder.frestrictLe n path, path (n + 1)) ∈ target n}) = _
    rw [show {path : ℕ → S | stop path = n} =
        {path : ℕ → S |
          Preorder.frestrictLe n path ∈ historyEvent n} from hstop n]
    ext path
    simp [combined]
  rw [hatomCombined]
  rw [homogeneousTrajectoryMeasureFrom_historyDependent_next
    K initial n combined hcombined]
  rw [← lintegral_indicator (hhistory n)]
  apply lintegral_congr
  intro history
  by_cases hmem : history ∈ historyEvent n
  · rw [Set.indicator_of_mem hmem]
    congr 1
    ext next
    simp [combined, hmem]
  · rw [Set.indicator_of_notMem hmem]
    have hfiber : Prod.mk history ⁻¹' combined = ∅ := by
      ext next
      simp [combined, hmem]
    rw [hfiber]
    simp

end Renewal.FinitePDMP
