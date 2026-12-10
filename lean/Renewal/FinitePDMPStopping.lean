import Renewal.FinitePDMPClock

/-!
# Stopping-index transition laws for finite PDMP skeletons

The deterministic-index Markov identity is summed over the countably many
atoms of an adapted natural-valued stopping index.  This is the complete
jump-index statement; transporting it to arbitrary real stopping times of the
interpolated process is a separate path-space theorem.
-/

open scoped ENNReal
open Set MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

variable {S : Type*} [MeasurableSpace S]

/-- The next-state law at an adapted natural-valued stopping index is the
countable sum of the transition-kernel laws on its stopping atoms. -/
theorem homogeneousTrajectoryMeasureFrom_stoppingIndex_next
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (τ : (ℕ → S) → ℕ)
    (A : (n : ℕ) → Set ((i : Finset.Iic n) → S))
    (hA : ∀ n, MeasurableSet (A n))
    (hτ : ∀ n, {path : ℕ → S | τ path = n} =
      {path : ℕ → S | Preorder.frestrictLe n path ∈ A n})
    (t : Set S) (ht : MeasurableSet t) :
    (homogeneousTrajectoryMeasureFrom K initial)
        {path : ℕ → S | path (τ path + 1) ∈ t} =
      ∑' n : ℕ, ∫⁻ path in {path : ℕ → S | τ path = n},
        K (path n) t ∂homogeneousTrajectoryMeasureFrom K initial := by
  let μ := homogeneousTrajectoryMeasureFrom K initial
  let E : ℕ → Set (ℕ → S) := fun n =>
    {path : ℕ → S | τ path = n} ∩ {path : ℕ → S | path (n + 1) ∈ t}
  have hatom (n : ℕ) : MeasurableSet {path : ℕ → S | τ path = n} := by
    rw [hτ n]
    exact (hA n).preimage (by fun_prop)
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (hatom n).inter (ht.preimage (measurable_pi_apply (n + 1)))
  have hdisjoint : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro path hi hj
    exact hij (hi.1.symm.trans hj.1)
  have hunion : {path : ℕ → S | path (τ path + 1) ∈ t} = ⋃ n, E n := by
    ext path
    constructor
    · intro hp
      exact Set.mem_iUnion.2 ⟨τ path, rfl, hp⟩
    · intro hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hp
      rcases hn with ⟨hnτ, hnt⟩
      change τ path = n at hnτ
      change path (n + 1) ∈ t at hnt
      simpa [hnτ] using hnt
  rw [hunion, measure_iUnion hdisjoint hE]
  apply tsum_congr
  intro n
  change μ (E n) = _
  exact homogeneousTrajectoryMeasureFrom_stoppingAtom_next
    K initial τ n (A n) (hA n) (hτ n) t ht

/-- Integral strong-Markov form of the stopped-index theorem: after an
adapted natural-valued stopping index, the next state is obtained by applying
the original transition kernel to the stopped state. -/
theorem homogeneousTrajectoryMeasureFrom_stoppingIndex_next_kernel
    (K : Kernel S S) [IsMarkovKernel K] (initial : Measure S)
    [IsProbabilityMeasure initial] (τ : (ℕ → S) → ℕ)
    (A : (n : ℕ) → Set ((i : Finset.Iic n) → S))
    (hA : ∀ n, MeasurableSet (A n))
    (hτ : ∀ n, {path : ℕ → S | τ path = n} =
      {path : ℕ → S | Preorder.frestrictLe n path ∈ A n})
    (t : Set S) (ht : MeasurableSet t) :
    (homogeneousTrajectoryMeasureFrom K initial)
        {path : ℕ → S | path (τ path + 1) ∈ t} =
      ∫⁻ path, K (path (τ path)) t
        ∂homogeneousTrajectoryMeasureFrom K initial := by
  let μ := homogeneousTrajectoryMeasureFrom K initial
  have hatom (n : ℕ) : MeasurableSet {path : ℕ → S | τ path = n} := by
    rw [hτ n]
    exact (hA n).preimage (by fun_prop)
  let g : ℕ → (ℕ → S) → ℝ≥0∞ := fun n path =>
    {p : ℕ → S | τ p = n}.indicator (fun p => K (p n) t) path
  have hg (n : ℕ) : Measurable (g n) := by
    exact ((Kernel.measurable_coe K ht).comp (measurable_pi_apply n)).indicator
      (hatom n)
  have hsum (path : ℕ → S) :
      (∑' n, g n path) = K (path (τ path)) t := by
    rw [tsum_eq_single (τ path)]
    · simp [g]
    · intro n hn
      simp [g, Ne.symm hn]
  rw [homogeneousTrajectoryMeasureFrom_stoppingIndex_next
    K initial τ A hA hτ t ht]
  calc
    (∑' n : ℕ, ∫⁻ path in {path : ℕ → S | τ path = n}, K (path n) t ∂μ) =
        ∑' n : ℕ, ∫⁻ path, g n path ∂μ := by
          apply tsum_congr
          intro n
          rw [lintegral_indicator (hatom n)]
    _ = ∫⁻ path, ∑' n, g n path ∂μ := by
          rw [lintegral_tsum (fun n => (hg n).aemeasurable)]
    _ = ∫⁻ path, K (path (τ path)) t ∂μ := by
          apply lintegral_congr
          exact hsum

end Renewal.FinitePDMP
