import Mathlib

/-!
# Elementary-symmetric collision bound

The proof is finite.  Its main combinatorial step double-counts a marked
element of a `(k+1)`-subset by deleting and reinserting that element.
-/

open scoped BigOperators

namespace Renewal.Collision

noncomputable def elementarySymmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ t, x i

private theorem marked_subset_double_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (k : ℕ) :
    ∑ t ∈ (Finset.univ : Finset ι).powersetCard k,
        (∏ i ∈ t, x i) * (∑ a ∈ (Finset.univ : Finset ι) \ t, x a) =
      (k + 1 : ℝ) * elementarySymmetric x (k + 1) := by
  classical
  let s : Finset ι := Finset.univ
  let d : Finset (Σ _ : Finset ι, ι) :=
    (s.powersetCard k).sigma fun t => s \ t
  let c : Finset (Σ _ : Finset ι, ι) :=
    (s.powersetCard (k + 1)).sigma fun u => u
  let forward : (Σ _ : Finset ι, ι) → (Σ _ : Finset ι, ι) :=
    fun z => ⟨insert z.2 z.1, z.2⟩
  let backward : (Σ _ : Finset ι, ι) → (Σ _ : Finset ι, ι) :=
    fun z => ⟨z.1.erase z.2, z.2⟩
  have hdc :
      ∑ z ∈ d, (∏ i ∈ z.1, x i) * x z.2 =
        ∑ z ∈ c, ∏ i ∈ z.1, x i := by
    apply Finset.sum_bij' (fun z _ => forward z) (fun z _ => backward z)
    · rintro ⟨t, a⟩ h
      simp only [d, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h
      simp only [forward, c, Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem h.2.2, h.1.2]
    · rintro ⟨u, a⟩ h
      simp only [c, Finset.mem_sigma, Finset.mem_powersetCard] at h
      simp only [backward, d, Finset.mem_sigma, Finset.mem_powersetCard,
        Finset.mem_sdiff]
      refine ⟨⟨(Finset.erase_subset a u).trans h.1.1, ?_⟩, ?_⟩
      · have hc := Finset.card_erase_add_one h.2
        omega
      · exact ⟨h.1.1 h.2, Finset.notMem_erase a u⟩
    · rintro ⟨t, a⟩ h
      simp only [d, Finset.mem_sigma, Finset.mem_sdiff] at h
      simp [forward, backward, h.2.2]
    · rintro ⟨u, a⟩ h
      simp only [c, Finset.mem_sigma] at h
      simp [forward, backward, h.2]
    · rintro ⟨t, a⟩ h
      simp only [d, Finset.mem_sigma, Finset.mem_sdiff] at h
      simp [forward, Finset.prod_insert, h.2.2, mul_comm]
  change (∑ t ∈ s.powersetCard k,
      (∏ i ∈ t, x i) * (∑ a ∈ s \ t, x a)) =
    (k + 1 : ℝ) * elementarySymmetric x (k + 1)
  calc
    _ = ∑ t ∈ s.powersetCard k, ∑ a ∈ s \ t, (∏ i ∈ t, x i) * x a := by
      simp_rw [Finset.mul_sum]
    _ = ∑ z ∈ d, (∏ i ∈ z.1, x i) * x z.2 := by
      exact Finset.sum_sigma' (s.powersetCard k) (fun t => s \ t)
        (fun t a => (∏ i ∈ t, x i) * x a)
    _ = ∑ z ∈ c, ∏ i ∈ z.1, x i := hdc
    _ = ∑ u ∈ s.powersetCard (k + 1), ∑ _a ∈ u, ∏ i ∈ u, x i := by
      exact Finset.sum_sigma (s.powersetCard (k + 1)) (fun u => u)
        (fun z => ∏ i ∈ z.1, x i)
    _ = (k + 1 : ℝ) * ∑ u ∈ s.powersetCard (k + 1), ∏ i ∈ u, x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.mem_powersetCard] at hu
        rw [hu.2]
        norm_num [mul_comm]
    _ = (k + 1 : ℝ) * elementarySymmetric x (k + 1) := rfl

noncomputable def distinctMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (k : ℕ) : ℝ :=
  k.factorial * elementarySymmetric x k

@[simp] theorem distinctMass_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) : distinctMass x 0 = 1 := by
  simp [distinctMass, elementarySymmetric]

private theorem distinctMass_succ_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (k : ℕ) (hsum : ∑ i, x i = 1) :
    distinctMass x (k + 1) = distinctMass x k -
      k.factorial *
        ∑ t ∈ (Finset.univ : Finset ι).powersetCard k,
          (∏ i ∈ t, x i) * (∑ i ∈ t, x i) := by
  classical
  have hout (t : Finset ι) (ht : t ⊆ (Finset.univ : Finset ι)) :
      ∑ a ∈ (Finset.univ : Finset ι) \ t, x a = 1 - ∑ a ∈ t, x a := by
    rw [Finset.sum_sdiff_eq_sub ht, hsum]
  have hdc := marked_subset_double_count x k
  simp_rw [hout _ (Finset.subset_univ _), mul_sub, mul_one] at hdc
  rw [Finset.sum_sub_distrib] at hdc
  symm at hdc
  change (k + 1 : ℝ) * elementarySymmetric x (k + 1) =
    elementarySymmetric x k -
      ∑ t ∈ (Finset.univ : Finset ι).powersetCard k,
        (∏ i ∈ t, x i) * ∑ a ∈ t, x a at hdc
  rw [distinctMass, distinctMass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  nlinarith

private theorem distinctMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℕ) : 0 ≤ distinctMass x k := by
  unfold distinctMass elementarySymmetric
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro t _
  exact Finset.prod_nonneg fun i _ => hx i

/-- The distinct-tuple mass is nonnegative for nonnegative weights. -/
theorem distinctMass_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    0 ≤ distinctMass x k :=
  distinctMass_nonneg x hx k

/-- If nonnegative finite weights sum to one and are bounded by `M`, then the
defect of `k! e_k` is at most `choose k 2 * M`.  Taking `M` to be the largest
weight gives the collision bound stated in the manuscript. -/
theorem elementary_symmetric_collision_bound {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → ℝ) (M : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hM : 0 ≤ M) (hxM : ∀ i, x i ≤ M)
    (hsum : ∑ i, x i = 1) (k : ℕ) :
    0 ≤ 1 - distinctMass x k ∧
      1 - distinctMass x k ≤ (Nat.choose k 2 : ℝ) * M := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
      let loss : ℝ := k.factorial *
        ∑ t ∈ (Finset.univ : Finset ι).powersetCard k,
          (∏ i ∈ t, x i) * (∑ i ∈ t, x i)
      have hrec : distinctMass x (k + 1) = distinctMass x k - loss := by
        simpa [loss] using distinctMass_succ_identity x k hsum
      have hprod (t : Finset ι) : 0 ≤ ∏ i ∈ t, x i := by
        exact Finset.prod_nonneg fun i _ => hx i
      have hsum_nonneg (t : Finset ι) : 0 ≤ ∑ i ∈ t, x i := by
        exact Finset.sum_nonneg fun i _ => hx i
      have hloss_nonneg : 0 ≤ loss := by
        unfold loss
        apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg
        intro t _
        exact mul_nonneg (hprod t) (hsum_nonneg t)
      have hsubset (t : Finset ι)
          (ht : t ∈ (Finset.univ : Finset ι).powersetCard k) :
          ∑ i ∈ t, x i ≤ (k : ℝ) * M := by
        calc
          ∑ i ∈ t, x i ≤ ∑ _i ∈ t, M :=
            Finset.sum_le_sum fun i _ => hxM i
          _ = (t.card : ℝ) * M := by simp
          _ = (k : ℝ) * M := by
            rw [(Finset.mem_powersetCard.mp ht).2]
      have hloss_mass : loss ≤ (k : ℝ) * M * distinctMass x k := by
        calc
          loss = (k.factorial : ℝ) *
              ∑ t ∈ (Finset.univ : Finset ι).powersetCard k,
                (∏ i ∈ t, x i) * ∑ i ∈ t, x i := rfl
          _ ≤ (k.factorial : ℝ) *
            ∑ t ∈ (Finset.univ : Finset ι).powersetCard k,
              (∏ i ∈ t, x i) * ((k : ℝ) * M) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply Finset.sum_le_sum
                intro t ht
                exact mul_le_mul_of_nonneg_left (hsubset t ht) (hprod t)
          _ = (k : ℝ) * M * distinctMass x k := by
                unfold distinctMass elementarySymmetric
                simp_rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro t _
                ring
      have hmass_nonneg := distinctMass_nonneg x hx k
      have hfactor_nonneg : 0 ≤ (k : ℝ) * M := mul_nonneg (by positivity) hM
      have hloss_le : loss ≤ (k : ℝ) * M := by
        have h := mul_le_mul_of_nonneg_left (sub_nonneg.mp ih.1) hfactor_nonneg
        exact hloss_mass.trans (by simpa using h)
      have hnext_nonneg := distinctMass_nonneg x hx (k + 1)
      constructor
      · rw [hrec]
        linarith
      · rw [hrec]
        have hchoose : (Nat.choose (k + 1) 2 : ℝ) =
            (Nat.choose k 2 : ℝ) + k := by
          rw [Nat.choose_succ_succ]
          simp [add_comm]
        rw [hchoose]
        nlinarith [ih.2]

end Renewal.Collision
