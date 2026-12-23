import Curvature.Response.Comparison

/-! # Maximizing regret over a shared concave response (H.1) -/
namespace Curvature
open Finset FiniteContactEnsemble
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A cutoff is valid when it covers the data or the response is flat beyond it. -/
def FlatAfter (Ψ : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ n, M ≤ n → Ψ n = Ψ M

private theorem capacity_advantage_le
    (X : FiniteContactEnsemble ι) (Y : FiniteContactEnsemble κ)
    (M : ℕ) (hM : 1 ≤ M) (Ψ : ℕ → ℝ) (hc : IsConcaveResponse Ψ) (h1 : Ψ 1 = 1)
    (hcut : (X.maxCount ≤ M ∧ Y.maxCount ≤ M) ∨ FlatAfter Ψ M)
    (r : ℝ) (bound : ∀ k, 1 ≤ k → k ≤ M →
      X.responsePerContact (capacityKernel k) - Y.responsePerContact (capacityKernel k) ≤ r) :
    X.responsePerContact Ψ - Y.responsePerContact Ψ ≤ r := by
  have tail : ∀ m : ℕ, M ≤ m →
      secondDiff Ψ m * (X.rankTail (m+1) - Y.rankTail (m+1)) = 0 := by
    intro m hm
    rcases hcut with h | h
    · rw [X.rankTail_eq_zero_of_ge_maxCount (by omega),
          Y.rankTail_eq_zero_of_ge_maxCount (by omega), sub_self, mul_zero]
    · rw [secondDiff_eq, h (m+2) (by omega), h (m+1) (by omega), h m hm]
      ring
  rw [multiplicity_spectrum_difference _ _ _ hc.1,
      tsum_eq_sum (s := range M) (fun m hm => tail m (by simpa using hm))]
  calc
    _ ≤ ∑ m ∈ range M, |secondDiff Ψ m| * r := by
      refine sum_le_sum fun m hm => ?_
      have h := bound (m+1) (Nat.succ_pos _) (mem_range.mp hm)
      rw [capacity_clipping_efficiency _ (Nat.succ_pos _),
          capacity_clipping_efficiency _ (Nat.succ_pos _)] at h
      rw [abs_of_nonpos (hc.2.2.2 m)]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (hc.2.2.2 m)
        (show 0 ≤ X.rankTail (m+1) - Y.rankTail (m+1) + r by linarith)]
    _ ≤ r := by
      rw [← sum_mul]
      rcases hcut with h | h
      · have hr := bound M hM le_rfl
        rw [capacity_clipping_efficiency _ hM, capacity_clipping_efficiency _ hM,
            X.rankTail_eq_zero_of_ge_maxCount h.1, Y.rankTail_eq_zero_of_ge_maxCount h.2] at hr
        obtain ⟨hs, ht⟩ := nonneg_concave_second_diff_summable Ψ hc.1 hc.2.2.1 hc.2.2.2
        have hsum := hs.sum_le_tsum (range M) (fun _ _ => abs_nonneg _)
        have hle := hsum.trans (ht.trans h1.le)
        exact (mul_le_mul_of_nonneg_right hle (show 0 ≤ r by linarith)).trans (one_mul r).le
      · have he := fwdDiff_eq_sum_secondDiff Ψ hc.1 M
        rw [fwdDiff, h (M+1) (by omega), h1] at he
        simp_rw [abs_of_nonpos (hc.2.2.2 _)]
        rw [sum_neg_distrib, show -(∑ m ∈ range M, secondDiff Ψ m) = 1 by linarith, one_mul]

/-- H.1. The same capacity and competitor attain the worst-case upper bound
against every admissible shared response. Use the largest count as M, or take
the saturation cutoff when smaller. Competitors include the chosen schedule. -/
theorem capacity_regret_attained {A : Type*} [Fintype A]
    (E : A → FiniteContactEnsemble ι) (cost : A → ℝ) (a : A) (M : ℕ) (hM : 1 ≤ M) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ∧ ∃ b : A,
      IsConcaveResponse (capacityKernel k) ∧ capacityKernel k 1 = 1 ∧
      FlatAfter (capacityKernel k) M ∧
      ∀ Ψ, IsConcaveResponse Ψ → Ψ 1 = 1 →
        ((∀ i, (E i).maxCount ≤ M) ∨ FlatAfter Ψ M) → ∀ i,
        ((E i).responsePerContact Ψ - cost i) - ((E a).responsePerContact Ψ - cost a) ≤
        ((E b).responsePerContact (capacityKernel k) - cost b) -
        ((E a).responsePerContact (capacityKernel k) - cost a) := by
  classical
  let score := fun p : ℕ × A =>
    ((E p.2).responsePerContact (capacityKernel p.1) - cost p.2) -
    ((E a).responsePerContact (capacityKernel p.1) - cost a)
  obtain ⟨⟨k,b⟩, hp, hb⟩ := exists_max_image ((Icc 1 M) ×ˢ (univ : Finset A)) score
    ⟨(1,a), by simp [hM]⟩
  obtain ⟨hk, hkM⟩ := mem_Icc.mp (mem_product.mp hp).1
  refine ⟨k, hk, hkM, b, capacityKernel_isConcave hk, capacityKernel_one hk, ?_, ?_⟩
  · intro n hn
    simp only [capacityKernel, min_eq_right (hkM.trans hn), min_eq_right hkM]
  · intro Ψ hc h1 cut i
    have valid : ((E i).maxCount ≤ M ∧ (E a).maxCount ≤ M) ∨ FlatAfter Ψ M :=
      cut.imp_left (fun h => ⟨h i, h a⟩)
    have hh := capacity_advantage_le (E i) (E a) M hM Ψ hc h1 valid
      (score (k,b) + cost i - cost a) (by
        intro l hl hlM
        have hu := hb (l,i) (by simp [hl, hlM])
        dsimp [score] at hu ⊢
        linarith)
    dsimp [score] at hh
    linarith

end Curvature
