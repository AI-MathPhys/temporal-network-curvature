import Curvature.MathlibExt.DiscreteCalculus

/-! # Normalized capacity responses and their second differences -/
namespace Curvature

/-- Admissible concave response kernel class: `Ψ(0) = 0`, `Ψ(1) > 0`, nonnegative, and
discrete-concave (`Δ²Ψ(u) ≤ 0` for all `u`). -/
def IsConcaveResponse (Ψ : ℕ → ℝ) : Prop :=
  Ψ 0 = 0 ∧ 0 < Ψ 1 ∧ (∀ c, 0 ≤ Ψ c) ∧ (∀ u, secondDiff Ψ u ≤ 0)

/-- Finite-capacity clipping kernel `Ψ_K(c) = min(c, K)` for `K ≥ 1`. -/
def capacityKernel (K : ℕ) (c : ℕ) : ℝ :=
  ((min c K : ℕ) : ℝ)

lemma capacityKernel_zero (K : ℕ) : capacityKernel K 0 = 0 := by
  simp [capacityKernel]

lemma capacityKernel_one {K : ℕ} (hK : 1 ≤ K) : capacityKernel K 1 = 1 := by
  simp [capacityKernel, Nat.min_eq_left hK]

lemma capacityKernel_nonneg (K c : ℕ) : 0 ≤ capacityKernel K c := by
  unfold capacityKernel; exact Nat.cast_nonneg _

/-- Exact discrete curvature of the capacity-clipping kernel:
`Δ²Ψ_K(m) = -1` if `m + 1 = K`, and `0` otherwise. -/
theorem capacityKernel_secondDiff {K : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    secondDiff (capacityKernel K) m = if m + 1 = K then -1 else 0 := by
  rw [secondDiff_eq]
  unfold capacityKernel
  by_cases h1 : m + 1 = K
  · subst h1
    have h0 : min m (m + 1) = m := Nat.min_eq_left (Nat.le_succ m)
    have h2 : min (m + 2) (m + 1) = m + 1 := Nat.min_eq_right (Nat.le_succ (m + 1))
    simp only [h0, h2, min_self, ite_true]
    push_cast; ring
  · simp only [h1, ite_false]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have ha : m ≤ K := by omega
      have hb : m + 1 ≤ K := by omega
      have hc : m + 2 ≤ K := by omega
      simp only [Nat.min_eq_left ha, Nat.min_eq_left hb, Nat.min_eq_left hc]
      push_cast; ring
    · have ha : K ≤ m := by omega
      have hb : K ≤ m + 1 := by omega
      have hc : K ≤ m + 2 := by omega
      simp only [Nat.min_eq_right ha, Nat.min_eq_right hb, Nat.min_eq_right hc]
      ring

lemma capacityKernel_isConcave {K : ℕ} (hK : 1 ≤ K) : IsConcaveResponse (capacityKernel K) := by
  refine ⟨capacityKernel_zero K, ?_, capacityKernel_nonneg K, ?_⟩
  · rw [capacityKernel_one hK]; norm_num
  · intro u
    rw [capacityKernel_secondDiff hK u]
    split_ifs <;> norm_num

/-- A capacity probes one coordinate of any spectrum or difference of spectra. -/
theorem capacity_series (d : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑' m : ℕ, secondDiff (capacityKernel k) m * d (m + 1) = -d k := by
  rw [tsum_eq_single (k-1)]
  · rw [Nat.sub_add_cancel hk, capacityKernel_secondDiff hk, if_pos (Nat.sub_add_cancel hk),
        neg_one_mul]
  · intro m hm
    rw [capacityKernel_secondDiff hk, if_neg (show m+1 ≠ k by omega), zero_mul]

end Curvature
