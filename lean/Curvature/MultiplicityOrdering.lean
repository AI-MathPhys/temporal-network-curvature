import Curvature.MultiplicitySpectrum

/-!
# Necessary-and-Sufficient Multiplicity Ordering (Theorem `thm:ordering` & Crossing Corollary)

This module proves that first-order stochastic dominance of pooled interaction ranks
`L_X(m) ≥ L_Y(m)` for all `m ≥ 1` is BOTH necessary and sufficient for `e_Ψ^X ≤ e_Ψ^Y`
simultaneously across all nonnegative concave response kernels with `Ψ(0) = 0, Ψ(1) > 0`,
and derives the exact crossing-spectra corollary and equal-spectra invariance.
-/

namespace Curvature

open scoped BigOperators
open FiniteContactEnsemble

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

/-- Equation (`eq:supp_capacity`): for every integer capacity `K ≥ 1`,
`e_{Ψ_K}^E = 1 - L_E(K)`. -/
theorem capacity_clipping_efficiency
    {ι : Type*} [Fintype ι] (E : FiniteContactEnsemble ι) {K : ℕ} (hK : 1 ≤ K) :
    E.responsePerContact (capacityKernel K) = 1 - E.rankTail K := by
  rw [E.multiplicity_spectrum_representation (capacityKernel K) (capacityKernel_zero K)]
  rw [capacityKernel_one hK]
  have hsum : ∑' m : ℕ, secondDiff (capacityKernel K) m * E.rankTail (m + 1) = -E.rankTail K := by
    have hrew : ∀ m : ℕ, secondDiff (capacityKernel K) m * E.rankTail (m + 1) =
        if m = K - 1 then -E.rankTail K else 0 := by
      intro m
      rw [capacityKernel_secondDiff hK m]
      by_cases hm : m = K - 1
      · have hmk : m + 1 = K := by omega
        rw [hmk]
        simp [hm]
      · have hmk : m + 1 ≠ K := by omega
        simp [hm, hmk]
    simp_rw [hrew]
    rw [tsum_ite_eq]
  rw [hsum]
  ring

/-- **Theorem (`thm:ordering` — Necessary-and-sufficient multiplicity ordering).**
First-order stochastic dominance `L_X(m) ≥ L_Y(m)` for all `m ≥ 1` holds if and only if
`e_Ψ^X ≤ e_Ψ^Y` for every admissible nonnegative concave response kernel `Ψ`. -/
theorem multiplicity_ordering_iff
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : FiniteContactEnsemble ι₁) (Y : FiniteContactEnsemble ι₂) :
    (∀ m : ℕ, 1 ≤ m → Y.rankTail m ≤ X.rankTail m) ↔
      (∀ Ψ : ℕ → ℝ, IsConcaveResponse Ψ → X.responsePerContact Ψ ≤ Y.responsePerContact Ψ) := by
  constructor
  · intro hdom Ψ ⟨h0, _, _, hconc⟩
    have hdiff := multiplicity_spectrum_difference X Y Ψ h0
    have hle : ∑' m : ℕ, secondDiff Ψ m * (X.rankTail (m + 1) - Y.rankTail (m + 1)) ≤ 0 := by
      have hterm : ∀ m : ℕ, secondDiff Ψ m * (X.rankTail (m + 1) - Y.rankTail (m + 1)) ≤ 0 := by
        intro m
        have h1 : secondDiff Ψ m ≤ 0 := hconc m
        have h2 : 0 ≤ X.rankTail (m + 1) - Y.rankTail (m + 1) :=
          sub_nonneg.mpr (hdom (m + 1) (Nat.succ_pos m))
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2
      have hsupp : Summable (fun m : ℕ => secondDiff Ψ m * (X.rankTail (m + 1) - Y.rankTail (m + 1))) := by
        apply summable_of_ne_finset_zero (s := Finset.range (max X.maxCount Y.maxCount))
        intro m hm
        have hge : max X.maxCount Y.maxCount ≤ m := Nat.not_lt.mp (by simpa [Finset.mem_range] using hm)
        rw [X.rankTail_eq_zero_of_ge_maxCount (le_trans (le_max_left _ _) (Nat.le_succ_of_le hge)),
            Y.rankTail_eq_zero_of_ge_maxCount (le_trans (le_max_right _ _) (Nat.le_succ_of_le hge))]
        ring
      exact tsum_nonpos hterm
    linarith
  · intro hall m hm
    have hcap := hall (capacityKernel m) (capacityKernel_isConcave hm)
    rw [capacity_clipping_efficiency X hm, capacity_clipping_efficiency Y hm] at hcap
    linarith

/-- Normalized-efficiency form of Theorem `thm:ordering` for any common positive `p_ref`. -/
theorem multiplicity_ordering_efficiency_iff
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : FiniteContactEnsemble ι₁) (Y : FiniteContactEnsemble ι₂) :
    (∀ m : ℕ, 1 ≤ m → Y.rankTail m ≤ X.rankTail m) ↔
      (∀ Ψ : ℕ → ℝ, IsConcaveResponse Ψ → ∀ p_ref : ℝ, 0 < p_ref →
        X.efficiency Ψ p_ref ≤ Y.efficiency Ψ p_ref) := by
  rw [multiplicity_ordering_iff X Y]
  constructor
  · intro h Ψ hΨ p_ref hp
    exact div_le_div_of_nonneg_right (h Ψ hΨ) (le_of_lt hp)
  · intro h Ψ hΨ
    have h1 := h Ψ hΨ 1 one_pos
    simpa [efficiency] using h1

/-- **Corollary (Crossing spectra).**
If `L_X(K₁) > L_Y(K₁)` and `L_X(K₂) < L_Y(K₂)` for two positive capacities `K₁, K₂ ≥ 1`,
then the two admissible concave kernels `Ψ_{K₁}` and `Ψ_{K₂}` produce opposite strict
efficiency orderings. -/
theorem crossing_spectra_opposite_orderings
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : FiniteContactEnsemble ι₁) (Y : FiniteContactEnsemble ι₂)
    {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (h1 : Y.rankTail K₁ < X.rankTail K₁) (h2 : X.rankTail K₂ < Y.rankTail K₂) :
    IsConcaveResponse (capacityKernel K₁) ∧
    IsConcaveResponse (capacityKernel K₂) ∧
    X.responsePerContact (capacityKernel K₁) < Y.responsePerContact (capacityKernel K₁) ∧
    Y.responsePerContact (capacityKernel K₂) < X.responsePerContact (capacityKernel K₂) := by
  refine ⟨capacityKernel_isConcave hK₁, capacityKernel_isConcave hK₂, ?_, ?_⟩
  · rw [capacity_clipping_efficiency X hK₁, capacity_clipping_efficiency Y hK₁]; linarith
  · rw [capacity_clipping_efficiency X hK₂, capacity_clipping_efficiency Y hK₂]; linarith

/-- Equal rank-tail spectra imply identical local response per contact for every kernel
with `Ψ(0) = 0`, even when total contact volumes differ. -/
theorem equal_spectra_equal_response
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : FiniteContactEnsemble ι₁) (Y : FiniteContactEnsemble ι₂)
    (heq : ∀ m : ℕ, 1 ≤ m → X.rankTail m = Y.rankTail m)
    (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) :
    X.responsePerContact Ψ = Y.responsePerContact Ψ := by
  have hdiff := multiplicity_spectrum_difference X Y Ψ h0
  have hzero : ∑' m : ℕ, secondDiff Ψ m * (X.rankTail (m + 1) - Y.rankTail (m + 1)) = 0 := by
    have hpt : ∀ m : ℕ, secondDiff Ψ m * (X.rankTail (m + 1) - Y.rankTail (m + 1)) = 0 := fun m => by
      rw [heq (m + 1) (Nat.succ_pos m), sub_self, mul_zero]
    simp [hpt]
  linarith

end Curvature
