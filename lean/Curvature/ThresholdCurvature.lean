import Curvature.MultiplicityOrdering

/-!
# General Hit-Threshold Curvature & Phase Boundary (Proposition `prop:rhit`)

This module formalizes:
* The general `r`-hit Binomial activation kernel `Ψ_r(c; p) = P(Bin(c, p) ≥ r)`.
* Single-hit (`r = 1`) closed form `Ψ_1(c; p) = 1 - (1 - p)^c`, strict concavity
  `Δ²Ψ_1(c; p) = -p^2 (1 - p)^c < 0`, and exact linear-contact inflation bound
  `G_1^linear / G_{Ψ_1} = 1 / η_{Ψ_1} ≥ 1` (`eq:supp_inflation`).
* Exact marginal response `ΔΨ_r(c; p) = p * P(Bin(c, p) = r - 1)` (`eq:supp_rhit_d1`).
* **Proposition (`prop:rhit`)**: for `r ≥ 2` and `0 < p < 1`,
  `Δ²Ψ_r(c; p) = p^2 [P(Bin(c, p) = r - 2) - P(Bin(c, p) = r - 1)]`,
  vanishing on `c < r - 2`, and on `c ≥ r - 2` strictly positive iff `p(c + 1) < r - 1`,
  zero iff `p(c + 1) = r - 1`, and strictly negative iff `p(c + 1) > r - 1`.
* The six-contact canonical reversal example (`3.00 → 1.75` vs. `0.00 → 1.00` at `p = 1/2`).
-/

namespace Curvature

open scoped BigOperators
open Finset

/-- Binomial probability mass `P(Bin(c, p) = k) = C(c, k) p^k (1 - p)^(c - k)`. -/
def binomPMF (p : ℝ) (c k : ℕ) : ℝ :=
  (Nat.choose c k : ℝ) * p ^ k * (1 - p) ^ (c - k)

lemma binomPMF_eq_zero_of_gt (p : ℝ) {c k : ℕ} (h : c < k) : binomPMF p c k = 0 := by
  simp [binomPMF, Nat.choose_eq_zero_of_lt h]

lemma binomPMF_zero_right (p : ℝ) (c : ℕ) : binomPMF p c 0 = (1 - p) ^ c := by
  simp [binomPMF]

lemma binomPMF_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c k : ℕ} (h : k ≤ c) :
    0 < binomPMF p c k := by
  unfold binomPMF
  have hc : (0 : ℝ) < (Nat.choose c k : ℝ) := by exact_mod_cast Nat.choose_pos h
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  positivity

/-- Pascal recurrence for the Binomial PMF:
`b(c + 1, k + 1) = (1 - p) * b(c, k + 1) + p * b(c, k)`. -/
theorem binomPMF_succ_succ (p : ℝ) (c k : ℕ) :
    binomPMF p (c + 1) (k + 1) =
      (1 - p) * binomPMF p c (k + 1) + p * binomPMF p c k := by
  unfold binomPMF
  by_cases hck : k + 1 ≤ c
  · have hsub1 : c + 1 - (k + 1) = c - k := by omega
    have hsub2 : c - k = (c - (k + 1)) + 1 := by omega
    rw [Nat.choose_succ_succ, Nat.cast_add, hsub1]
    rw [hsub2, pow_succ (1 - p), pow_succ p]
    ring
  · have hgt : c < k + 1 := Nat.not_le.mp hck
    by_cases heq : c = k
    · subst heq
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self c), Nat.cast_zero, zero_mul, mul_zero,
        zero_add, pow_succ]
      ring
    · have hgt0 : c < k := by omega
      have hgt1 : c + 1 < k + 1 := by omega
      simp [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt hgt0,
            Nat.choose_eq_zero_of_lt hgt1]

/-- Sum of Binomial probabilities equals `1`: `∑ k ∈ range (c + 1), b(c, k) = 1`. -/
theorem sum_binomPMF (p : ℝ) (c : ℕ) :
    ∑ k ∈ Finset.range (c + 1), binomPMF p c k = 1 := by
  have h := add_pow p (1 - p) c
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  unfold binomPMF
  ring

/-- `r`-hit Binomial activation kernel `Ψ_r(c; p) = P(Bin(c, p) ≥ r) = ∑_{k=r}^{c} b(c, k)`. -/
def rhitKernel (r : ℕ) (p : ℝ) (c : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico r (c + 1), binomPMF p c k

lemma rhitKernel_zero {r : ℕ} (hr : 1 ≤ r) (p : ℝ) : rhitKernel r p 0 = 0 := by
  unfold rhitKernel
  have hempty : Finset.Ico r 1 = ∅ := Finset.Ico_eq_empty (by omega)
  rw [hempty, Finset.sum_empty]

lemma rhitKernel_eq_one_sub_sum (r : ℕ) (p : ℝ) (c : ℕ) :
    rhitKernel r p c = 1 - ∑ k ∈ Finset.range (min r (c + 1)), binomPMF p c k := by
  unfold rhitKernel
  have hsplit :
      (∑ k ∈ Finset.range (min r (c + 1)), binomPMF p c k) +
        (∑ k ∈ Finset.Ico r (c + 1), binomPMF p c k) =
      ∑ k ∈ Finset.range (c + 1), binomPMF p c k := by
    by_cases hrc : r ≤ c + 1
    · rw [Nat.min_eq_left hrc]
      exact Finset.sum_range_add_sum_Ico _ hrc
    · have hgt : c + 1 ≤ r := Nat.le_of_not_ge hrc
      rw [Nat.min_eq_right hgt, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
  linarith [sum_binomPMF p c]

/-- Single-hit kernel closed form: `Ψ_1(c; p) = 1 - (1 - p)^c`. -/
theorem single_hit_closed_form (p : ℝ) (c : ℕ) :
    rhitKernel 1 p c = 1 - (1 - p) ^ c := by
  rw [rhitKernel_eq_one_sub_sum]
  have hmin : min 1 (c + 1) = 1 := Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le c))
  rw [hmin, Finset.sum_range_one, binomPMF_zero_right]

lemma single_hit_first_diff (p : ℝ) (c : ℕ) :
    fwdDiff (rhitKernel 1 p) c = p * (1 - p) ^ c := by
  simp only [fwdDiff, single_hit_closed_form, pow_succ]
  ring

/-- **Proposition (`prop:rhit`, `r = 1` case)**: `Δ²Ψ_1(c; p) = -p^2 (1 - p)^c < 0`. -/
theorem single_hit_curvature (p : ℝ) (c : ℕ) :
    secondDiff (rhitKernel 1 p) c = -(p ^ 2) * (1 - p) ^ c := by
  simp only [secondDiff, single_hit_first_diff, pow_succ]
  ring

theorem single_hit_curvature_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : ℕ) :
    secondDiff (rhitKernel 1 p) c < 0 := by
  rw [single_hit_curvature]
  have h1 : 0 < p ^ 2 := sq_pos_of_pos hp0
  have h2 : 0 < (1 - p) ^ c := pow_pos (sub_pos.mpr hp1) c
  nlinarith

/-- Single-hit kernel is in the admissible concave response class for `0 < p < 1`. -/
theorem single_hit_isConcave {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsConcaveResponse (rhitKernel 1 p) := by
  refine ⟨rhitKernel_zero le_rfl p, ?_, ?_, fun u => le_of_lt (single_hit_curvature_neg hp0 hp1 u)⟩
  · rw [single_hit_closed_form]; simp [hp0]
  · intro c
    rw [single_hit_closed_form]
    have hle : (1 - p) ^ c ≤ 1 := pow_le_one₀ (le_of_lt (sub_pos.mpr hp1)) (by linarith)
    linarith

/-- Equation (`eq:supp_inflation`): for single-hit spreading with `p_ref = p`,
normalized efficiency satisfies `0 < η_{Ψ_1} ≤ 1` and linear-contact inflation
`G_1^linear / G_{Ψ_1} = 1 / η_{Ψ_1} ≥ 1`. -/
theorem single_hit_efficiency_bounds
    {ι : Type*} [Fintype ι] (E : FiniteContactEnsemble ι) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < E.efficiency (rhitKernel 1 p) p ∧ E.efficiency (rhitKernel 1 p) p ≤ 1 ∧
      1 ≤ 1 / E.efficiency (rhitKernel 1 p) p := by
  have hspec := E.multiplicity_spectrum_representation (rhitKernel 1 p) (rhitKernel_zero le_rfl p)
  have h1 : rhitKernel 1 p 1 = p := by rw [single_hit_closed_form]; ring
  have hle_p : E.responsePerContact (rhitKernel 1 p) ≤ p := by
    rw [hspec, h1]
    have hnonpos : ∑' m : ℕ, secondDiff (rhitKernel 1 p) m * E.rankTail (m + 1) ≤ 0 :=
      tsum_nonpos fun m =>
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (single_hit_curvature_neg hp0 hp1 m))
          (E.rankTail_nonneg (m + 1))
    linarith
  have hpos_resp : 0 < E.responsePerContact (rhitKernel 1 p) := by
    unfold FiniteContactEnsemble.responsePerContact
    apply div_pos _ E.totalVolume_pos
    -- At least one term has weight * count > 0, so weight > 0 and count ≥ 1
    have hex : ∃ j : ι, 0 < E.weight j * (E.count j : ℝ) := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ j : ι, E.weight j * (E.count j : ℝ) ≤ 0 := Finset.sum_nonpos fun j _ => hall j
      linarith [E.totalVolume_pos]
    obtain ⟨j₀, hj₀⟩ := hex
    have hw₀ : 0 < E.weight j₀ := by
      by_contra hw
      push Not at hw
      have hw_eq : E.weight j₀ = 0 := le_antisymm hw (E.weight_nonneg j₀)
      simp [hw_eq] at hj₀
    have hc₀ : 1 ≤ E.count j₀ := by
      by_contra hc
      have hc0 : E.count j₀ = 0 := by omega
      simp [hc0] at hj₀
    have hψ_pos : 0 < rhitKernel 1 p (E.count j₀) := by
      rw [single_hit_closed_form]
      have hlt1 : (1 - p) ^ E.count j₀ < 1 :=
        pow_lt_one₀ (le_of_lt (sub_pos.mpr hp1)) (by linarith) (by omega)
      linarith
    have hterm_nonneg : ∀ j : ι, 0 ≤ E.weight j * rhitKernel 1 p (E.count j) := fun j =>
      mul_nonneg (E.weight_nonneg j) ((single_hit_isConcave hp0 hp1).2.2.1 (E.count j))
    exact Finset.sum_pos' (fun j _ => hterm_nonneg j) ⟨j₀, Finset.mem_univ j₀, mul_pos hw₀ hψ_pos⟩
  have heff_pos : 0 < E.efficiency (rhitKernel 1 p) p := div_pos hpos_resp hp0
  have heff_le : E.efficiency (rhitKernel 1 p) p ≤ 1 := by
    unfold FiniteContactEnsemble.efficiency
    exact (div_le_one hp0).mpr hle_p
  refine ⟨heff_pos, heff_le, ?_⟩
  exact (one_le_div heff_pos).mpr heff_le

/-- Equation (`eq:supp_rhit_d1`): exact marginal response of the `r`-hit Binomial kernel:
`ΔΨ_r(c; p) = p * P(Bin(c, p) = r - 1)` for all `r ≥ 1`. -/
theorem rhit_first_diff {r : ℕ} (hr : 1 ≤ r) (p : ℝ) (c : ℕ) :
    fwdDiff (rhitKernel r p) c = p * binomPMF p c (r - 1) := by
  obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one]
  unfold fwdDiff rhitKernel
  have hshift :
      ∑ k ∈ Finset.Ico (r0 + 1) (c + 2), binomPMF p (c + 1) k =
        ∑ j ∈ Finset.Ico r0 (c + 1), binomPMF p (c + 1) (j + 1) := by
    symm
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro a _ b _ hab; dsimp at hab; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Ico] at hk
      exact ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp; omega⟩
    · intro j _; rfl
  rw [hshift]
  have hexp :
      ∑ j ∈ Finset.Ico r0 (c + 1), binomPMF p (c + 1) (j + 1) =
        (1 - p) * (∑ j ∈ Finset.Ico r0 (c + 1), binomPMF p c (j + 1)) +
          p * (∑ j ∈ Finset.Ico r0 (c + 1), binomPMF p c j) := by
    simp_rw [binomPMF_succ_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have h1 :
      ∑ j ∈ Finset.Ico r0 (c + 1), binomPMF p c (j + 1) =
        ∑ k ∈ Finset.Ico (r0 + 1) (c + 1), binomPMF p c k := by
    by_cases hrc : r0 ≤ c
    · rw [Finset.sum_Ico_succ_top hrc, binomPMF_eq_zero_of_gt p (Nat.lt_succ_self c), add_zero]
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro a _ b _ hab; dsimp at hab; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp; omega⟩
      · intro j _; rfl
    · have hgt : c + 1 ≤ r0 := by omega
      rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]
      simp
  have h2 :
      ∑ j ∈ Finset.Ico r0 (c + 1), binomPMF p c j =
        binomPMF p c r0 + ∑ k ∈ Finset.Ico (r0 + 1) (c + 1), binomPMF p c k := by
    by_cases hrc : r0 ≤ c
    · exact Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hrc) _
    · have hgt : c < r0 := by omega
      rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega),
          binomPMF_eq_zero_of_gt p hgt]
      simp
  rw [h1, h2]
  ring

/-- **Proposition (`prop:rhit`, formula `eq:rhit_curvature`).**
For every threshold `r ≥ 2`,
`Δ²Ψ_r(c; p) = p^2 * [P(Bin(c, p) = r - 2) - P(Bin(c, p) = r - 1)]`. -/
theorem rhit_curvature_formula {r : ℕ} (hr : 2 ≤ r) (p : ℝ) (c : ℕ) :
    secondDiff (rhitKernel r p) c =
      p ^ 2 * (binomPMF p c (r - 2) - binomPMF p c (r - 1)) := by
  have hr1 : 1 ≤ r := by omega
  unfold secondDiff
  rw [rhit_first_diff hr1 p (c + 1), rhit_first_diff hr1 p c]
  have hsub : r - 1 = (r - 2) + 1 := by omega
  rw [hsub, binomPMF_succ_succ]
  ring

/-- For `c < r - 2`, both Binomial terms vanish and `Δ²Ψ_r(c; p) = 0`. -/
theorem rhit_curvature_zero_below_support {r : ℕ} (hr : 2 ≤ r) (p : ℝ) {c : ℕ} (hc : c < r - 2) :
    secondDiff (rhitKernel r p) c = 0 := by
  rw [rhit_curvature_formula hr p c]
  rw [binomPMF_eq_zero_of_gt p hc, binomPMF_eq_zero_of_gt p (by omega)]
  ring

/-- **Proposition (`prop:rhit`, exact sign boundary on `c ≥ r - 2`).**
For `r ≥ 2`, `0 < p < 1`, and `c ≥ r - 2`:
* `Δ²Ψ_r(c; p) > 0 ↔ p * (c + 1) < r - 1`,
* `Δ²Ψ_r(c; p) = 0 ↔ p * (c + 1) = r - 1`,
* `Δ²Ψ_r(c; p) < 0 ↔ r - 1 < p * (c + 1)`. -/
theorem rhit_curvature_sign_boundary
    {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c : ℕ} (hc : r - 2 ≤ c) :
    (0 < secondDiff (rhitKernel r p) c ↔ p * ((c : ℝ) + 1) < (r : ℝ) - 1) ∧
    (secondDiff (rhitKernel r p) c = 0 ↔ p * ((c : ℝ) + 1) = (r : ℝ) - 1) ∧
    (secondDiff (rhitKernel r p) c < 0 ↔ (r : ℝ) - 1 < p * ((c : ℝ) + 1)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp0
  have hr2_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  -- Key algebraic identity:
  -- (r - 1) * (1 - p) * (b(c, r-2) - b(c, r-1)) = ((r - 1) - p*(c + 1)) * b(c, r-2)
  have hkey :
      ((r : ℝ) - 1) * (1 - p) * (binomPMF p c (r - 2) - binomPMF p c (r - 1)) =
        (((r : ℝ) - 1) - p * ((c : ℝ) + 1)) * binomPMF p c (r - 2) := by
    by_cases hcr : r - 1 ≤ c
    · -- Both terms nonzero; use Nat.choose absorption identity:
      -- C(c, r-1) * (r-1) = C(c, r-2) * (c - r + 2)
      have hchoose : (Nat.choose c (r - 1) : ℝ) * ((r : ℝ) - 1) =
          (Nat.choose c (r - 2) : ℝ) * ((c : ℝ) - (r : ℝ) + 2) := by
        have hnat : Nat.choose c ((r - 2) + 1) * ((r - 2) + 1) =
            Nat.choose c (r - 2) * (c - (r - 2)) := by
          have := Nat.choose_succ_right_eq c (r - 2)
          linarith
        have h1 : (r - 2) + 1 = r - 1 := by omega
        rw [h1] at hnat
        have hcast : ((Nat.choose c (r - 1) * (r - 1) : ℕ) : ℝ) =
            ((Nat.choose c (r - 2) * (c - (r - 2)) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r),
                   Nat.cast_sub hc] at hcast
        linarith
      have hpow1 : (1 - p) ^ (c - (r - 2)) = (1 - p) * (1 - p) ^ (c - (r - 1)) := by
        have hsub : c - (r - 2) = (c - (r - 1)) + 1 := by omega
        rw [hsub, pow_succ]; ring
      have hpow2 : p ^ (r - 1) = p * p ^ (r - 2) := by
        have hsub : r - 1 = (r - 2) + 1 := by omega
        rw [hsub, pow_succ]; ring
      unfold binomPMF
      rw [hpow1, hpow2]
      calc
        ((r : ℝ) - 1) * (1 - p) *
            ((Nat.choose c (r - 2) : ℝ) * p ^ (r - 2) * ((1 - p) * (1 - p) ^ (c - (r - 1))) -
             (Nat.choose c (r - 1) : ℝ) * (p * p ^ (r - 2)) * (1 - p) ^ (c - (r - 1)))
            = ((r : ℝ) - 1) * (1 - p) * (Nat.choose c (r - 2) : ℝ) * p ^ (r - 2) *
                ((1 - p) * (1 - p) ^ (c - (r - 1))) -
              ((Nat.choose c (r - 1) : ℝ) * ((r : ℝ) - 1)) * (1 - p) * (p * p ^ (r - 2)) *
                (1 - p) ^ (c - (r - 1)) := by ring
        _ = ((r : ℝ) - 1) * (1 - p) * (Nat.choose c (r - 2) : ℝ) * p ^ (r - 2) *
                ((1 - p) * (1 - p) ^ (c - (r - 1))) -
              ((Nat.choose c (r - 2) : ℝ) * ((c : ℝ) - (r : ℝ) + 2)) * (1 - p) * (p * p ^ (r - 2)) *
                (1 - p) ^ (c - (r - 1)) := by rw [hchoose]
        _ = (((r : ℝ) - 1) - p * ((c : ℝ) + 1)) *
              ((Nat.choose c (r - 2) : ℝ) * p ^ (r - 2) * ((1 - p) * (1 - p) ^ (c - (r - 1)))) := by
            ring
    · -- Boundary case c = r - 2: b(c, r-1) = 0 and c + 1 = r - 1
      have hceq : c = r - 2 := by omega
      rw [binomPMF_eq_zero_of_gt p (by omega : c < r - 1), sub_zero]
      have hcr_real : (c : ℝ) + 1 = (r : ℝ) - 1 := by
        have hnat : c + 1 = r - 1 := by omega
        have hc1 : ((c + 1 : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at hc1
        linarith
      rw [hcr_real]
      ring
  have hb_pos : 0 < binomPMF p c (r - 2) := binomPMF_pos hp0 hp1 hc
  have hden_pos : 0 < ((r : ℝ) - 1) * (1 - p) := mul_pos hr2_pos h1p
  have hcurv : secondDiff (rhitKernel r p) c =
      p ^ 2 * ((((r : ℝ) - 1) - p * ((c : ℝ) + 1)) * binomPMF p c (r - 2)) /
        (((r : ℝ) - 1) * (1 - p)) := by
    rw [rhit_curvature_formula hr p c]
    have hdne : ((r : ℝ) - 1) * (1 - p) ≠ 0 := ne_of_gt hden_pos
    field_simp [hdne]
    linarith [hkey]
  have hscale_pos : 0 < p ^ 2 * binomPMF p c (r - 2) / (((r : ℝ) - 1) * (1 - p)) :=
    div_pos (mul_pos hp2 hb_pos) hden_pos
  have hfactor : secondDiff (rhitKernel r p) c =
      (p ^ 2 * binomPMF p c (r - 2) / (((r : ℝ) - 1) * (1 - p))) *
        (((r : ℝ) - 1) - p * ((c : ℝ) + 1)) := by
    rw [hcurv]; ring
  rw [hfactor]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; have := (mul_pos_iff_of_pos_left hscale_pos).mp h; linarith
    · intro h; exact mul_pos hscale_pos (by linarith)
  · constructor
    · intro h
      have h0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt hscale_pos)
      linarith
    · intro h; rw [show ((r : ℝ) - 1) - p * ((c : ℝ) + 1) = 0 by linarith, mul_zero]
  · constructor
    · intro h
      have h0 : ((r : ℝ) - 1) - p * ((c : ℝ) + 1) < 0 := by
        by_contra hge
        push Not at hge
        linarith [mul_nonneg (le_of_lt hscale_pos) hge]
      linarith
    · intro h; exact mul_neg_of_pos_of_neg hscale_pos (by linarith)

/-- Canonical six-contact example from the Introduction (`p = 1/2`):
dispersed `(6 × 1)` vs. concentrated `(2 × 3)` contacts yield opposite signs for
single-hit (`3.00 → 1.75`) and two-hit (`0.00 → 1.00`) expected activations. -/
theorem six_contact_reversal_example :
    6 * rhitKernel 1 (1 / 2) 1 = 3 ∧
    2 * rhitKernel 1 (1 / 2) 3 = 7 / 4 ∧
    6 * rhitKernel 2 (1 / 2) 1 = 0 ∧
    2 * rhitKernel 2 (1 / 2) 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [single_hit_closed_form]; norm_num
  · rw [single_hit_closed_form]; norm_num
  · unfold rhitKernel; simp
  · unfold rhitKernel binomPMF
    have hIco : Finset.Ico 2 4 = {2, 3} := by decide
    rw [hIco]
    norm_num [Nat.choose]

end Curvature
