import Mathlib

/-!
# Discrete Calculus & Summation by Parts (`Curvature.MathlibExt.DiscreteCalculus`)

General-purpose discrete difference operators and Abel summation-by-parts identities
on `ℕ → ℝ`, factored out as reusable infrastructure shared across the multiplicity-spectrum,
stochastic-dominance ordering, and threshold-curvature theorems.

Main reusable results:
* `fwdDiff`, `secondDiff`, `posExcess`: first/second forward differences and positive excess `(c - m)_+`.
* `sum_fwdDiff_eq`, `fwdDiff_eq_sum_secondDiff`: discrete telescoping identities.
* `pointwise_abel_finset`, `pointwise_abel_finset_of_le`, `pointwise_abel_tsum`:
  `Ψ c = c * Ψ 1 + ∑ m, Δ²Ψ m * (c - (m + 1))_+` for any `Ψ : ℕ → ℝ` with `Ψ 0 = 0`.
* `nonneg_concave_second_diff_summable`: every nonnegative discrete-concave kernel with
  `Ψ 0 = 0` satisfies `∑' m, |Δ²Ψ m| ≤ Ψ 1`.
* `two_mul_sum_posExcess`: `2 * ∑ m ∈ range c, (c - (m + 1))_+ = c * (c - 1)`.
-/

namespace Curvature

open scoped BigOperators
open Finset

/-- First forward difference `ΔΨ(u) = Ψ(u + 1) - Ψ(u)`. -/
def fwdDiff (Ψ : ℕ → ℝ) (u : ℕ) : ℝ :=
  Ψ (u + 1) - Ψ u

/-- Second forward difference (discrete curvature) `Δ²Ψ(u) = Ψ(u + 2) - 2Ψ(u + 1) + Ψ(u)`. -/
def secondDiff (Ψ : ℕ → ℝ) (u : ℕ) : ℝ :=
  fwdDiff Ψ (u + 1) - fwdDiff Ψ u

lemma secondDiff_eq (Ψ : ℕ → ℝ) (u : ℕ) :
    secondDiff Ψ u = Ψ (u + 2) - 2 * Ψ (u + 1) + Ψ u := by
  simp only [secondDiff, fwdDiff]
  ring

/-- Positive excess `(c - m)_+` as a real number (using natural truncation). -/
def posExcess (c m : ℕ) : ℝ :=
  ((c - m : ℕ) : ℝ)

lemma posExcess_eq_zero_of_le {c m : ℕ} (h : c ≤ m) : posExcess c m = 0 := by
  simp [posExcess, Nat.sub_eq_zero_of_le h]

lemma posExcess_succ (c m : ℕ) :
    posExcess (c + 1) (m + 1) = posExcess c m := by
  simp [posExcess]

/-- Telescoping identity: `Ψ c = ∑ r ∈ range c, ΔΨ r` when `Ψ 0 = 0`. -/
theorem sum_fwdDiff_eq (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) (c : ℕ) :
    ∑ r ∈ Finset.range c, fwdDiff Ψ r = Ψ c := by
  induction c with
  | zero => simp [h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, fwdDiff]
    ring

/-- Telescoping identity for first differences: `ΔΨ u = Ψ 1 + ∑ m ∈ range u, Δ²Ψ m`. -/
theorem fwdDiff_eq_sum_secondDiff (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) (u : ℕ) :
    fwdDiff Ψ u = Ψ 1 + ∑ m ∈ Finset.range u, secondDiff Ψ m := by
  induction u with
  | zero => simp [fwdDiff, h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, secondDiff]
    ring

/-- Pointwise Abel summation-by-parts identity on a finite range `0 .. c - 1`:
`Ψ c = c * Ψ 1 + ∑ m ∈ range c, Δ²Ψ m * (c - (m + 1))_+`. -/
theorem pointwise_abel_finset (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) (c : ℕ) :
    Ψ c = (c : ℝ) * Ψ 1 + ∑ m ∈ Finset.range c, secondDiff Ψ m * posExcess c (m + 1) := by
  induction c with
  | zero => simp [h0]
  | succ k ih =>
    have hstep : Ψ (k + 1) = Ψ k + fwdDiff Ψ k := by
      simp only [fwdDiff]; ring
    rw [hstep, ih, fwdDiff_eq_sum_secondDiff Ψ h0 k]
    rw [Finset.sum_range_succ]
    have hlast : posExcess (k + 1) (k + 1) = 0 := posExcess_eq_zero_of_le le_rfl
    rw [hlast, mul_zero, add_zero]
    have hdiff : ∀ m ∈ Finset.range k,
        secondDiff Ψ m * posExcess (k + 1) (m + 1) =
          secondDiff Ψ m * posExcess k (m + 1) + secondDiff Ψ m := by
      intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      have hsub : k + 1 - (m + 1) = (k - (m + 1)) + 1 := by omega
      simp only [posExcess, hsub, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib]
    push_cast
    ring

/-- Pointwise Abel identity extended to any upper cutoff `M ≥ c`. -/
theorem pointwise_abel_finset_of_le (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) {c M : ℕ} (hM : c ≤ M) :
    Ψ c = (c : ℝ) * Ψ 1 + ∑ m ∈ Finset.range M, secondDiff Ψ m * posExcess c (m + 1) := by
  rw [pointwise_abel_finset Ψ h0 c]
  congr 1
  apply Finset.sum_subset (Finset.range_mono hM)
  intro m _ hmc
  have hge : c ≤ m := Nat.not_lt.mp (by simpa [Finset.mem_range] using hmc)
  rw [posExcess_eq_zero_of_le (Nat.le_succ_of_le hge), mul_zero]

/-- Pointwise Abel identity as an infinite sum (`tsum`), valid unconditionally because
only finitely many terms `(c - (m + 1))_+` are nonzero. -/
theorem pointwise_abel_tsum (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) (c : ℕ) :
    Ψ c = (c : ℝ) * Ψ 1 + ∑' m : ℕ, secondDiff Ψ m * posExcess c (m + 1) := by
  rw [pointwise_abel_finset Ψ h0 c]
  congr 1
  symm
  apply tsum_eq_sum
  intro m hm
  have hge : c ≤ m := Nat.not_lt.mp (by simpa [Finset.mem_range] using hm)
  rw [posExcess_eq_zero_of_le (Nat.le_succ_of_le hge), mul_zero]

/-- For any nonnegative discrete-concave kernel (`Ψ c ≥ 0`, `Ψ 0 = 0`, `Δ²Ψ u ≤ 0`),
the partial sums of `|Δ²Ψ m|` are bounded above by `Ψ 1`, so `∑' m, |Δ²Ψ m| ≤ Ψ 1`. -/
theorem nonneg_concave_second_diff_summable
    (Ψ : ℕ → ℝ) (h0 : Ψ 0 = 0) (hnonneg : ∀ c, 0 ≤ Ψ c) (hconc : ∀ u, secondDiff Ψ u ≤ 0) :
    Summable (fun m : ℕ => |secondDiff Ψ m|) ∧ ∑' m : ℕ, |secondDiff Ψ m| ≤ Ψ 1 := by
  have hfwd_antitone : Antitone (fwdDiff Ψ) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih =>
      have hk := hconc k
      simp only [secondDiff] at hk
      linarith
  have hfwd_nonneg : ∀ u, 0 ≤ fwdDiff Ψ u := by
    intro u
    by_contra hlt
    push Not at hlt
    have hbound : ∀ n : ℕ, Ψ (u + n) ≤ Ψ u + (n : ℝ) * fwdDiff Ψ u := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hstep : fwdDiff Ψ (u + k) ≤ fwdDiff Ψ u := hfwd_antitone (Nat.le_add_right u k)
        have hrec : Ψ (u + (k + 1)) = Ψ (u + k) + fwdDiff Ψ (u + k) := by
          rw [← Nat.add_assoc]; simp only [fwdDiff]; ring
        rw [hrec]
        push_cast
        linarith
    have hpos : 0 < -fwdDiff Ψ u := neg_pos.mpr hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (Ψ u / (-fwdDiff Ψ u))
    have hneg : Ψ u + (n : ℝ) * fwdDiff Ψ u < 0 := by
      have h1 : Ψ u < (n : ℝ) * (-fwdDiff Ψ u) := (div_lt_iff₀ hpos).mp hn
      linarith
    have hcontra := hnonneg (u + n)
    linarith [hbound n]
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, |secondDiff Ψ m| ≤ Ψ 1 := by
    intro N
    have heq : ∑ m ∈ Finset.range N, |secondDiff Ψ m| = Ψ 1 - fwdDiff Ψ N := by
      have hrew : ∀ m ∈ Finset.range N, |secondDiff Ψ m| = -secondDiff Ψ m :=
        fun m _ => abs_of_nonpos (hconc m)
      rw [Finset.sum_congr rfl hrew, Finset.sum_neg_distrib]
      have htel := fwdDiff_eq_sum_secondDiff Ψ h0 N
      linarith
    rw [heq]
    linarith [hfwd_nonneg N]
  have hsum : Summable (fun m : ℕ => |secondDiff Ψ m|) :=
    summable_of_sum_range_le (fun m => abs_nonneg _) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- Identity `2 * ∑ m ∈ range c, (c - (m + 1))_+ = c * (c - 1)`. -/
theorem two_mul_sum_posExcess (c : ℕ) :
    2 * ∑ m ∈ Finset.range c, posExcess c (m + 1) = (c : ℝ) * ((c : ℝ) - 1) := by
  induction c with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, posExcess_eq_zero_of_le le_rfl, add_zero]
    have hrew : ∀ m ∈ Finset.range k, posExcess (k + 1) (m + 1) = posExcess k (m + 1) + 1 := by
      intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      have hsub : k + 1 - (m + 1) = (k - (m + 1)) + 1 := by omega
      simp only [posExcess, hsub, Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, mul_add, ih]
    push_cast
    ring

end Curvature
