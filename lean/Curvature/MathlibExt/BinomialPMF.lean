import Mathlib

/-!
# Finite-Support Binomial PMF & Bernoulli Power Bounds (`Curvature.MathlibExt.BinomialPMF`)

General-purpose Binomial probability mass function lemmas and Bernoulli power bounds,
reused across threshold-curvature (`Curvature.ThresholdCurvature`) and reachability
factorization (`Curvature.TwoHopReachability`).

Main reusable results:
* `binomPMF`, `binomPMF_eq_zero_of_gt`, `binomPMF_zero_right`, `binomPMF_pos`.
* `binomPMF_succ_succ`: Pascal recurrence `b(c + 1, k + 1) = (1 - p) b(c, k + 1) + p b(c, k)`.
* `sum_binomPMF`: normalization `∑ k ∈ range (c + 1), b(c, k) = 1`.
* `one_sub_pow_le_mul`: Bernoulli union bound `1 - (1 - p)^c ≤ p * c` for `p ∈ [0, 1]`.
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

/-- Bernoulli union bound `1 - (1 - p)^c ≤ p * c` for `0 ≤ p ≤ 1`. -/
theorem one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℕ) :
    1 - (1 - p) ^ c ≤ p * (c : ℝ) := by
  induction c with
  | zero => simp
  | succ k ih =>
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hpow : (1 - p) ^ k ≤ 1 := pow_le_one₀ h1p (by linarith)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

end Curvature
