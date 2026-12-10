import Mathlib

/-!
# Coarsening bounds and within-order cancellation

Formal statements behind the resolution law (stage 14 `RESOLUTION_ELASTICITY_THEOREM.tex`) and the
within-order activity cancellation (stage 13). Ages `a i` are the exact post-event ages of the members
of a group, `b i` the ages reconstructed after time binning, `f i = log h_i` the log-hazard of member `i`,
and `L i` a Lipschitz constant of `f i` on the relevant age range (the local log-hazard modulus).

* `logProduct_coarsening_bound`: the product (all-members) group log-intensity changes by at most the
  sum of the members' elasticity-weighted age errors.
* `logMean_coarsening_bound`: the additive (mean) group log-intensity changes by at most the largest one.
* `exponential_invariance`: with zero modulus (memoryless clocks) both are exactly invariant.
* `softmax_common_shift_invariant`: a common additive shift of all logits within a fixed order leaves the
  conditional event law unchanged, so a common activity factor is invisible within order.
-/

open Finset BigOperators

namespace Renewal.Coarsening

/-- Product kernel: the log of a product of member hazards is the sum of member log-hazards, and each
member changes by at most `L i * |b i - a i|`. -/
theorem logProduct_coarsening_bound {n : ℕ} (f : Fin n → ℝ → ℝ) (L : Fin n → NNReal)
    (hf : ∀ i, LipschitzWith (L i) (f i)) (a b : Fin n → ℝ) :
    |∑ i, f i (b i) - ∑ i, f i (a i)| ≤ ∑ i, (L i : ℝ) * |b i - a i| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have h := (hf i).dist_le_mul (b i) (a i)
  simpa [Real.dist_eq] using h

/-- Additive kernel: the log of the mean (equivalently, up to the constant `log n`, the log of the sum)
of member hazards changes by at most the largest elasticity-weighted age error `M`. -/
theorem logMean_coarsening_bound {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ → ℝ) (L : Fin n → NNReal)
    (hf : ∀ i, LipschitzWith (L i) (f i)) (a b : Fin n → ℝ) (M : ℝ)
    (hM : ∀ i, (L i : ℝ) * |b i - a i| ≤ M) :
    |Real.log (∑ i, Real.exp (f i (b i))) - Real.log (∑ i, Real.exp (f i (a i)))| ≤ M := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpos : ∀ c : Fin n → ℝ, 0 < ∑ i, Real.exp (f i (c i)) := fun c =>
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have key : ∀ c d : Fin n → ℝ, (∀ i, f i (d i) ≤ f i (c i) + M) →
      Real.log (∑ i, Real.exp (f i (d i))) ≤ Real.log (∑ i, Real.exp (f i (c i))) + M := by
    intro c d hcd
    have hle : ∑ i, Real.exp (f i (d i)) ≤ Real.exp M * ∑ i, Real.exp (f i (c i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hcd i])
    calc Real.log (∑ i, Real.exp (f i (d i)))
        ≤ Real.log (Real.exp M * ∑ i, Real.exp (f i (c i))) := Real.log_le_log (hpos d) hle
      _ = M + Real.log (∑ i, Real.exp (f i (c i))) := by
          rw [Real.log_mul (Real.exp_pos M).ne' (hpos c).ne', Real.log_exp]
      _ = Real.log (∑ i, Real.exp (f i (c i))) + M := by ring
  have hdiff : ∀ i, |f i (b i) - f i (a i)| ≤ M := by
    intro i
    have h1 := (hf i).dist_le_mul (b i) (a i)
    rw [Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (hM i)
  have hab : ∀ i, f i (b i) ≤ f i (a i) + M := fun i => by
    have := (abs_sub_le_iff.mp (hdiff i)).1; linarith
  have hba : ∀ i, f i (a i) ≤ f i (b i) + M := fun i => by
    have := (abs_sub_le_iff.mp (hdiff i)).2; linarith
  rw [abs_sub_le_iff]
  exact ⟨by linarith [key a b hab], by linarith [key b a hba]⟩

/-- Memoryless clocks (zero log-hazard modulus) make both group intensities exactly invariant to any
age reconstruction error: the exponential renewal law is the invariant point of coarsening. -/
theorem exponential_invariance {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, LipschitzWith 0 (f i)) (a b : Fin n → ℝ) :
    ∑ i, f i (b i) = ∑ i, f i (a i) ∧
      Real.log (∑ i, Real.exp (f i (b i))) = Real.log (∑ i, Real.exp (f i (a i))) := by
  have h1 := logProduct_coarsening_bound f (fun _ => 0) hf a b
  have h2 := logMean_coarsening_bound hn f (fun _ => 0) hf a b 0 (fun i => by simp)
  simp only [NNReal.coe_zero, zero_mul, Finset.sum_const_zero] at h1
  constructor
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp h2)

/-- Within a fixed order, adding the same constant `c` to every candidate logit (a common activity factor)
leaves every conditional event probability unchanged. -/
theorem softmax_common_shift_invariant {m : ℕ} (s : Fin m → ℝ) (c : ℝ) (g : Fin m) :
    Real.exp (s g + c) / ∑ j, Real.exp (s j + c) = Real.exp (s g) / ∑ j, Real.exp (s j) := by
  have hsum : ∑ j, Real.exp (s j + c) = Real.exp c * ∑ j, Real.exp (s j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.exp_add, mul_comm]
  rw [hsum, Real.exp_add, mul_comm (Real.exp (s g)) (Real.exp c)]
  have hc : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  rw [mul_div_mul_left _ _ hc]

end Renewal.Coarsening
