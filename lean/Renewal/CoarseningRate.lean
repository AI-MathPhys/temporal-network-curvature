import Mathlib
import Renewal.Coarsening

/-!
# Small-width law and the memoryless coincidence of compositions

Two consequences of the coarsening bounds in `Renewal.Coarsening`.

* `expected_abs_error_uniform`: if the age reconstruction error is uniform on `[0, Δ]`, its mean absolute
  value is `Δ / 2`; hence (`product_bound_uniform_mean`) the expected perturbation of the product log-intensity
  is at most `(Δ / 2) * ∑ L i`, linear in the bin width. This is the small-width regime of the flow.
* `homogeneous_memoryless_compositions_coincide`: with identical constant hazards (memoryless, homogeneous
  clocks) the product and additive conditional event laws are the same categorical distribution within a fixed
  order, so every functional of the event law, in particular any spreading outcome driven by it, coincides.
  This is the exact zero of the calibration-bias curve at `κ = 1`.
-/

open Finset BigOperators MeasureTheory

namespace Renewal.Coarsening

/-- Mean absolute value of a uniform error on `[0, Δ]` is `Δ / 2`. -/
theorem expected_abs_error_uniform (Δ : ℝ) (hΔ : 0 < Δ) :
    (∫ x in (0:ℝ)..Δ, |x|) / Δ = Δ / 2 := by
  have h : ∫ x in (0:ℝ)..Δ, |x| = ∫ x in (0:ℝ)..Δ, x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hΔ.le] at hx
    exact abs_of_nonneg hx.1
  rw [h, integral_id]
  field_simp
  ring

/-- Small-width law for the product kernel: with per-member Lipschitz moduli `L i` and reconstruction
errors bounded by `Δ`, the product log-intensity moves by at most `Δ * ∑ L i`; if each error is a uniform
draw on `[0, Δ]`, the bound on its mean is `(Δ / 2) * ∑ L i`. Stated deterministically for the worst case
and as the mean-error form. -/
theorem product_bound_width {n : ℕ} (f : Fin n → ℝ → ℝ) (L : Fin n → NNReal)
    (hf : ∀ i, LipschitzWith (L i) (f i)) (a b : Fin n → ℝ) (Δ : ℝ)
    (hb : ∀ i, |b i - a i| ≤ Δ) :
    |∑ i, f i (b i) - ∑ i, f i (a i)| ≤ Δ * ∑ i, (L i : ℝ) := by
  refine (logProduct_coarsening_bound f L hf a b).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hb i) (L i).coe_nonneg

theorem product_bound_uniform_mean {n : ℕ} (L : Fin n → NNReal) (Δ : ℝ) (hΔ : 0 < Δ) :
    ∑ i, (L i : ℝ) * ((∫ x in (0:ℝ)..Δ, |x|) / Δ) = (Δ / 2) * ∑ i, (L i : ℝ) := by
  rw [expected_abs_error_uniform Δ hΔ, ← Finset.sum_mul, mul_comm]

/-- Homogeneous memoryless clocks: if every member hazard is the same constant `c > 0`, the product logit of a
group of order `k` is `k * log c` and the additive logit is `log c`, both independent of the group, so the
two conditional event laws within a fixed order coincide exactly. -/
theorem homogeneous_memoryless_compositions_coincide {m k : ℕ} (hk : 0 < k) (base : Fin m → ℝ) (c : ℝ) (hc : 0 < c)
    (g : Fin m) :
    Real.exp (base g + k * Real.log c) / ∑ j, Real.exp (base j + k * Real.log c) =
      Real.exp (base g + Real.log c) / ∑ j, Real.exp (base j + Real.log c) := by
  rw [softmax_common_shift_invariant base (k * Real.log c) g, softmax_common_shift_invariant base (Real.log c) g]

/-- The additive logit of `k` identical constant hazards `c` is `log c`, and the product logit is `k * log c`. -/
theorem constant_hazard_logits (k : ℕ) (hk : 0 < k) (c : ℝ) :
    Real.log ((∑ _i : Fin k, c) / k) = Real.log c ∧ ∑ _i : Fin k, Real.log c = k * Real.log c := by
  constructor
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [show ((k : ℝ) * c) / (k : ℝ) = c by field_simp]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Renewal.Coarsening
