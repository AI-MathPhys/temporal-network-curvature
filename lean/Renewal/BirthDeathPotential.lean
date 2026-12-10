import Mathlib

/-! # Exact finite birth--death weights and discrete quasipotential

The continuum large-deviation principle is not assumed here.  This module
kernel-checks the exact reversible weights, detailed balance, normalization,
and logarithmic discrete potential from which that asymptotic analysis starts.
-/

open scoped BigOperators
open Finset

namespace Renewal
namespace BirthDeathPotential

/-- Unnormalized reversible weight of state `k`. -/
noncomputable def weight (birth death : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, birth j / death (j + 1)

@[simp] theorem weight_zero (birth death : ℕ → ℝ) :
    weight birth death 0 = 1 := by simp [weight]

/-- Exact one-step recursion for the reversible weights. -/
theorem weight_succ (birth death : ℕ → ℝ) (k : ℕ) :
    weight birth death (k + 1) =
      weight birth death k * (birth k / death (k + 1)) := by
  unfold weight
  rw [Finset.prod_range_succ]

/-- Positivity of every weight when all relevant rates are positive. -/
theorem weight_pos {birth death : ℕ → ℝ} (k : ℕ)
    (hBirth : ∀ j < k, 0 < birth j)
    (hDeath : ∀ j, 1 ≤ j → j ≤ k → 0 < death j) :
    0 < weight birth death k := by
  unfold weight
  apply Finset.prod_pos
  intro j hj
  have hjk : j < k := Finset.mem_range.mp hj
  exact div_pos (hBirth j hjk) (hDeath (j + 1) (by omega) (by omega))

/-- Detailed balance for adjacent states. -/
theorem detailed_balance {birth death : ℕ → ℝ} (k : ℕ)
    (hDeath : death (k + 1) ≠ 0) :
    weight birth death k * birth k =
      weight birth death (k + 1) * death (k + 1) := by
  rw [weight_succ]
  field_simp

/-- Finite normalizing constant on states `0, ..., d`. -/
noncomputable def normalizer (birth death : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ k : Fin (d + 1), weight birth death k

/-- Normalized stationary mass on a finite birth--death state space. -/
noncomputable def stationaryMass (birth death : ℕ → ℝ) (d : ℕ)
    (k : Fin (d + 1)) : ℝ :=
  weight birth death k / normalizer birth death d

/-- The normalized masses sum to one whenever the normalizer is nonzero. -/
theorem sum_stationaryMass {birth death : ℕ → ℝ} {d : ℕ}
    (hZ : normalizer birth death d ≠ 0) :
    ∑ k, stationaryMass birth death d k = 1 := by
  simp only [stationaryMass, ← Finset.sum_div, normalizer]
  exact div_self hZ

/-- The normalizer is positive under positive birth and death rates. -/
theorem normalizer_pos {birth death : ℕ → ℝ} (d : ℕ)
    (hBirth : ∀ j < d, 0 < birth j)
    (hDeath : ∀ j, 1 ≤ j → j ≤ d → 0 < death j) :
    0 < normalizer birth death d := by
  have hzero : 0 < weight birth death (0 : Fin (d + 1)) := by simp
  unfold normalizer
  exact Finset.sum_pos' (fun i _ => (weight_pos i
    (fun j hj => hBirth j (hj.trans_le (Nat.lt_succ_iff.mp i.isLt)))
    (fun j hj hji => hDeath j hj (hji.trans (Nat.lt_succ_iff.mp i.isLt)))).le)
    ⟨0, Finset.mem_univ _, hzero⟩

/-- Exact logarithm of a reversible weight as a finite sum of local log
ratios. -/
theorem log_weight {birth death : ℕ → ℝ} (k : ℕ)
    (hBirth : ∀ j < k, 0 < birth j)
    (hDeath : ∀ j, 1 ≤ j → j ≤ k → 0 < death j) :
    Real.log (weight birth death k) =
      ∑ j ∈ Finset.range k, Real.log (birth j / death (j + 1)) := by
  unfold weight
  rw [Real.log_prod]
  intro j hj
  have hjk : j < k := Finset.mem_range.mp hj
  exact (div_pos (hBirth j hjk) (hDeath (j + 1) (by omega) (by omega))).ne'

/-- Discrete quasipotential normalized to vanish at state zero. -/
noncomputable def discretePotential (birth death : ℕ → ℝ) (d k : ℕ) : ℝ :=
  -(1 / (d : ℝ)) * Real.log (weight birth death k)

@[simp] theorem discretePotential_zero (birth death : ℕ → ℝ) (d : ℕ) :
    discretePotential birth death d 0 = 0 := by
  simp [discretePotential]

/-- Exact finite-sum representation of the discrete quasipotential. -/
theorem discretePotential_eq_sum {birth death : ℕ → ℝ} (d k : ℕ)
    (hBirth : ∀ j < k, 0 < birth j)
    (hDeath : ∀ j, 1 ≤ j → j ≤ k → 0 < death j) :
    discretePotential birth death d k =
      -(1 / (d : ℝ)) *
        ∑ j ∈ Finset.range k, Real.log (birth j / death (j + 1)) := by
  rw [discretePotential, log_weight k hBirth hDeath]

/-- Local increment of the discrete quasipotential. -/
theorem discretePotential_succ {birth death : ℕ → ℝ} (d k : ℕ)
    (hWeight : weight birth death k ≠ 0)
    (hBirth : birth k ≠ 0) (hDeath : death (k + 1) ≠ 0) :
    discretePotential birth death d (k + 1) -
        discretePotential birth death d k =
      -(1 / (d : ℝ)) * Real.log (birth k / death (k + 1)) := by
  simp only [discretePotential]
  rw [weight_succ, Real.log_mul hWeight (div_ne_zero hBirth hDeath)]
  ring_nf

/-- Adjacent normalized masses have the same local ratio as the reversible
weights. -/
theorem stationaryMass_ratio {birth death : ℕ → ℝ} {d : ℕ}
    (k : ℕ) (hk : k + 1 < d + 1)
    (hZ : normalizer birth death d ≠ 0)
    (hWeight : weight birth death k ≠ 0) :
    stationaryMass birth death d ⟨k + 1, hk⟩ /
        stationaryMass birth death d ⟨k, Nat.lt_of_succ_lt hk⟩ =
      birth k / death (k + 1) := by
  simp only [stationaryMass]
  rw [weight_succ]
  field_simp

end BirthDeathPotential
end Renewal
