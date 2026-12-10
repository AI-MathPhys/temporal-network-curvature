import Mathlib

/-! # Selection-map algebra
Selection identities, feedback stability, and Weibull threshold equivalences. -/

namespace Renewal

/-- The exact complete re-equilibration map. -/
def selectionMap (m : ℕ) (g : ℝ → ℝ) (c : ℝ) : ℝ :=
  (g c) ^ (m - 1)

@[simp] theorem selectionMap_fixed_one
    (m : ℕ) (g : ℝ → ℝ) (hg : g 1 = 1) :
    selectionMap m g 1 = 1 := by
  simp [selectionMap, hg]

/-- Feedback multiplier used by the scalar re-equilibration map. -/
def feedbackMultiplier (m : ℕ) (b : ℝ) : ℝ := ((m : ℝ) - 1) * b

/-- The absolute-value stability condition is equivalent to two strict bounds. -/
theorem feedback_stable_iff (m : ℕ) (b : ℝ) :
    |feedbackMultiplier m b| < 1 ↔
      -1 < feedbackMultiplier m b ∧ feedbackMultiplier m b < 1 := by
  simpa using (abs_lt : |feedbackMultiplier m b| < 1 ↔ _)

/-- Cross-multiplied form of the Weibull positive-real-mode threshold. -/
theorem weibull_instability_crossmult
    (m α : ℝ) (hα : 0 < α) :
    (m - 1) * (1 / α - 1) > 1 ↔ m * α < m - 1 := by
  have hrewrite : (m - 1) * (1 / α - 1) = ((m - 1) * (1 - α)) / α := by
    field_simp [ne_of_gt hα]
  rw [hrewrite]
  constructor
  · intro h
    have hraw := (lt_div_iff₀ hα).1 (by simpa using h)
    have h' : α < (m - 1) * (1 - α) := by nlinarith
    nlinarith
  · intro h
    have h' : α < (m - 1) * (1 - α) := by nlinarith
    have hdiv : (1 : ℝ) < ((m - 1) * (1 - α)) / α := by
      apply (lt_div_iff₀ hα).2
      nlinarith
    simpa using hdiv

/-- Algebraic form of the continuous-time real instability threshold. -/
theorem weibull_positive_real_instability_iff
    (m α : ℝ) (hm : 0 < m) (hα : 0 < α) :
    (m - 1) * (1 / α - 1) > 1 ↔ α < (m - 1) / m := by
  rw [weibull_instability_crossmult m α hα]
  simpa [mul_comm] using (lt_div_iff₀ hm).symm

/-- A positive contraction margin implies exponential factors are strictly below one. -/
theorem exp_neg_contraction_lt_one (Γ t : ℝ) (hΓ : 0 < Γ) (ht : 0 < t) :
    Real.exp (-Γ * t) < 1 := by
  rw [Real.exp_lt_one_iff]
  nlinarith

/-- The scalar multiplier obtained by writing the Weibull selection map in
logarithmic coordinates. -/
noncomputable def weibullLogMultiplier (m : ℕ) (α : ℝ) : ℝ :=
  ((m : ℝ) - 1) * (1 / α - 1)

/-- The exact positive-scale Weibull re-equilibration map.  Real powers make
the definition total; all dynamical statements below start from a positive
scale. -/
noncomputable def weibullSelectionMap (m : ℕ) (α c : ℝ) : ℝ :=
  c ^ weibullLogMultiplier m α

/-- In logarithmic coordinates the Weibull selection map is multiplication
by the scalar feedback multiplier. -/
theorem weibullSelectionMap_exp (m : ℕ) (α y : ℝ) :
    weibullSelectionMap m α (Real.exp y) =
      Real.exp (weibullLogMultiplier m α * y) := by
  rw [weibullSelectionMap, Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp]
  congr 1
  ring

/-- Exact formula for every iterate of the positive-scale Weibull selection
map. -/
theorem weibullSelectionMap_iterate_exp (m : ℕ) (α y : ℝ) (n : ℕ) :
    ((weibullSelectionMap m α)^[n]) (Real.exp y) =
      Real.exp ((weibullLogMultiplier m α) ^ n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, weibullSelectionMap_exp]
      congr 1
      ring

/-- The exact Weibull scale dynamics converge to the normalized fixed point
whenever the logarithmic multiplier has modulus strictly below one. -/
theorem weibullSelectionMap_iterates_tendsto_one
    (m : ℕ) (α y : ℝ) (hstable : |weibullLogMultiplier m α| < 1) :
    Filter.Tendsto
      (fun n => ((weibullSelectionMap m α)^[n]) (Real.exp y))
      Filter.atTop (nhds 1) := by
  rw [show (1 : ℝ) = Real.exp 0 by simp]
  simp_rw [weibullSelectionMap_iterate_exp]
  apply (Real.continuous_exp.tendsto 0).comp
  have hpow : Filter.Tendsto
      (fun n : ℕ => (weibullLogMultiplier m α) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hstable
  simpa using hpow.mul_const y

/-- The contraction conclusion applies to every strictly positive initial
scale, not merely to scales presented syntactically as exponentials. -/
theorem weibullSelectionMap_iterates_tendsto_one_of_pos
    (m : ℕ) (α c : ℝ) (hc : 0 < c)
    (hstable : |weibullLogMultiplier m α| < 1) :
    Filter.Tendsto
      (fun n => ((weibullSelectionMap m α)^[n]) c)
      Filter.atTop (nhds 1) := by
  simpa [Real.exp_log hc] using
    (weibullSelectionMap_iterates_tendsto_one m α (Real.log c) hstable)

/-- For interaction order at least three, the modulus condition on the exact
Weibull log multiplier is precisely the two-sided window in the manuscript. -/
theorem weibull_log_multiplier_stable_iff_of_three_le
    (m : ℕ) (α : ℝ) (hm : 3 ≤ m) (hα : 0 < α) :
    |weibullLogMultiplier m α| < 1 ↔
      ((m : ℝ) - 1) / (m : ℝ) < α ∧
        α < ((m : ℝ) - 1) / ((m : ℝ) - 2) := by
  have hM : (0 : ℝ) < (m : ℝ) := by positivity
  have hM2 : (0 : ℝ) < (m : ℝ) - 2 := by
    have hmreal : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hrewrite : weibullLogMultiplier m α =
      (((m : ℝ) - 1) * (1 - α)) / α := by
    unfold weibullLogMultiplier
    field_simp [ne_of_gt hα]
  rw [hrewrite, abs_lt]
  constructor
  · rintro ⟨hl, hr⟩
    have hl' : -α < ((m : ℝ) - 1) * (1 - α) := by
      have hraw := (lt_div_iff₀ hα).1 (by simpa using hl)
      simpa using hraw
    have hr' : ((m : ℝ) - 1) * (1 - α) < α := by
      have hraw := (div_lt_iff₀ hα).1 (by simpa using hr)
      simpa using hraw
    constructor
    · apply (div_lt_iff₀ hM).2
      nlinarith
    · apply (lt_div_iff₀ hM2).2
      nlinarith
  · rintro ⟨hl, hr⟩
    have hl' : (m : ℝ) - 1 < α * (m : ℝ) :=
      (div_lt_iff₀ hM).1 hl
    have hr' : α * ((m : ℝ) - 2) < (m : ℝ) - 1 :=
      (lt_div_iff₀ hM2).1 hr
    constructor
    · apply (lt_div_iff₀ hα).2
      nlinarith
    · apply (div_lt_iff₀ hα).2
      nlinarith

/-- At interaction order two, the exact Weibull stability condition reduces
to the single lower bound `1 / 2 < α`. -/
theorem weibull_log_multiplier_stable_iff_two
    (α : ℝ) (hα : 0 < α) :
    |weibullLogMultiplier 2 α| < 1 ↔ (1 : ℝ) / 2 < α := by
  have hrewrite : weibullLogMultiplier 2 α = (1 - α) / α := by
    unfold weibullLogMultiplier
    norm_num
    field_simp [ne_of_gt hα]
  rw [hrewrite, abs_lt]
  constructor
  · rintro ⟨_, hr⟩
    have hraw := (div_lt_iff₀ hα).1 (by simpa using hr)
    have hr' : 1 - α < α := by simpa using hraw
    nlinarith
  · intro h
    constructor
    · apply (lt_div_iff₀ hα).2
      nlinarith
    · apply (div_lt_iff₀ hα).2
      nlinarith

end Renewal
