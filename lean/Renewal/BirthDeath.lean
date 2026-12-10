import Mathlib

/-! # Two-age bistability
Discriminant, ratio-threshold, envelope, and exponential-barrier algebra. -/

open Filter Topology

namespace Renewal

/-- Discriminant of the spinodal quadratic in the two-age reduction. -/
def spinodalDiscriminant (m a : ℝ) : ℝ :=
  a^2 * (m - 2)^2 - 4 * a * (m - 1)

/-- Sharp algebraic bistability threshold of the two-age reduction. -/
theorem spinodalDiscriminant_pos_iff
    (m a : ℝ) (hm : 2 < m) (ha : 0 < a) :
    0 < spinodalDiscriminant m a ↔
      4 * (m - 1) / (m - 2)^2 < a := by
  have hs : 0 < (m - 2)^2 := by positivity
  unfold spinodalDiscriminant
  constructor
  · intro h
    apply (div_lt_iff₀ hs).2
    nlinarith
  · intro h
    have h' := (div_lt_iff₀ hs).1 h
    nlinarith

/-- Quadratic whose zeros are the critical points of the collective
equilibrium curve. -/
def spinodalCriticalPolynomial (m a x : ℝ) : ℝ :=
  (m - 1) * a * x ^ 2 - (m - 2) * a * x + 1

/-- Smaller explicit spinodal critical point. -/
noncomputable def spinodalPointMinus (m a : ℝ) : ℝ :=
  ((m - 2) * a - Real.sqrt (spinodalDiscriminant m a)) /
    (2 * a * (m - 1))

/-- Larger explicit spinodal critical point. -/
noncomputable def spinodalPointPlus (m a : ℝ) : ℝ :=
  ((m - 2) * a + Real.sqrt (spinodalDiscriminant m a)) /
    (2 * a * (m - 1))

/-- In the strong-contrast regime, the explicit spinodal points are the two
distinct roots of the critical quadratic and both lie strictly inside the
unit interval. -/
theorem spinodal_points_are_ordered_unit_roots
    (m a : ℝ) (hm : 2 < m) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant m a) :
    spinodalCriticalPolynomial m a (spinodalPointMinus m a) = 0 ∧
      spinodalCriticalPolynomial m a (spinodalPointPlus m a) = 0 ∧
      0 < spinodalPointMinus m a ∧
      spinodalPointMinus m a < spinodalPointPlus m a ∧
      spinodalPointPlus m a < 1 := by
  let D := spinodalDiscriminant m a
  let s := Real.sqrt D
  have hm1 : 0 < m - 1 := by linarith
  have hm2 : 0 < m - 2 := by linarith
  have hden : 0 < 2 * a * (m - 1) := mul_pos (mul_pos (by norm_num) ha) hm1
  have hD : D = a ^ 2 * (m - 2) ^ 2 - 4 * a * (m - 1) := rfl
  have hs0 : 0 < s := Real.sqrt_pos.2 hdisc
  have hsSq : s ^ 2 = D := Real.sq_sqrt hdisc.le
  have hbase : 0 < (m - 2) * a := mul_pos hm2 ha
  have hsLtBase : s < (m - 2) * a := by
    have hsq : s ^ 2 < ((m - 2) * a) ^ 2 := by
      rw [hsSq, hD]
      nlinarith
    nlinarith
  have hsLtTop : s < a * m := by
    have ham : 0 < a * m := mul_pos ha (by linarith)
    have hsq : s ^ 2 < (a * m) ^ 2 := by
      rw [hsSq, hD]
      nlinarith [mul_pos ha hm1]
    nlinarith
  have hminusRoot :
      spinodalCriticalPolynomial m a (spinodalPointMinus m a) = 0 := by
    unfold spinodalCriticalPolynomial spinodalPointMinus
    field_simp [hden.ne']
    have hsSq' := Real.sq_sqrt hdisc.le
    unfold spinodalDiscriminant at hsSq' ⊢
    nlinarith
  have hplusRoot :
      spinodalCriticalPolynomial m a (spinodalPointPlus m a) = 0 := by
    unfold spinodalCriticalPolynomial spinodalPointPlus
    field_simp [hden.ne']
    have hsSq' := Real.sq_sqrt hdisc.le
    unfold spinodalDiscriminant at hsSq' ⊢
    nlinarith
  have hminusPos : 0 < spinodalPointMinus m a := by
    unfold spinodalPointMinus
    exact div_pos (by simpa [s] using sub_pos.mpr hsLtBase) hden
  have horder : spinodalPointMinus m a < spinodalPointPlus m a := by
    unfold spinodalPointMinus spinodalPointPlus
    apply (div_lt_div_iff_of_pos_right hden).2
    dsimp only [s] at hs0 ⊢
    linarith
  have hplusOne : spinodalPointPlus m a < 1 := by
    unfold spinodalPointPlus
    apply (div_lt_iff₀ hden).2
    dsimp only [s] at hsLtTop ⊢
    nlinarith
  exact ⟨hminusRoot, hplusRoot, hminusPos, horder, hplusOne⟩

/-- Logarithm of the collective equilibrium curve
`x / ((1-x)(1+a*x)^(m-1))` on the open unit interval. -/
noncomputable def collectiveLogEquilibriumCurve (m : ℕ) (a x : ℝ) : ℝ :=
  Real.log x - Real.log (1 - x) -
    (m - 1 : ℕ) * Real.log (1 + a * x)

/-- The collective equilibrium curve from the manuscript. -/
noncomputable def collectiveEquilibriumCurve (m : ℕ) (a x : ℝ) : ℝ :=
  x / ((1 - x) * (1 + a * x) ^ (m - 1))

/-- On the physical interval the displayed logarithmic curve is exactly the
logarithm of the manuscript's equilibrium curve. -/
theorem log_collectiveEquilibriumCurve
    (m : ℕ) (a x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hax : 0 < 1 + a * x) :
    Real.log (collectiveEquilibriumCurve m a x) =
      collectiveLogEquilibriumCurve m a x := by
  unfold collectiveEquilibriumCurve collectiveLogEquilibriumCurve
  rw [Real.log_div hx0.ne'
      (mul_ne_zero (sub_ne_zero.mpr (ne_of_lt hx1).symm)
        (pow_ne_zero _ hax.ne')),
    Real.log_mul (sub_ne_zero.mpr (ne_of_lt hx1).symm)
      (pow_ne_zero _ hax.ne'), Real.log_pow]
  ring

/-- The equilibrium curve is positive throughout the physical interval. -/
theorem collectiveEquilibriumCurve_pos
    (m : ℕ) (a x : ℝ) (ha : 0 ≤ a) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < collectiveEquilibriumCurve m a x := by
  unfold collectiveEquilibriumCurve
  exact div_pos hx0 (mul_pos (sub_pos.mpr hx1) (pow_pos (by positivity) _))

/-- Positive equilibrium levels can equivalently be tested before or after
taking logarithms. -/
theorem collectiveEquilibriumCurve_eq_iff_log_eq
    (m : ℕ) (a x r : ℝ) (ha : 0 ≤ a) (hx0 : 0 < x) (hx1 : x < 1)
    (hr : 0 < r) :
    collectiveEquilibriumCurve m a x = r ↔
      collectiveLogEquilibriumCurve m a x = Real.log r := by
  have hcurve := collectiveEquilibriumCurve_pos m a x ha hx0 hx1
  have hlog := log_collectiveEquilibriumCurve m a x hx0 hx1 (by positivity)
  constructor
  · intro h
    rw [← hlog, h]
  · intro h
    have hexp := congrArg Real.exp (hlog.trans h)
    simpa [Real.exp_log hcurve, Real.exp_log hr] using hexp

/-- Law-of-large-numbers drift of the collective two-age reduction. -/
noncomputable def collectiveDrift
    (m : ℕ) (mu r a x : ℝ) : ℝ :=
  mu * ((1 - x) * r * (1 + a * x) ^ (m - 1) - x)

/-- Exact drift/equilibrium-curve identity used in the manuscript's stability
argument. -/
theorem collectiveDrift_eq_curve_ratio
    (m : ℕ) (mu r a x : ℝ) (hx0 : x ≠ 0) :
    collectiveDrift m mu r a x =
      mu * x * (r / collectiveEquilibriumCurve m a x - 1) := by
  unfold collectiveDrift collectiveEquilibriumCurve
  rw [div_div_eq_mul_div]
  field_simp [hx0]

/-- For positive time scale, the drift points upward exactly below the
equilibrium curve and downward exactly above it. -/
theorem collectiveDrift_sign_iff
    (m : ℕ) (mu r a x : ℝ) (hmu : 0 < mu) (ha : 0 ≤ a)
    (hx0 : 0 < x) (hx1 : x < 1) :
    (0 < collectiveDrift m mu r a x ↔
      collectiveEquilibriumCurve m a x < r) ∧
    (collectiveDrift m mu r a x < 0 ↔
      r < collectiveEquilibriumCurve m a x) := by
  have hcurve := collectiveEquilibriumCurve_pos m a x ha hx0 hx1
  rw [collectiveDrift_eq_curve_ratio m mu r a x hx0.ne']
  constructor
  · rw [mul_pos_iff]
    constructor
    · intro h
      rcases h with h | h
      · have hratio : 1 < r / collectiveEquilibriumCurve m a x :=
          sub_pos.mp h.2
        simpa only [one_mul] using (lt_div_iff₀ hcurve).1 hratio
      · exact (not_lt_of_ge (mul_nonneg hmu.le hx0.le) h.1).elim
    · intro h
      exact Or.inl ⟨mul_pos hmu hx0,
        sub_pos.mpr ((lt_div_iff₀ hcurve).2 (by simpa using h))⟩
  · rw [mul_neg_iff]
    constructor
    · intro h
      rcases h with h | h
      · have hratio : r / collectiveEquilibriumCurve m a x < 1 :=
          sub_neg.mp h.2
        simpa only [one_mul] using (div_lt_iff₀ hcurve).1 hratio
      · exact (not_lt_of_ge (mul_nonneg hmu.le hx0.le) h.1).elim
    · intro h
      exact Or.inl ⟨mul_pos hmu hx0,
        sub_neg.mpr ((div_lt_iff₀ hcurve).2 (by simpa using h))⟩

/-- One-dimensional sign characterization of a locally asymptotically stable
equilibrium on a specified neighborhood. -/
def IsSignStableOn (F : ℝ → ℝ) (left x₀ right : ℝ) : Prop :=
  left < x₀ ∧ x₀ < right ∧
    (∀ x ∈ Set.Ioo left x₀, 0 < F x) ∧
    (∀ x ∈ Set.Ioo x₀ right, F x < 0)

/-- One-dimensional sign characterization of an unstable equilibrium. -/
def IsSignUnstableOn (F : ℝ → ℝ) (left x₀ right : ℝ) : Prop :=
  left < x₀ ∧ x₀ < right ∧
    (∀ x ∈ Set.Ioo left x₀, F x < 0) ∧
    (∀ x ∈ Set.Ioo x₀ right, 0 < F x)

/-- Exact logarithmic derivative of the collective equilibrium curve.  Its
numerator is precisely the spinodal critical polynomial. -/
theorem hasDerivAt_collectiveLogEquilibriumCurve
    (m : ℕ) (a x : ℝ) (hm : 1 ≤ m)
    (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0) (hax : 1 + a * x ≠ 0) :
    HasDerivAt (collectiveLogEquilibriumCurve m a)
      (spinodalCriticalPolynomial (m : ℝ) a x /
        (x * (1 - x) * (1 + a * x))) x := by
  have honeMinus : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x 1).sub (hasDerivAt_id x)
  have haffine : HasDerivAt (fun y : ℝ => 1 + a * y) a x := by
    exact (hasDerivAt_const_mul (x := x) a).const_add 1
  have hraw : HasDerivAt (collectiveLogEquilibriumCurve m a)
      (1 / x - (-1) / (1 - x) -
        ((m - 1 : ℕ) : ℝ) * (a / (1 + a * x))) x := by
    unfold collectiveLogEquilibriumCurve
    simpa [one_div] using
      (((Real.hasDerivAt_log hx0).sub (honeMinus.log hx1)).sub
        ((hasDerivAt_const x (((m - 1 : ℕ) : ℝ))).mul
          (haffine.log hax)))
  have hax' : a * x + 1 ≠ 0 := by simpa [add_comm] using hax
  have hax'' : 1 + x * a ≠ 0 := by simpa [mul_comm] using hax
  have hden0 : x * (1 - x) * (1 + a * x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx0 hx1) hax
  have hderivEq :
      1 / x - (-1) / (1 - x) -
          ((m - 1 : ℕ) : ℝ) * (a / (1 + a * x)) =
        spinodalCriticalPolynomial (m : ℝ) a x /
          (x * (1 - x) * (1 + a * x)) := by
    apply (eq_div_iff hden0).2
    rw [Nat.cast_sub hm, Nat.cast_one]
    field_simp [hx0, hx1, hax, hax', hax'']
    unfold spinodalCriticalPolynomial
    ring
  rw [← hderivEq]
  exact hraw

/-- In the physical interior, the denominator in the logarithmic derivative
is strictly positive. -/
theorem collectiveLogDerivative_denominator_pos
    (a x : ℝ) (ha : 0 ≤ a) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < x * (1 - x) * (1 + a * x) := by
  have hax : 0 < 1 + a * x := by positivity
  positivity

/-- On the open unit interval, the sign of the logarithmic derivative is
exactly the sign of the spinodal critical polynomial. -/
theorem collectiveLogDerivative_sign
    (m : ℕ) (a x : ℝ) (ha : 0 ≤ a)
    (hx0 : 0 < x) (hx1 : x < 1) :
    let derivative := spinodalCriticalPolynomial (m : ℝ) a x /
      (x * (1 - x) * (1 + a * x))
    (0 < derivative ↔ 0 < spinodalCriticalPolynomial (m : ℝ) a x) ∧
      (derivative < 0 ↔ spinodalCriticalPolynomial (m : ℝ) a x < 0) := by
  dsimp only
  have hden := collectiveLogDerivative_denominator_pos a x ha hx0 hx1
  constructor
  · exact div_pos_iff_of_pos_right hden
  · constructor
    · intro h
      rcases div_neg_iff.mp h with hbad | hgood
      · exact (not_lt_of_ge hden.le hbad.2).elim
      · exact hgood.1
    · intro h
      exact div_neg_iff.mpr (Or.inr ⟨h, hden⟩)

/-- In the bistable regime the critical quadratic factors at the two explicit
spinodal points. -/
theorem spinodalCriticalPolynomial_factor
    (m a x : ℝ) (hm : 2 < m) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant m a) :
    spinodalCriticalPolynomial m a x =
      (m - 1) * a * (x - spinodalPointMinus m a) *
        (x - spinodalPointPlus m a) := by
  have hm1 : 0 < m - 1 := by linarith
  have hden : 2 * a * (m - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hm1.ne'
  unfold spinodalCriticalPolynomial spinodalPointMinus spinodalPointPlus
  field_simp [hden, ha.ne', hm1.ne']
  have hsSq := Real.sq_sqrt hdisc.le
  unfold spinodalDiscriminant at hsSq ⊢
  nlinarith

/-- The spinodal quadratic has the `+,-,+` sign pattern cut out by its two
ordered roots. -/
theorem spinodalCriticalPolynomial_sign_regions
    (m a : ℝ) (hm : 2 < m) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant m a) :
    (∀ x, x < spinodalPointMinus m a →
      0 < spinodalCriticalPolynomial m a x) ∧
    (∀ x, spinodalPointMinus m a < x → x < spinodalPointPlus m a →
      spinodalCriticalPolynomial m a x < 0) ∧
    (∀ x, spinodalPointPlus m a < x →
      0 < spinodalCriticalPolynomial m a x) := by
  have hcoef : 0 < (m - 1) * a := mul_pos (by linarith) ha
  constructor
  · intro x hx
    rw [spinodalCriticalPolynomial_factor m a x hm ha hdisc]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hcoef (sub_neg.mpr hx))
      (sub_neg.mpr (hx.trans (spinodal_points_are_ordered_unit_roots
        m a hm ha hdisc).2.2.2.1))
  constructor
  · intro x hminus hplus
    rw [spinodalCriticalPolynomial_factor m a x hm ha hdisc]
    exact mul_neg_of_pos_of_neg (mul_pos hcoef (sub_pos.mpr hminus))
      (sub_neg.mpr hplus)
  · intro x hx
    rw [spinodalCriticalPolynomial_factor m a x hm ha hdisc]
    exact mul_pos (mul_pos hcoef
      (sub_pos.mpr ((spinodal_points_are_ordered_unit_roots
        m a hm ha hdisc).2.2.2.1.trans hx))) (sub_pos.mpr hx)

/-- Above the sharp contrast threshold, the logarithmic equilibrium curve is
strictly increasing, then strictly decreasing, then strictly increasing on
the three intervals cut out by the spinodal points. -/
theorem collectiveLogEquilibriumCurve_monotonicity
    (m : ℕ) (a : ℝ) (hm : 3 ≤ m) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant (m : ℝ) a) :
    StrictMonoOn (collectiveLogEquilibriumCurve m a)
        (Set.Ioo 0 (spinodalPointMinus (m : ℝ) a)) ∧
      StrictAntiOn (collectiveLogEquilibriumCurve m a)
        (Set.Ioo (spinodalPointMinus (m : ℝ) a)
          (spinodalPointPlus (m : ℝ) a)) ∧
      StrictMonoOn (collectiveLogEquilibriumCurve m a)
        (Set.Ioo (spinodalPointPlus (m : ℝ) a) 1) := by
  have hmReal : 2 < (m : ℝ) := by exact_mod_cast hm
  have hroots := spinodal_points_are_ordered_unit_roots
    (m : ℝ) a hmReal ha hdisc
  have hsigns := spinodalCriticalPolynomial_sign_regions
    (m : ℝ) a hmReal ha hdisc
  have hminusOne : spinodalPointMinus (m : ℝ) a < 1 :=
    hroots.2.2.2.1.trans hroots.2.2.2.2
  have hderiv (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
      HasDerivAt (collectiveLogEquilibriumCurve m a)
        (spinodalCriticalPolynomial (m : ℝ) a x /
          (x * (1 - x) * (1 + a * x))) x :=
    hasDerivAt_collectiveLogEquilibriumCurve m a x (by omega)
      hx0.ne' (by linarith) (by positivity)
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro x hx
      exact (hderiv x hx.1 (hx.2.trans hminusOne)).continuousAt.continuousWithinAt
    · intro x hx
      simp only [interior_Ioo] at hx
      rw [(hderiv x hx.1 (hx.2.trans hminusOne)).deriv]
      exact (collectiveLogDerivative_sign m a x ha.le hx.1
        (hx.2.trans hminusOne)).1.mpr (hsigns.1 x hx.2)
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro x hx
      exact (hderiv x (hroots.2.2.1.trans hx.1)
        (hx.2.trans hroots.2.2.2.2)).continuousAt.continuousWithinAt
    · intro x hx
      simp only [interior_Ioo] at hx
      rw [(hderiv x (hroots.2.2.1.trans hx.1)
        (hx.2.trans hroots.2.2.2.2)).deriv]
      exact (collectiveLogDerivative_sign m a x ha.le
        (hroots.2.2.1.trans hx.1) (hx.2.trans hroots.2.2.2.2)).2.mpr
          (hsigns.2.1 x hx.1 hx.2)
  · apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro x hx
      exact (hderiv x (hroots.2.2.1.trans (hroots.2.2.2.1.trans hx.1))
        hx.2).continuousAt.continuousWithinAt
    · intro x hx
      simp only [interior_Ioo] at hx
      rw [(hderiv x
        (hroots.2.2.1.trans (hroots.2.2.2.1.trans hx.1)) hx.2).deriv]
      exact (collectiveLogDerivative_sign m a x ha.le
        (hroots.2.2.1.trans (hroots.2.2.2.1.trans hx.1)) hx.2).1.mpr
          (hsigns.2.2 x hx.1)

/-- In the bistable regime the two displayed spinodal points are exactly the
critical points of the logarithmic equilibrium curve in the physical
interval. -/
theorem collectiveLogEquilibriumCurve_critical_iff
    (m : ℕ) (a x : ℝ) (hm : 3 ≤ m) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant (m : ℝ) a)
    (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (collectiveLogEquilibriumCurve m a) x = 0 ↔
      x = spinodalPointMinus (m : ℝ) a ∨
        x = spinodalPointPlus (m : ℝ) a := by
  have hmReal : 2 < (m : ℝ) := by exact_mod_cast hm
  have hden : x * (1 - x) * (1 + a * x) ≠ 0 :=
    (collectiveLogDerivative_denominator_pos a x ha.le hx0 hx1).ne'
  have hm1 : (m : ℝ) - 1 ≠ 0 := (by linarith : 0 < (m : ℝ) - 1).ne'
  rw [(hasDerivAt_collectiveLogEquilibriumCurve m a x (by omega)
    hx0.ne' (by linarith) (by positivity)).deriv]
  simp only [div_eq_zero_iff, hden, or_false]
  rw [spinodalCriticalPolynomial_factor (m : ℝ) a x hmReal ha hdisc]
  simp only [mul_eq_zero, hm1, ha.ne', false_or, sub_eq_zero]

/-- Logarithmic lower and upper spinodal rates.  Exponentiating these values
recovers `h_a(x_+)` and `h_a(x_-)`, respectively. -/
noncomputable def spinodalLogRateMinus (m : ℕ) (a : ℝ) : ℝ :=
  collectiveLogEquilibriumCurve m a (spinodalPointPlus (m : ℝ) a)

noncomputable def spinodalLogRatePlus (m : ℕ) (a : ℝ) : ℝ :=
  collectiveLogEquilibriumCurve m a (spinodalPointMinus (m : ℝ) a)

/-- Lower and upper spinodal rates in the manuscript's original positive
rate parametrization. -/
noncomputable def spinodalRateMinus (m : ℕ) (a : ℝ) : ℝ :=
  collectiveEquilibriumCurve m a (spinodalPointPlus (m : ℝ) a)

noncomputable def spinodalRatePlus (m : ℕ) (a : ℝ) : ℝ :=
  collectiveEquilibriumCurve m a (spinodalPointMinus (m : ℝ) a)

/-- The two positive spinodal rates are the exponentials of their logarithmic
counterparts. -/
theorem spinodalRates_eq_exp
    (m : ℕ) (a : ℝ) (hm : 3 ≤ m) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant (m : ℝ) a) :
    spinodalRateMinus m a = Real.exp (spinodalLogRateMinus m a) ∧
      spinodalRatePlus m a = Real.exp (spinodalLogRatePlus m a) := by
  have hmReal : 2 < (m : ℝ) := by exact_mod_cast hm
  have hroots := spinodal_points_are_ordered_unit_roots
    (m : ℝ) a hmReal ha hdisc
  have haxPlus : 0 < 1 + a * spinodalPointPlus (m : ℝ) a := by
    nlinarith [mul_pos ha (hroots.2.2.1.trans hroots.2.2.2.1)]
  have haxMinus : 0 < 1 + a * spinodalPointMinus (m : ℝ) a := by
    nlinarith [mul_pos ha hroots.2.2.1]
  constructor
  · unfold spinodalRateMinus spinodalLogRateMinus
    rw [← log_collectiveEquilibriumCurve m a
      (spinodalPointPlus (m : ℝ) a)
      (hroots.2.2.1.trans hroots.2.2.2.1) hroots.2.2.2.2 haxPlus]
    exact (Real.exp_log (collectiveEquilibriumCurve_pos m a
      (spinodalPointPlus (m : ℝ) a) ha.le
      (hroots.2.2.1.trans hroots.2.2.2.1) hroots.2.2.2.2)).symm
  · unfold spinodalRatePlus spinodalLogRatePlus
    rw [← log_collectiveEquilibriumCurve m a
      (spinodalPointMinus (m : ℝ) a) hroots.2.2.1
      (hroots.2.2.2.1.trans hroots.2.2.2.2) haxMinus]
    exact (Real.exp_log (collectiveEquilibriumCurve_pos m a
      (spinodalPointMinus (m : ℝ) a) ha.le hroots.2.2.1
      (hroots.2.2.2.1.trans hroots.2.2.2.2))).symm

/-- The lower spinodal rate is strictly below the upper one. -/
theorem spinodalLogRate_lt
    (m : ℕ) (a : ℝ) (hm : 3 ≤ m) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant (m : ℝ) a) :
    spinodalLogRateMinus m a < spinodalLogRatePlus m a := by
  have hmReal : 2 < (m : ℝ) := by exact_mod_cast hm
  have hroots := spinodal_points_are_ordered_unit_roots
    (m : ℝ) a hmReal ha hdisc
  have hsigns := spinodalCriticalPolynomial_sign_regions
    (m : ℝ) a hmReal ha hdisc
  have hanti : StrictAntiOn (collectiveLogEquilibriumCurve m a)
      (Set.Icc (spinodalPointMinus (m : ℝ) a)
        (spinodalPointPlus (m : ℝ) a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro x hx
      have hxpos : 0 < x := hroots.2.2.1.trans_le hx.1
      have haxpos : 0 < 1 + a * x :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hxpos.le)
      exact (hasDerivAt_collectiveLogEquilibriumCurve m a x (by omega)
        hxpos.ne'
        (by linarith [hx.2, hroots.2.2.2.2])
        haxpos.ne').continuousAt.continuousWithinAt
    · intro x hx
      simp only [interior_Icc] at hx
      have hxpos : 0 < x := hroots.2.2.1.trans hx.1
      have haxpos : 0 < 1 + a * x :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hxpos.le)
      rw [(hasDerivAt_collectiveLogEquilibriumCurve m a x (by omega)
        hxpos.ne'
        (by linarith [hx.2, hroots.2.2.2.2])
        haxpos.ne').deriv]
      exact (collectiveLogDerivative_sign m a x ha.le
        (hroots.2.2.1.trans hx.1)
        (hx.2.trans hroots.2.2.2.2)).2.mpr
          (hsigns.2.1 x hx.1 hx.2)
  unfold spinodalLogRateMinus spinodalLogRatePlus
  exact hanti (Set.left_mem_Icc.mpr hroots.2.2.2.1.le)
    (Set.right_mem_Icc.mpr hroots.2.2.2.1.le) hroots.2.2.2.1

/-- Ordering of the spinodal rates in the manuscript's original positive
parametrization. -/
theorem spinodalRate_lt
    (m : ℕ) (a : ℝ) (hm : 3 ≤ m) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant (m : ℝ) a) :
    spinodalRateMinus m a < spinodalRatePlus m a := by
  rw [(spinodalRates_eq_exp m a hm ha hdisc).1,
    (spinodalRates_eq_exp m a hm ha hdisc).2]
  exact Real.exp_lt_exp.mpr (spinodalLogRate_lt m a hm ha hdisc)

/-- The logarithmic equilibrium curve diverges to `-∞` at the left physical
endpoint. -/
theorem tendsto_collectiveLogEquilibriumCurve_zero
    (m : ℕ) (a : ℝ) :
    Tendsto (collectiveLogEquilibriumCurve m a) (𝓝[>] 0) atBot := by
  have hrest : ContinuousAt (fun x : ℝ =>
      -Real.log (1 - x) - (m - 1 : ℕ) * Real.log (1 + a * x)) 0 := by
    have hone : ContinuousAt (fun x : ℝ => 1 - x) 0 :=
      continuousAt_const.sub continuousAt_id
    have haffine : ContinuousAt (fun x : ℝ => 1 + a * x) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    exact (hone.log (by norm_num)).neg.sub
      (continuousAt_const.mul (haffine.log (by norm_num)))
  have hsum := Real.tendsto_log_nhdsGT_zero.atBot_add
    (hrest.tendsto.mono_left inf_le_left)
  convert hsum using 1
  funext x
  unfold collectiveLogEquilibriumCurve
  ring

/-- For positive contrast, the logarithmic equilibrium curve diverges to
`+∞` at the right physical endpoint. -/
theorem tendsto_collectiveLogEquilibriumCurve_one
    (m : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (collectiveLogEquilibriumCurve m a) (𝓝[<] 1) atTop := by
  have hlogOne : Tendsto (fun x : ℝ => Real.log (1 - x)) (𝓝[<] 1) atBot := by
    apply Tendsto.comp (f := (1 - ·)) (g := Real.log)
      Real.tendsto_log_nhdsGT_zero
    have hmap : Set.MapsTo ((1 : ℝ) - ·) (Set.Iio 1) (Set.Ioi 0) := by
      intro x hx
      simpa only [Set.mem_Iio, Set.mem_Ioi, sub_pos] using hx
    convert! ContinuousWithinAt.tendsto_nhdsWithin (x := (1 : ℝ))
      (continuous_sub_left 1).continuousWithinAt hmap
    simp
  have hrest : ContinuousAt (fun x : ℝ =>
      Real.log x - (m - 1 : ℕ) * Real.log (1 + a * x)) 1 := by
    have haffine : ContinuousAt (fun x : ℝ => 1 + a * x) 1 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    exact (continuousAt_id.log one_ne_zero).sub
      (continuousAt_const.mul (haffine.log (by positivity)))
  have hsum := (hrest.tendsto.mono_left inf_le_left).add_atTop
    (tendsto_neg_atTop_iff.mpr hlogOne)
  convert hsum using 1
  funext x
  unfold collectiveLogEquilibriumCurve
  ring

/-- Every logarithmic rate strictly between the spinodal values has one and
only one equilibrium in each of the three monotonicity intervals. -/
theorem collectiveLogEquilibriumCurve_exact_three_roots
    (m : ℕ) (a R : ℝ) (hm : 3 ≤ m) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant (m : ℝ) a)
    (hRminus : spinodalLogRateMinus m a < R)
    (hRplus : R < spinodalLogRatePlus m a) :
    (∃! x, x ∈ Set.Ioo 0 (spinodalPointMinus (m : ℝ) a) ∧
      collectiveLogEquilibriumCurve m a x = R) ∧
    (∃! x, x ∈ Set.Ioo (spinodalPointMinus (m : ℝ) a)
        (spinodalPointPlus (m : ℝ) a) ∧
      collectiveLogEquilibriumCurve m a x = R) ∧
    (∃! x, x ∈ Set.Ioo (spinodalPointPlus (m : ℝ) a) 1 ∧
      collectiveLogEquilibriumCurve m a x = R) := by
  let f := collectiveLogEquilibriumCurve m a
  let xm := spinodalPointMinus (m : ℝ) a
  let xp := spinodalPointPlus (m : ℝ) a
  have hmReal : 2 < (m : ℝ) := by exact_mod_cast hm
  have hroots := spinodal_points_are_ordered_unit_roots
    (m : ℝ) a hmReal ha hdisc
  have hmono := collectiveLogEquilibriumCurve_monotonicity
    m a hm ha hdisc
  have hcont (u v : ℝ) (hu : 0 < u) (hv : v < 1) :
      ContinuousOn f (Set.Icc u v) := by
    intro x hx
    have hx0 : 0 < x := hu.trans_le hx.1
    have hx1 : x < 1 := hx.2.trans_lt hv
    exact (hasDerivAt_collectiveLogEquilibriumCurve m a x (by omega)
      hx0.ne' (by linarith) (by positivity)).continuousAt.continuousWithinAt
  have hleftSample : ∃ y ∈ Set.Ioo 0 xm, f y < R := by
    have hev := (tendsto_atBot.1
      (tendsto_collectiveLogEquilibriumCurve_zero m a) (R - 1)).and
        (Ioo_mem_nhdsGT hroots.2.2.1)
    rcases hev.exists with ⟨y, hyBound, hyMem⟩
    exact ⟨y, hyMem, hyBound.trans_lt (by linarith)⟩
  have hrightSample : ∃ y ∈ Set.Ioo xp 1, R < f y := by
    have hev := (tendsto_atTop.1
      (tendsto_collectiveLogEquilibriumCurve_one m a ha) (R + 1)).and
        (Ioo_mem_nhdsLT hroots.2.2.2.2)
    rcases hev.exists with ⟨y, hyBound, hyMem⟩
    exact ⟨y, hyMem, (by linarith : R < R + 1).trans_le hyBound⟩
  obtain ⟨yl, hyl, hylR⟩ := hleftSample
  obtain ⟨yr, hyr, hRyr⟩ := hrightSample
  have hfXm : f xm = spinodalLogRatePlus m a := by
    rfl
  have hfXp : f xp = spinodalLogRateMinus m a := by
    rfl
  have hleftExist : ∃ x ∈ Set.Ioo yl xm, f x = R := by
    have himage := intermediate_value_Ioo hyl.2.le
      (hcont yl xm hyl.1 (hroots.2.2.2.1.trans hroots.2.2.2.2))
      (show R ∈ Set.Ioo (f yl) (f xm) by
        exact ⟨hylR, by simpa [hfXm] using hRplus⟩)
    simpa only [Set.mem_image] using himage
  have hmiddleExist : ∃ x ∈ Set.Ioo xm xp, f x = R := by
    have himage := intermediate_value_Ioo' hroots.2.2.2.1.le
      (hcont xm xp hroots.2.2.1 hroots.2.2.2.2)
      (show R ∈ Set.Ioo (f xp) (f xm) by
        exact ⟨by simpa [hfXp] using hRminus,
          by simpa [hfXm] using hRplus⟩)
    simpa only [Set.mem_image] using himage
  have hrightExist : ∃ x ∈ Set.Ioo xp yr, f x = R := by
    have himage := intermediate_value_Ioo hyr.1.le
      (hcont xp yr (hroots.2.2.1.trans hroots.2.2.2.1) hyr.2)
      (show R ∈ Set.Ioo (f xp) (f yr) by
        exact ⟨by simpa [hfXp] using hRminus, hRyr⟩)
    simpa only [Set.mem_image] using himage
  constructor
  · obtain ⟨x, hx, hfx⟩ := hleftExist
    have hxPhysical : x ∈ Set.Ioo 0 xm := ⟨hyl.1.trans hx.1, hx.2⟩
    refine ⟨x, ⟨hxPhysical, hfx⟩, ?_⟩
    intro y hy
    exact (hmono.1.injOn hxPhysical hy.1 (hfx.trans hy.2.symm)).symm
  constructor
  · obtain ⟨x, hx, hfx⟩ := hmiddleExist
    refine ⟨x, ⟨hx, hfx⟩, ?_⟩
    intro y hy
    exact (hmono.2.1.injOn hx hy.1 (hfx.trans hy.2.symm)).symm
  · obtain ⟨x, hx, hfx⟩ := hrightExist
    have hxPhysical : x ∈ Set.Ioo xp 1 := ⟨hx.1, hx.2.trans hyr.2⟩
    refine ⟨x, ⟨hxPhysical, hfx⟩, ?_⟩
    intro y hy
    exact (hmono.2.2.injOn hxPhysical hy.1 (hfx.trans hy.2.symm)).symm

/-- In the original rate parametrization, every rate strictly between the
spinodal rates has exactly one equilibrium in each of the three intervals. -/
theorem collectiveEquilibriumCurve_exact_three_roots
    (m : ℕ) (a r : ℝ) (hm : 3 ≤ m) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant (m : ℝ) a)
    (hrMinus : spinodalRateMinus m a < r)
    (hrPlus : r < spinodalRatePlus m a) :
    (∃! x, x ∈ Set.Ioo 0 (spinodalPointMinus (m : ℝ) a) ∧
      collectiveEquilibriumCurve m a x = r) ∧
    (∃! x, x ∈ Set.Ioo (spinodalPointMinus (m : ℝ) a)
        (spinodalPointPlus (m : ℝ) a) ∧
      collectiveEquilibriumCurve m a x = r) ∧
    (∃! x, x ∈ Set.Ioo (spinodalPointPlus (m : ℝ) a) 1 ∧
      collectiveEquilibriumCurve m a x = r) := by
  have hmReal : 2 < (m : ℝ) := by exact_mod_cast hm
  have hroots := spinodal_points_are_ordered_unit_roots
    (m : ℝ) a hmReal ha hdisc
  have hminusOne : spinodalPointMinus (m : ℝ) a < 1 :=
    hroots.2.2.2.1.trans hroots.2.2.2.2
  have hrates := spinodalRates_eq_exp m a hm ha hdisc
  have hminusPos : 0 < spinodalRateMinus m a := by
    rw [hrates.1]
    exact Real.exp_pos _
  have hplusPos : 0 < spinodalRatePlus m a := by
    rw [hrates.2]
    exact Real.exp_pos _
  have hr : 0 < r := hminusPos.trans hrMinus
  have hlogMinus : spinodalLogRateMinus m a < Real.log r := by
    have h := Real.strictMonoOn_log hminusPos hr hrMinus
    rwa [hrates.1, Real.log_exp] at h
  have hlogPlus : Real.log r < spinodalLogRatePlus m a := by
    have h := Real.strictMonoOn_log hr hplusPos hrPlus
    rwa [hrates.2, Real.log_exp] at h
  have hthree := collectiveLogEquilibriumCurve_exact_three_roots
    m a (Real.log r) hm ha hdisc hlogMinus hlogPlus
  constructor
  · obtain ⟨x, hx, huniq⟩ := hthree.1
    refine ⟨x, ⟨hx.1, (collectiveEquilibriumCurve_eq_iff_log_eq
      m a x r ha.le hx.1.1
        (hx.1.2.trans hminusOne) hr).2 hx.2⟩, ?_⟩
    intro y hy
    exact huniq y ⟨hy.1, (collectiveEquilibriumCurve_eq_iff_log_eq
      m a y r ha.le hy.1.1
        (hy.1.2.trans hminusOne) hr).1 hy.2⟩
  constructor
  · obtain ⟨x, hx, huniq⟩ := hthree.2.1
    refine ⟨x, ⟨hx.1, (collectiveEquilibriumCurve_eq_iff_log_eq
      m a x r ha.le (hroots.2.2.1.trans hx.1.1)
        (hx.1.2.trans hroots.2.2.2.2) hr).2 hx.2⟩, ?_⟩
    intro y hy
    exact huniq y ⟨hy.1, (collectiveEquilibriumCurve_eq_iff_log_eq
      m a y r ha.le (hroots.2.2.1.trans hy.1.1)
        (hy.1.2.trans hroots.2.2.2.2) hr).1 hy.2⟩
  · obtain ⟨x, hx, huniq⟩ := hthree.2.2
    refine ⟨x, ⟨hx.1, (collectiveEquilibriumCurve_eq_iff_log_eq
      m a x r ha.le (hroots.2.2.1.trans (hroots.2.2.2.1.trans hx.1.1))
        hx.1.2 hr).2 hx.2⟩, ?_⟩
    intro y hy
    exact huniq y ⟨hy.1, (collectiveEquilibriumCurve_eq_iff_log_eq
      m a y r ha.le (hroots.2.2.1.trans (hroots.2.2.2.1.trans hy.1.1))
        hy.1.2 hr).1 hy.2⟩

/-- The three collective equilibria have the manuscript's stable--unstable--
stable drift pattern.  `IsSignStableOn` is the standard one-dimensional
inward-pointing criterion for local asymptotic stability. -/
theorem collective_three_equilibria_stability
    (m : ℕ) (mu a r : ℝ) (hm : 3 ≤ m) (hmu : 0 < mu) (ha : 0 < a)
    (hdisc : 0 < spinodalDiscriminant (m : ℝ) a)
    (hrMinus : spinodalRateMinus m a < r)
    (hrPlus : r < spinodalRatePlus m a) :
    ∃ x₁ x₂ x₃,
      collectiveEquilibriumCurve m a x₁ = r ∧
      collectiveEquilibriumCurve m a x₂ = r ∧
      collectiveEquilibriumCurve m a x₃ = r ∧
      IsSignStableOn (collectiveDrift m mu r a)
        0 x₁ (spinodalPointMinus (m : ℝ) a) ∧
      IsSignUnstableOn (collectiveDrift m mu r a)
        (spinodalPointMinus (m : ℝ) a) x₂
          (spinodalPointPlus (m : ℝ) a) ∧
      IsSignStableOn (collectiveDrift m mu r a)
        (spinodalPointPlus (m : ℝ) a) x₃ 1 := by
  have hmReal : 2 < (m : ℝ) := by exact_mod_cast hm
  have hroots := spinodal_points_are_ordered_unit_roots
    (m : ℝ) a hmReal ha hdisc
  have hthree := collectiveEquilibriumCurve_exact_three_roots
    m a r hm ha hdisc hrMinus hrPlus
  obtain ⟨x₁, hx₁, _⟩ := hthree.1
  obtain ⟨x₂, hx₂, _⟩ := hthree.2.1
  obtain ⟨x₃, hx₃, _⟩ := hthree.2.2
  have hmono := collectiveLogEquilibriumCurve_monotonicity
    m a hm ha hdisc
  have hrates := spinodalRates_eq_exp m a hm ha hdisc
  have hr : 0 < r := by
    have : 0 < spinodalRateMinus m a := by
      rw [hrates.1]
      exact Real.exp_pos _
    exact this.trans hrMinus
  have curve_lt_of_log_lt (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
      (hlog : collectiveLogEquilibriumCurve m a x < Real.log r) :
      collectiveEquilibriumCurve m a x < r := by
    apply (Real.log_lt_log_iff
      (collectiveEquilibriumCurve_pos m a x ha.le hx0 hx1) hr).1
    rwa [log_collectiveEquilibriumCurve m a x hx0 hx1 (by positivity)]
  have curve_gt_of_log_gt (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
      (hlog : Real.log r < collectiveLogEquilibriumCurve m a x) :
      r < collectiveEquilibriumCurve m a x := by
    apply (Real.log_lt_log_iff hr
      (collectiveEquilibriumCurve_pos m a x ha.le hx0 hx1)).1
    rwa [log_collectiveEquilibriumCurve m a x hx0 hx1 (by positivity)]
  have hlog₁ : collectiveLogEquilibriumCurve m a x₁ = Real.log r :=
    (collectiveEquilibriumCurve_eq_iff_log_eq m a x₁ r ha.le hx₁.1.1
      (hx₁.1.2.trans (hroots.2.2.2.1.trans hroots.2.2.2.2)) hr).1 hx₁.2
  have hlog₂ : collectiveLogEquilibriumCurve m a x₂ = Real.log r :=
    (collectiveEquilibriumCurve_eq_iff_log_eq m a x₂ r ha.le
      (hroots.2.2.1.trans hx₂.1.1) (hx₂.1.2.trans hroots.2.2.2.2) hr).1 hx₂.2
  have hlog₃ : collectiveLogEquilibriumCurve m a x₃ = Real.log r :=
    (collectiveEquilibriumCurve_eq_iff_log_eq m a x₃ r ha.le
      (hroots.2.2.1.trans (hroots.2.2.2.1.trans hx₃.1.1)) hx₃.1.2 hr).1 hx₃.2
  refine ⟨x₁, x₂, x₃, hx₁.2, hx₂.2, hx₃.2, ?_, ?_, ?_⟩
  · refine ⟨hx₁.1.1, hx₁.1.2, ?_, ?_⟩
    · intro x hx
      have hxPhysical : x ∈ Set.Ioo 0 (spinodalPointMinus (m : ℝ) a) :=
        ⟨hx.1, hx.2.trans hx₁.1.2⟩
      apply (collectiveDrift_sign_iff m mu r a x hmu ha.le hx.1
        (hx.2.trans (hx₁.1.2.trans
          (hroots.2.2.2.1.trans hroots.2.2.2.2)))).1.2
      apply curve_lt_of_log_lt x hx.1
        (hx.2.trans (hx₁.1.2.trans
          (hroots.2.2.2.1.trans hroots.2.2.2.2)))
      exact (hmono.1 hxPhysical hx₁.1 hx.2).trans_eq hlog₁
    · intro x hx
      apply (collectiveDrift_sign_iff m mu r a x hmu ha.le
        (hx₁.1.1.trans hx.1)
        (hx.2.trans (hroots.2.2.2.1.trans hroots.2.2.2.2))).2.2
      apply curve_gt_of_log_gt x (hx₁.1.1.trans hx.1)
        (hx.2.trans (hroots.2.2.2.1.trans hroots.2.2.2.2))
      exact hlog₁ ▸ hmono.1 hx₁.1 ⟨hx₁.1.1.trans hx.1, hx.2⟩ hx.1
  · refine ⟨hx₂.1.1, hx₂.1.2, ?_, ?_⟩
    · intro x hx
      have hx0 := hroots.2.2.1.trans hx.1
      have hx1 := hx.2.trans (hx₂.1.2.trans hroots.2.2.2.2)
      have hxPhysical : x ∈ Set.Ioo (spinodalPointMinus (m : ℝ) a)
          (spinodalPointPlus (m : ℝ) a) :=
        ⟨hx.1, hx.2.trans hx₂.1.2⟩
      apply (collectiveDrift_sign_iff m mu r a x hmu ha.le hx0 hx1).2.2
      apply curve_gt_of_log_gt x hx0 hx1
      exact hlog₂ ▸ hmono.2.1 hxPhysical hx₂.1 hx.2
    · intro x hx
      have hx0 := hroots.2.2.1.trans (hx₂.1.1.trans hx.1)
      have hx1 := hx.2.trans hroots.2.2.2.2
      apply (collectiveDrift_sign_iff m mu r a x hmu ha.le hx0 hx1).1.2
      apply curve_lt_of_log_lt x hx0 hx1
      exact (hmono.2.1 hx₂.1 ⟨hx₂.1.1.trans hx.1, hx.2⟩ hx.1).trans_eq hlog₂
  · refine ⟨hx₃.1.1, hx₃.1.2, ?_, ?_⟩
    · intro x hx
      have hx0 := hroots.2.2.1.trans (hroots.2.2.2.1.trans hx.1)
      have hx1 := hx.2.trans hx₃.1.2
      have hxPhysical : x ∈ Set.Ioo (spinodalPointPlus (m : ℝ) a) 1 :=
        ⟨hx.1, hx.2.trans hx₃.1.2⟩
      apply (collectiveDrift_sign_iff m mu r a x hmu ha.le hx0 hx1).1.2
      apply curve_lt_of_log_lt x hx0 hx1
      exact (hmono.2.2 hxPhysical hx₃.1 hx.2).trans_eq hlog₃
    · intro x hx
      have hx0 := hroots.2.2.1.trans
        (hroots.2.2.2.1.trans (hx₃.1.1.trans hx.1))
      apply (collectiveDrift_sign_iff m mu r a x hmu ha.le hx0 hx.2).2.2
      apply curve_gt_of_log_gt x hx0 hx.2
      exact hlog₃ ▸ hmono.2.2 hx₃.1 ⟨hx₃.1.1.trans hx.1, hx.2⟩ hx.1

/-- A real quadratic with positive leading coefficient and two distinct roots
has strictly positive discriminant. -/
theorem quadratic_discriminant_pos_of_two_roots
    (A B x y : ℝ) (hA : 0 < A) (hxy : x < y)
    (hx : A * x ^ 2 - B * x + 1 = 0)
    (hy : A * y ^ 2 - B * y + 1 = 0) :
    0 < B ^ 2 - 4 * A := by
  have hDx : B ^ 2 - 4 * A = (2 * A * x - B) ^ 2 := by
    have hzero : B ^ 2 - 4 * A - (2 * A * x - B) ^ 2 = 0 := by
      calc
        B ^ 2 - 4 * A - (2 * A * x - B) ^ 2 =
          -4 * A * (A * x ^ 2 - B * x + 1) := by ring
        _ = 0 := by rw [hx, mul_zero]
    linarith
  have hDy : B ^ 2 - 4 * A = (2 * A * y - B) ^ 2 := by
    have hzero : B ^ 2 - 4 * A - (2 * A * y - B) ^ 2 = 0 := by
      calc
        B ^ 2 - 4 * A - (2 * A * y - B) ^ 2 =
          -4 * A * (A * y ^ 2 - B * y + 1) := by ring
        _ = 0 := by rw [hy, mul_zero]
    linarith
  have hnonneg : 0 ≤ B ^ 2 - 4 * A := hDx.symm ▸ sq_nonneg _
  by_contra hnot
  have hzero : B ^ 2 - 4 * A = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
  have hxlin : 2 * A * x - B = 0 := sq_eq_zero_iff.mp (hDx ▸ hzero)
  have hylin : 2 * A * y - B = 0 := sq_eq_zero_iff.mp (hDy ▸ hzero)
  have hprod : A * (y - x) = 0 := by nlinarith
  exact (mul_pos hA (sub_pos.mpr hxy)).ne' hprod

/-- A positive-leading-coefficient quadratic with nonpositive discriminant is
strictly positive away from its unique possible double root. -/
theorem quadratic_pos_of_discriminant_nonpos_off_vertex
    (A B z : ℝ) (hA : 0 < A) (hdisc : B ^ 2 - 4 * A ≤ 0)
    (hoff : B ^ 2 - 4 * A < 0 ∨ z ≠ B / (2 * A)) :
    0 < A * z ^ 2 - B * z + 1 := by
  have hid : 4 * A * (A * z ^ 2 - B * z + 1) =
      (2 * A * z - B) ^ 2 - (B ^ 2 - 4 * A) := by ring
  have h4A : 0 < 4 * A := mul_pos (by norm_num) hA
  have hprod : 0 < 4 * A * (A * z ^ 2 - B * z + 1) := by
    rw [hid]
    rcases lt_or_eq_of_le hdisc with hstrict | hdiscZero
    · nlinarith [sq_nonneg (2 * A * z - B)]
    · have hne : z ≠ B / (2 * A) := by
        rcases hoff with hbad | hne
        · exact (hbad.ne hdiscZero).elim
        · exact hne
      have h2A : 2 * A ≠ 0 := (mul_pos (by norm_num) hA).ne'
      have hlin : 2 * A * z - B ≠ 0 := by
        intro hzero
        apply hne
        apply (eq_div_iff h2A).2
        nlinarith
      rw [hdiscZero, sub_zero]
      exact sq_pos_of_ne_zero hlin
  rcases mul_pos_iff.mp hprod with hgood | hbad
  · exact hgood.2
  · exact (not_lt_of_ge h4A.le hbad.1).elim

/-- If the spinodal discriminant is nonpositive, the logarithmic equilibrium
curve is strictly increasing throughout the physical interval.  This includes
the double-root threshold: the derivative may vanish at one point, but the
function remains strictly increasing across it. -/
theorem collectiveLogEquilibriumCurve_strictMono_of_discriminant_nonpos
    (m : ℕ) (a : ℝ) (hm : 2 ≤ m) (ha : 0 < a)
    (hdisc : spinodalDiscriminant (m : ℝ) a ≤ 0) :
    StrictMonoOn (collectiveLogEquilibriumCurve m a) (Set.Ioo 0 1) := by
  let A : ℝ := ((m : ℝ) - 1) * a
  let B : ℝ := ((m : ℝ) - 2) * a
  let c : ℝ := B / (2 * A)
  have hmReal : 1 < (m : ℝ) := by exact_mod_cast hm
  have hA : 0 < A := by
    dsimp only [A]
    exact mul_pos (by linarith) ha
  have hdiscAB : B ^ 2 - 4 * A ≤ 0 := by
    have heq : B ^ 2 - 4 * A = spinodalDiscriminant (m : ℝ) a := by
      dsimp only [A, B]
      unfold spinodalDiscriminant
      ring
    rwa [heq]
  have hsegment (u v : ℝ) (hu : 0 < u) (hv : v < 1) (huv : u < v)
      (havoid : ∀ z, u < z → z < v → z ≠ c) :
      collectiveLogEquilibriumCurve m a u <
        collectiveLogEquilibriumCurve m a v := by
    have hstrict : StrictMonoOn (collectiveLogEquilibriumCurve m a)
        (Set.Icc u v) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro z hz
        have hz0 : 0 < z := hu.trans_le hz.1
        have hz1 : z < 1 := hz.2.trans_lt hv
        exact (hasDerivAt_collectiveLogEquilibriumCurve m a z (by omega)
          hz0.ne' (sub_pos.mpr hz1).ne' (by positivity)).continuousAt.continuousWithinAt
      · intro z hz
        simp only [interior_Icc] at hz
        have hz0 : 0 < z := hu.trans hz.1
        have hz1 : z < 1 := hz.2.trans hv
        rw [(hasDerivAt_collectiveLogEquilibriumCurve m a z (by omega)
          hz0.ne' (sub_pos.mpr hz1).ne' (by positivity)).deriv]
        apply (collectiveLogDerivative_sign m a z ha.le hz0 hz1).1.2
        have hq : 0 < A * z ^ 2 - B * z + 1 :=
          quadratic_pos_of_discriminant_nonpos_off_vertex A B z hA hdiscAB
            (if hd : B ^ 2 - 4 * A < 0 then Or.inl hd
              else Or.inr (by
                exact havoid z hz.1 hz.2))
        simpa [A, B, spinodalCriticalPolynomial] using hq
    exact hstrict (Set.left_mem_Icc.mpr huv.le)
      (Set.right_mem_Icc.mpr huv.le) huv
  intro x hx y hy hxy
  by_cases hyc : y ≤ c
  · exact hsegment x y hx.1 hy.2 hxy (fun z _ hz hzc => by linarith)
  by_cases hcx : c ≤ x
  · exact hsegment x y hx.1 hy.2 hxy (fun z hz _ hzc => by linarith)
  have hxc : x < c := lt_of_not_ge hcx
  have hcy : c < y := lt_of_not_ge hyc
  exact (hsegment x c hx.1 (hcy.trans hy.2) hxc
    (fun z _ hz hzc => by linarith)).trans
      (hsegment c y (hx.1.trans hxc) hy.2 hcy
        (fun z hz _ hzc => by linarith))

/-- In the non-bistable regime every positive rate has exactly one physical
equilibrium. -/
theorem collectiveEquilibriumCurve_unique_of_discriminant_nonpos
    (m : ℕ) (a r : ℝ) (hm : 2 ≤ m) (ha : 0 < a) (hr : 0 < r)
    (hdisc : spinodalDiscriminant (m : ℝ) a ≤ 0) :
    ∃! x, x ∈ Set.Ioo 0 1 ∧ collectiveEquilibriumCurve m a x = r := by
  let f := collectiveLogEquilibriumCurve m a
  have hmono := collectiveLogEquilibriumCurve_strictMono_of_discriminant_nonpos
    m a hm ha hdisc
  have hleft : ∃ x ∈ Set.Ioo 0 (1 / 2 : ℝ), f x < Real.log r := by
    have hev := (tendsto_atBot.1
      (tendsto_collectiveLogEquilibriumCurve_zero m a) (Real.log r - 1)).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    rcases hev.exists with ⟨x, hxBound, hxMem⟩
    exact ⟨x, hxMem, hxBound.trans_lt (by linarith)⟩
  have hright : ∃ y ∈ Set.Ioo (1 / 2 : ℝ) 1, Real.log r < f y := by
    have hev := (tendsto_atTop.1
      (tendsto_collectiveLogEquilibriumCurve_one m a ha) (Real.log r + 1)).and
        (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
    rcases hev.exists with ⟨y, hyBound, hyMem⟩
    exact ⟨y, hyMem, (by linarith : Real.log r < Real.log r + 1).trans_le hyBound⟩
  obtain ⟨x, hx, hxLog⟩ := hleft
  obtain ⟨y, hy, hyLog⟩ := hright
  have hxy : x < y := hx.2.trans hy.1
  have hcont : ContinuousOn f (Set.Icc x y) := by
    intro z hz
    have hz0 : 0 < z := hx.1.trans_le hz.1
    have hz1 : z < 1 := hz.2.trans_lt hy.2
    exact (hasDerivAt_collectiveLogEquilibriumCurve m a z (by omega)
      hz0.ne' (sub_pos.mpr hz1).ne' (by positivity)).continuousAt.continuousWithinAt
  have himage := intermediate_value_Ioo hxy.le hcont
    (show Real.log r ∈ Set.Ioo (f x) (f y) from ⟨hxLog, hyLog⟩)
  rcases himage with ⟨z, hz, hzLog⟩
  have hzPhysical : z ∈ Set.Ioo 0 1 :=
    ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  have hzCurve : collectiveEquilibriumCurve m a z = r :=
    (collectiveEquilibriumCurve_eq_iff_log_eq m a z r ha.le
      hzPhysical.1 hzPhysical.2 hr).2 hzLog
  refine ⟨z, ⟨hzPhysical, hzCurve⟩, ?_⟩
  intro w hw
  apply hmono.injOn hw.1 hzPhysical
  have hwLog := (collectiveEquilibriumCurve_eq_iff_log_eq m a w r ha.le
    hw.1.1 hw.1.2 hr).1 hw.2
  exact hwLog.trans hzLog.symm

/-- Sharp critical-point form of the two-age bistability threshold: the
logarithmic equilibrium curve has two distinct physical critical points iff
the contrast exceeds the displayed threshold. -/
theorem collective_two_critical_points_iff_threshold
    (m : ℕ) (a : ℝ) (hm : 3 ≤ m) (ha : 0 < a) :
    (∃ x y, x ∈ Set.Ioo 0 1 ∧ y ∈ Set.Ioo 0 1 ∧ x < y ∧
      deriv (collectiveLogEquilibriumCurve m a) x = 0 ∧
      deriv (collectiveLogEquilibriumCurve m a) y = 0) ↔
      4 * ((m : ℝ) - 1) / ((m : ℝ) - 2) ^ 2 < a := by
  have hmReal : 2 < (m : ℝ) := by exact_mod_cast hm
  constructor
  · rintro ⟨x, y, hx, hy, hxy, hxcrit, hycrit⟩
    have criticalPolynomial_zero (z : ℝ) (hz : z ∈ Set.Ioo 0 1)
        (hzcrit : deriv (collectiveLogEquilibriumCurve m a) z = 0) :
        spinodalCriticalPolynomial (m : ℝ) a z = 0 := by
      have hden : z * (1 - z) * (1 + a * z) ≠ 0 :=
        (collectiveLogDerivative_denominator_pos a z ha.le hz.1 hz.2).ne'
      rw [(hasDerivAt_collectiveLogEquilibriumCurve m a z (by omega)
        hz.1.ne' (sub_pos.mpr hz.2).ne'
        (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg ha.le hz.1.le)).ne').deriv] at hzcrit
      simpa only [div_eq_zero_iff, hden, or_false] using hzcrit
    have hxpoly := criticalPolynomial_zero x hx hxcrit
    have hypoly := criticalPolynomial_zero y hy hycrit
    have hquad : 0 < (((m : ℝ) - 2) * a) ^ 2 -
        4 * (((m : ℝ) - 1) * a) := by
      apply quadratic_discriminant_pos_of_two_roots
        (((m : ℝ) - 1) * a) (((m : ℝ) - 2) * a) x y
        (mul_pos (by linarith) ha) hxy
      · simpa [spinodalCriticalPolynomial] using hxpoly
      · simpa [spinodalCriticalPolynomial] using hypoly
    have heq : (((m : ℝ) - 2) * a) ^ 2 - 4 * (((m : ℝ) - 1) * a) =
        spinodalDiscriminant (m : ℝ) a := by
      unfold spinodalDiscriminant
      ring
    have hdisc : 0 < spinodalDiscriminant (m : ℝ) a := by rwa [← heq]
    exact (spinodalDiscriminant_pos_iff (m : ℝ) a hmReal ha).1 hdisc
  · intro hthreshold
    have hdisc : 0 < spinodalDiscriminant (m : ℝ) a :=
      (spinodalDiscriminant_pos_iff (m : ℝ) a hmReal ha).2 hthreshold
    have hroots := spinodal_points_are_ordered_unit_roots
      (m : ℝ) a hmReal ha hdisc
    refine ⟨spinodalPointMinus (m : ℝ) a,
      spinodalPointPlus (m : ℝ) a,
      ⟨hroots.2.2.1, hroots.2.2.2.1.trans hroots.2.2.2.2⟩,
      ⟨hroots.2.2.1.trans hroots.2.2.2.1, hroots.2.2.2.2⟩,
      hroots.2.2.2.1, ?_, ?_⟩
    · exact (collectiveLogEquilibriumCurve_critical_iff m a
        (spinodalPointMinus (m : ℝ) a) hm ha hdisc hroots.2.2.1
        (hroots.2.2.2.1.trans hroots.2.2.2.2)).2 (Or.inl rfl)
    · exact (collectiveLogEquilibriumCurve_critical_iff m a
        (spinodalPointPlus (m : ℝ) a) hm ha hdisc
        (hroots.2.2.1.trans hroots.2.2.2.1) hroots.2.2.2.2).2 (Or.inr rfl)

/-- At or below the sharp contrast threshold, every positive rate has a
unique physical equilibrium. -/
theorem collectiveEquilibriumCurve_unique_below_threshold
    (m : ℕ) (a r : ℝ) (hm : 3 ≤ m) (ha : 0 < a) (hr : 0 < r)
    (hbelow : a ≤ 4 * ((m : ℝ) - 1) / ((m : ℝ) - 2) ^ 2) :
    ∃! x, x ∈ Set.Ioo 0 1 ∧ collectiveEquilibriumCurve m a x = r := by
  have hmReal : 2 < (m : ℝ) := by exact_mod_cast hm
  have hdisc : spinodalDiscriminant (m : ℝ) a ≤ 0 := by
    apply le_of_not_gt
    intro hpos
    have hthreshold :=
      (spinodalDiscriminant_pos_iff (m : ℝ) a hmReal ha).1 hpos
    exact (not_lt_of_ge hbelow) hthreshold
  exact collectiveEquilibriumCurve_unique_of_discriminant_nonpos
    m a r (by omega) ha hr hdisc

/-- For `m = 2` the collective equilibrium is unique for every positive
contrast and every positive rate. -/
theorem collectiveEquilibriumCurve_unique_m_two
    (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    ∃! x, x ∈ Set.Ioo 0 1 ∧ collectiveEquilibriumCurve 2 a x = r := by
  have hdisc : spinodalDiscriminant (2 : ℝ) a ≤ 0 := by
    unfold spinodalDiscriminant
    nlinarith
  exact collectiveEquilibriumCurve_unique_of_discriminant_nonpos
    2 a r (by omega) ha hr hdisc

/-- The two-critical-point assertion appearing in the headline bistability
theorem. -/
def HasTwoPhysicalCriticalPoints (m : ℕ) (a : ℝ) : Prop :=
  ∃ x y, x ∈ Set.Ioo 0 1 ∧ y ∈ Set.Ioo 0 1 ∧ x < y ∧
    deriv (collectiveLogEquilibriumCurve m a) x = 0 ∧
    deriv (collectiveLogEquilibriumCurve m a) y = 0

/-- Exactly one equilibrium in each of the three spinodal intervals. -/
def HasExactThreeCollectiveEquilibria (m : ℕ) (a r : ℝ) : Prop :=
  (∃! x, x ∈ Set.Ioo 0 (spinodalPointMinus (m : ℝ) a) ∧
    collectiveEquilibriumCurve m a x = r) ∧
  (∃! x, x ∈ Set.Ioo (spinodalPointMinus (m : ℝ) a)
      (spinodalPointPlus (m : ℝ) a) ∧
    collectiveEquilibriumCurve m a x = r) ∧
  (∃! x, x ∈ Set.Ioo (spinodalPointPlus (m : ℝ) a) 1 ∧
    collectiveEquilibriumCurve m a x = r)

/-- Stable--unstable--stable sign pattern for the three physical
equilibria. -/
def HasCollectiveStabilityPattern
    (m : ℕ) (mu a r : ℝ) : Prop :=
  ∃ x₁ x₂ x₃,
    collectiveEquilibriumCurve m a x₁ = r ∧
    collectiveEquilibriumCurve m a x₂ = r ∧
    collectiveEquilibriumCurve m a x₃ = r ∧
    IsSignStableOn (collectiveDrift m mu r a)
      0 x₁ (spinodalPointMinus (m : ℝ) a) ∧
    IsSignUnstableOn (collectiveDrift m mu r a)
      (spinodalPointMinus (m : ℝ) a) x₂
        (spinodalPointPlus (m : ℝ) a) ∧
    IsSignStableOn (collectiveDrift m mu r a)
      (spinodalPointPlus (m : ℝ) a) x₃ 1

/-- Complete formal version of the manuscript's exact two-age bistability
threshold theorem: sharp threshold, explicit spinodal points and rates,
exactly three equilibria with their stability pattern above threshold, and
unique equilibrium at/below threshold and for `m = 2`. -/
theorem exact_two_age_bistability_threshold
    (m : ℕ) (a : ℝ) (hm : 3 ≤ m) (ha : 0 < a) :
    (HasTwoPhysicalCriticalPoints m a ↔
      4 * ((m : ℝ) - 1) / ((m : ℝ) - 2) ^ 2 < a) ∧
    (∀ _ : 4 * ((m : ℝ) - 1) / ((m : ℝ) - 2) ^ 2 < a,
      (spinodalCriticalPolynomial (m : ℝ) a
          (spinodalPointMinus (m : ℝ) a) = 0 ∧
        spinodalCriticalPolynomial (m : ℝ) a
          (spinodalPointPlus (m : ℝ) a) = 0 ∧
        0 < spinodalPointMinus (m : ℝ) a ∧
        spinodalPointMinus (m : ℝ) a < spinodalPointPlus (m : ℝ) a ∧
        spinodalPointPlus (m : ℝ) a < 1) ∧
      spinodalRateMinus m a < spinodalRatePlus m a ∧
      ∀ mu r, 0 < mu → spinodalRateMinus m a < r →
        r < spinodalRatePlus m a →
        HasExactThreeCollectiveEquilibria m a r ∧
          HasCollectiveStabilityPattern m mu a r) ∧
    (∀ r, 0 < r →
      a ≤ 4 * ((m : ℝ) - 1) / ((m : ℝ) - 2) ^ 2 →
      ∃! x, x ∈ Set.Ioo 0 1 ∧ collectiveEquilibriumCurve m a x = r) ∧
    (∀ r, 0 < r →
      ∃! x, x ∈ Set.Ioo 0 1 ∧ collectiveEquilibriumCurve 2 a x = r) := by
  have hmReal : 2 < (m : ℝ) := by exact_mod_cast hm
  constructor
  · simpa only [HasTwoPhysicalCriticalPoints] using
      collective_two_critical_points_iff_threshold m a hm ha
  constructor
  · intro hcontrast
    have hdisc : 0 < spinodalDiscriminant (m : ℝ) a :=
      (spinodalDiscriminant_pos_iff (m : ℝ) a hmReal ha).2 hcontrast
    refine ⟨spinodal_points_are_ordered_unit_roots
      (m : ℝ) a hmReal ha hdisc, spinodalRate_lt m a hm ha hdisc, ?_⟩
    intro mu r hmu hrMinus hrPlus
    exact ⟨collectiveEquilibriumCurve_exact_three_roots
        m a r hm ha hdisc hrMinus hrPlus,
      collective_three_equilibria_stability
        m mu a r hm hmu ha hdisc hrMinus hrPlus⟩
  constructor
  · intro r hr hbelow
    exact collectiveEquilibriumCurve_unique_below_threshold
      m a r hm ha hr hbelow
  · intro r hr
    exact collectiveEquilibriumCurve_unique_m_two a r ha hr

/-- The threshold stated with the hazard ratio `1+a`. -/
theorem m_three_ratio_threshold (a : ℝ) :
    8 < a ↔ 9 < 1 + a := by
  constructor <;> intro h <;> linarith

/-- Envelope identity used to prove uniqueness of the Maxwell point. -/
theorem maxwell_envelope_strict
    (x₁ x₃ : ℝ) (h : x₁ < x₃) :
    -(x₃ - x₁) < 0 := by linarith

/-- A positive switching barrier gives exponential growth of the memory scale. -/
theorem exp_barrier_pos (d I : ℝ) : 0 < Real.exp (d * I) := Real.exp_pos _

end Renewal
