import Renewal.Additive

/-!
# Large interaction-order selection for the additive limit

The manuscript's large-order theorem has two logically separate parts.
This module proves the compact unique-root selection argument and the
resulting pointwise convergence of the additive survival law.  The remaining
model-specific input is the uniform integral expansion that makes the
limiting rate residual tend to zero.
-/

namespace Renewal

open MeasureTheory Set Filter

/-- Residual of the limiting selected-rate equation
`r ∫ exp (-r t) H(t) dt = 1`. -/
noncomputable def largeOrderRateResidual
    (cumulativeHazard : ℝ → ℝ) (rate : ℝ) : ℝ :=
  rate * (∫ t in Set.Ici (0 : ℝ),
    Real.exp (-rate * t) * cumulativeHazard t) - 1

/-- Finite-order fixed-point functional from the manuscript after writing
the target survival as `exp (-H)`. -/
noncomputable def largeOrderFixedPointValue
    (cumulativeHazard : ℝ → ℝ) (order : ℕ) (rate : ℝ) : ℝ :=
  rate * (∫ t in Set.Ici (0 : ℝ),
    Real.exp (-rate * t) *
      Real.exp (-(cumulativeHazard t - rate * t) / order))

/-- The exponential survival density has unit mass after multiplication by
its positive rate.  Keeping this normalization in the present module makes
the subsequent Taylor expansion independent of a supplied integral
identity. -/
theorem rate_mul_integral_exp_neg_mul_Ici
    (rate : ℝ) (hrate : 0 < rate) :
    rate * (∫ t in Set.Ici (0 : ℝ),
      Real.exp (-(rate * t))) = 1 := by
  rw [integral_Ici_eq_integral_Ioi]
  rw [show (fun t : ℝ => Real.exp (-(rate * t))) =
      fun t => t ^ ((1 : ℝ) - 1) * Real.exp (-(rate * t)) by
    funext t
    norm_num]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hrate]
  norm_num [Real.Gamma_ofNat_eq_factorial]
  field_simp

/-- The first moment of the exponential survival kernel is `rate⁻²`. -/
theorem rate_sq_mul_integral_mul_exp_neg_mul_Ici
    (rate : ℝ) (hrate : 0 < rate) :
    rate ^ 2 * (∫ t in Set.Ici (0 : ℝ),
      t * Real.exp (-(rate * t))) = 1 := by
  rw [integral_Ici_eq_integral_Ioi]
  rw [show (fun t : ℝ => t * Real.exp (-(rate * t))) =
      fun t => t ^ ((2 : ℝ) - 1) * Real.exp (-(rate * t)) by
    funext t
    norm_num [Real.rpow_one]]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hrate]
  norm_num [Real.Gamma_ofNat_eq_factorial]
  field_simp

/-- Integrability of the normalized exponential density, obtained from its
nonzero kernel-checked integral rather than supplied as a hypothesis. -/
theorem integrableOn_rate_mul_exp_neg_mul
    (rate : ℝ) (hrate : 0 < rate) :
    IntegrableOn
      (fun t : ℝ => rate * Real.exp (-rate * t))
      (Set.Ici (0 : ℝ)) := by
  by_contra hnot
  have hzero :
      (∫ t in Set.Ici (0 : ℝ),
        rate * Real.exp (-rate * t)) = 0 :=
    integral_undef hnot
  have hone :
      (∫ t in Set.Ici (0 : ℝ),
        rate * Real.exp (-rate * t)) = 1 := by
    rw [integral_const_mul]
    simpa only [neg_mul] using
      rate_mul_integral_exp_neg_mul_Ici rate hrate
  linarith

/-- Integrability of the first-moment exponential density, again recovered
from its exact nonzero integral. -/
theorem integrableOn_rate_sq_mul_mul_exp_neg_mul
    (rate : ℝ) (hrate : 0 < rate) :
    IntegrableOn
      (fun t : ℝ => rate ^ 2 * t * Real.exp (-rate * t))
      (Set.Ici (0 : ℝ)) := by
  by_contra hnot
  have hzero :
      (∫ t in Set.Ici (0 : ℝ),
        rate ^ 2 * t * Real.exp (-rate * t)) = 0 :=
    integral_undef hnot
  have hone :
      (∫ t in Set.Ici (0 : ℝ),
        rate ^ 2 * t * Real.exp (-rate * t)) = 1 := by
    rw [show (fun t : ℝ =>
        rate ^ 2 * t * Real.exp (-rate * t)) =
        fun t => rate ^ 2 *
          (t * Real.exp (-(rate * t))) by
      funext t
      ring_nf]
    rw [integral_const_mul]
    exact rate_sq_mul_integral_mul_exp_neg_mul_Ici rate hrate
  linarith

/-- A genuine finite-order fixed-point equation forces the corresponding
integrand to be integrable: otherwise Lean's Bochner integral is defined
to be zero, contradicting the value one. -/
theorem integrableOn_largeOrderFixedPointIntegrand_of_eq_one
    (cumulativeHazard : ℝ → ℝ) (order : ℕ) (rate : ℝ)
    (hfixed :
      largeOrderFixedPointValue cumulativeHazard order rate = 1) :
    IntegrableOn
      (fun t : ℝ =>
        rate * Real.exp (-rate * t) *
          Real.exp
            ((rate * t - cumulativeHazard t) / (order : ℝ)))
      (Set.Ici (0 : ℝ)) := by
  have hbase :
      IntegrableOn
        (fun t : ℝ =>
          Real.exp (-rate * t) *
            Real.exp
              (-(cumulativeHazard t - rate * t) / (order : ℝ)))
        (Set.Ici (0 : ℝ)) := by
    by_contra hnot
    have hzero :
        (∫ t in Set.Ici (0 : ℝ),
          Real.exp (-rate * t) *
            Real.exp
              (-(cumulativeHazard t - rate * t) / (order : ℝ))) = 0 :=
      integral_undef hnot
    unfold largeOrderFixedPointValue at hfixed
    rw [hzero, mul_zero] at hfixed
    norm_num at hfixed
  have hscaled := hbase.const_mul rate
  apply hscaled.congr
  filter_upwards with t
  rw [mul_assoc]
  congr 2
  ring_nf

/-- Lower-rate Laplace domination controls the hazard term uniformly over a
compact positive rate interval. -/
theorem integrableOn_rate_mul_exp_mul_hazard_of_lower_domination
    (cumulativeHazard : ℝ → ℝ) (rate lower upper : ℝ)
    (hlower : 0 ≤ lower)
    (hrate : rate ∈ Set.Icc lower upper)
    (hhazard : Measurable cumulativeHazard)
    (hdominated : IntegrableOn
      (fun t : ℝ =>
        Real.exp (-lower * t) * |cumulativeHazard t|)
      (Set.Ici (0 : ℝ))) :
    IntegrableOn
      (fun t : ℝ =>
        rate * Real.exp (-rate * t) * cumulativeHazard t)
      (Set.Ici (0 : ℝ)) := by
  have hupper : 0 ≤ upper := hlower.trans hrate.1 |>.trans hrate.2
  apply (hdominated.const_mul upper).mono'
  · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (hlower.trans hrate.1),
      abs_of_pos (Real.exp_pos _)]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mul_le_mul hrate.2
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg hrate.1) ht
    · exact (Real.exp_pos _).le
    · exact hupper

/-- First-order exponential remainder at scale `n + 1`. -/
noncomputable def scaledExpLinearizationError
    (n : ℕ) (z : ℝ) : ℝ :=
  (n + 1 : ℝ) *
      (Real.exp (z / (n + 1 : ℝ)) - 1) - z

/-- A global real first-order exponential remainder estimate, obtained from
Mathlib's complex exponential-series tail bound. -/
theorem abs_exp_sub_one_sub_id_le_sq_mul_exp_abs (x : ℝ) :
    |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  have h :=
    Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  norm_num [Finset.sum_range_succ] at h
  have heq :
      Complex.exp (x : ℂ) - (1 + (x : ℂ)) =
        ((Real.exp x - 1 - x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]
    push_cast
    ring
  rw [heq, Complex.norm_real] at h
  simpa [Real.norm_eq_abs, pow_two] using h

/-- On the negative half-line the scaled exponential remainder is bounded
linearly, uniformly in the interaction order. -/
theorem abs_scaledExpLinearizationError_le_abs_of_nonpos
    (n : ℕ) (z : ℝ) (hz : z ≤ 0) :
    |scaledExpLinearizationError n z| ≤ |z| := by
  have hq : 0 < (n + 1 : ℝ) := by positivity
  have hu : z / (n + 1 : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hz hq.le
  have hexpUpper :
      Real.exp (z / (n + 1 : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr hu
  have hupper :
      scaledExpLinearizationError n z ≤ -z := by
    unfold scaledExpLinearizationError
    have := mul_nonpos_of_nonneg_of_nonpos hq.le
      (sub_nonpos.mpr hexpUpper)
    linarith
  have hlower : 0 ≤ scaledExpLinearizationError n z := by
    have hexpLower :=
      Real.add_one_le_exp (z / (n + 1 : ℝ))
    have hmul := mul_le_mul_of_nonneg_left hexpLower hq.le
    have hcancel :
        (n + 1 : ℝ) * (z / (n + 1 : ℝ)) = z := by
      field_simp
    unfold scaledExpLinearizationError
    rw [mul_add, mul_one, hcancel] at hmul
    linarith
  rw [abs_of_nonneg hlower, abs_of_nonpos hz]
  exact hupper

/-- On the positive half-line, the global exponential-series tail gives
the usual quadratic remainder with its exact scaled exponential factor. -/
theorem abs_scaledExpLinearizationError_le_sq_div_mul_exp_of_nonneg
    (n : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    |scaledExpLinearizationError n z| ≤
      z ^ 2 / (n + 1 : ℝ) *
        Real.exp (z / (n + 1 : ℝ)) := by
  have hq : 0 < (n + 1 : ℝ) := by positivity
  have hu : 0 ≤ z / (n + 1 : ℝ) :=
    div_nonneg hz hq.le
  have hglobal :=
    abs_exp_sub_one_sub_id_le_sq_mul_exp_abs
      (z / (n + 1 : ℝ))
  have hid :
      scaledExpLinearizationError n z =
        (n + 1 : ℝ) *
          (Real.exp (z / (n + 1 : ℝ)) - 1 -
            z / (n + 1 : ℝ)) := by
    unfold scaledExpLinearizationError
    field_simp
  rw [hid, abs_mul, abs_of_pos hq]
  calc
    (n + 1 : ℝ) *
        |Real.exp (z / (n + 1 : ℝ)) - 1 -
          z / (n + 1 : ℝ)| ≤
      (n + 1 : ℝ) *
        ((z / (n + 1 : ℝ)) ^ 2 *
          Real.exp |z / (n + 1 : ℝ)|) := by
        gcongr
    _ = z ^ 2 / (n + 1 : ℝ) *
        Real.exp (z / (n + 1 : ℝ)) := by
      rw [abs_of_nonneg hu]
      field_simp

/-- Quantitative first-order exponential remainder whenever the scaled
argument lies in the unit interval. -/
theorem abs_scaledExpLinearizationError_le
    (n : ℕ) (z : ℝ) (hz : |z| ≤ (n + 1 : ℝ)) :
    |scaledExpLinearizationError n z| ≤
      z ^ 2 / (n + 1 : ℝ) := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hscaled : |z / (n + 1 : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hn]
    exact (div_le_one hn).2 hz
  have hexp :=
    Real.abs_exp_sub_one_sub_id_le hscaled
  have hid :
      scaledExpLinearizationError n z =
        (n + 1 : ℝ) *
          (Real.exp (z / (n + 1 : ℝ)) - 1 -
            z / (n + 1 : ℝ)) := by
    unfold scaledExpLinearizationError
    field_simp
  rw [hid, abs_mul, abs_of_pos hn]
  calc
    (n + 1 : ℝ) *
        |Real.exp (z / (n + 1 : ℝ)) - 1 -
          z / (n + 1 : ℝ)| ≤
      (n + 1 : ℝ) * (z / (n + 1 : ℝ)) ^ 2 := by
        gcongr
    _ = z ^ 2 / (n + 1 : ℝ) := by
      field_simp

/-- Uniform first-order exponential linearization for any bounded sequence
of arguments.  This is the pointwise Taylor estimate used inside the
large-order dominated-convergence proof. -/
theorem scaledExpLinearizationError_tendsto_zero_of_bounded
    (z : ℕ → ℝ) (C : ℝ)
    (hz : ∀ n, |z n| ≤ C) :
    Tendsto (fun n => scaledExpLinearizationError n (z n))
      atTop (nhds 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have heventually : ∀ᶠ n : ℕ in atTop, C ≤ (n + 1 : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hbound : ∀ᶠ n : ℕ in atTop,
      |scaledExpLinearizationError n (z n)| ≤
        C ^ 2 / (n + 1 : ℝ) := by
    filter_upwards [heventually] with n hn
    calc
      |scaledExpLinearizationError n (z n)| ≤
          (z n) ^ 2 / (n + 1 : ℝ) :=
        abs_scaledExpLinearizationError_le n (z n) ((hz n).trans hn)
      _ ≤ C ^ 2 / (n + 1 : ℝ) := by
        have hsquare :=
          mul_self_le_mul_self (abs_nonneg (z n)) (hz n)
        exact div_le_div_of_nonneg_right
          (by simpa [pow_two] using hsquare)
          (by positivity)
  have hright :
      Tendsto (fun n : ℕ => C ^ 2 / (n + 1 : ℝ))
        atTop (nhds 0) := by
    have hinv :
        Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ))
          atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  apply squeeze_zero_norm'
  · simpa only [Real.norm_eq_abs] using hbound
  · exact hright

/-- Taylor-error integrand appearing after the finite-order fixed-point
equation is expanded around interaction order infinity. -/
noncomputable def largeOrderTaylorErrorIntegrand
    (cumulativeHazard : ℝ → ℝ) (rates : ℕ → ℝ)
    (n : ℕ) (t : ℝ) : ℝ :=
  rates n * Real.exp (-rates n * t) *
    scaledExpLinearizationError n
      (rates n * t - cumulativeHazard t)

/-- Exact pointwise algebra behind the large-order Taylor expansion. -/
theorem largeOrderTaylorErrorIntegrand_eq
    (cumulativeHazard : ℝ → ℝ) (rates : ℕ → ℝ)
    (n : ℕ) (t : ℝ) :
    largeOrderTaylorErrorIntegrand cumulativeHazard rates n t =
      (n + 1 : ℝ) *
        (rates n * Real.exp (-rates n * t) *
            Real.exp
              ((rates n * t - cumulativeHazard t) / (n + 1 : ℝ)) -
          rates n * Real.exp (-rates n * t)) -
        (rates n ^ 2 * t * Real.exp (-rates n * t) -
          rates n * Real.exp (-rates n * t) *
            cumulativeHazard t) := by
  unfold largeOrderTaylorErrorIntegrand
    scaledExpLinearizationError
  ring

/-- For compactly bounded positive rates, the Taylor-error integrand tends
pointwise to zero. -/
theorem largeOrderTaylorErrorIntegrand_tendsto_zero
    (cumulativeHazard : ℝ → ℝ) (rates : ℕ → ℝ)
    (lower upper t : ℝ)
    (hlower : 0 ≤ lower)
    (hrates : ∀ n, rates n ∈ Set.Icc lower upper) :
    Tendsto
      (fun n =>
        largeOrderTaylorErrorIntegrand cumulativeHazard rates n t)
      atTop (nhds 0) := by
  let z : ℕ → ℝ := fun n =>
    rates n * t - cumulativeHazard t
  let C : ℝ := upper * |t| + |cumulativeHazard t|
  have hupperNonneg : 0 ≤ upper :=
    hlower.trans (hrates 0).1 |>.trans (hrates 0).2
  have hz : ∀ n, |z n| ≤ C := by
    intro n
    calc
      |z n| ≤ |rates n * t| + |cumulativeHazard t| := abs_sub _ _
      _ = |rates n| * |t| + |cumulativeHazard t| := by
        rw [abs_mul]
      _ = rates n * |t| + |cumulativeHazard t| := by
        rw [abs_of_nonneg (hlower.trans (hrates n).1)]
      _ ≤ upper * |t| + |cumulativeHazard t| := by
        gcongr
        exact (hrates n).2
      _ = C := rfl
  have herror :
      Tendsto
        (fun n => scaledExpLinearizationError n (z n))
        atTop (nhds 0) :=
    scaledExpLinearizationError_tendsto_zero_of_bounded z C hz
  let B : ℝ := upper * Real.exp (upper * |t|)
  have hB : 0 ≤ B := mul_nonneg hupperNonneg (Real.exp_pos _).le
  have hfactor : ∀ n,
      |rates n * Real.exp (-rates n * t)| ≤ B := by
    intro n
    rw [abs_mul, abs_of_nonneg (hlower.trans (hrates n).1),
      abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul (hrates n).2
    · apply Real.exp_le_exp.mpr
      calc
        -rates n * t = -(rates n * t) := by ring
        _ ≤ |rates n * t| := neg_le_abs _
        _ = rates n * |t| := by
          rw [abs_mul, abs_of_nonneg (hlower.trans (hrates n).1)]
        _ ≤ upper * |t| := by
          gcongr
          exact (hrates n).2
    · exact (Real.exp_pos _).le
    · exact hupperNonneg
  apply squeeze_zero_norm'
  · exact Filter.Eventually.of_forall fun n => by
      unfold largeOrderTaylorErrorIntegrand
      change
        |rates n * Real.exp (-rates n * t) *
            scaledExpLinearizationError n (z n)| ≤
          B * |scaledExpLinearizationError n (z n)|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hfactor n) (abs_nonneg _)
  · have :=
      Tendsto.const_mul B
        (show Tendsto
          (fun n => |scaledExpLinearizationError n (z n)|)
          atTop (nhds 0) from
            by simpa [Function.comp_def] using
              continuous_abs.continuousAt.tendsto.comp herror)
    simpa using this

/-- A concrete majorant for the large-order Taylor error.  Its first term
handles negative linearized arguments using the manuscript's quadratic
Laplace domination; its second term handles positive arguments using the
extra exponential decay available from every order at least two. -/
noncomputable def largeOrderTaylorDominating
    (cumulativeHazard : ℝ → ℝ) (lower upper t : ℝ) : ℝ :=
  upper * Real.exp (-lower * t) *
      (upper * t + cumulativeHazard t) +
    upper ^ 3 * t ^ 2 *
      Real.exp (-((lower / 2) * t))

/-- A quadratic polynomial times a positive exponential tail is integrable
on the nonnegative half-line. -/
theorem integrableOn_sq_mul_exp_neg_mul_Ici
    (rate : ℝ) (hrate : 0 < rate) :
    IntegrableOn
      (fun t : ℝ => t ^ 2 * Real.exp (-(rate * t)))
      (Set.Ici (0 : ℝ)) := by
  by_contra hnot
  have hzero :
      (∫ t in Set.Ici (0 : ℝ),
        t ^ 2 * Real.exp (-(rate * t))) = 0 :=
    integral_undef hnot
  have hvalue :
      (∫ t in Set.Ici (0 : ℝ),
        t ^ 2 * Real.exp (-(rate * t))) =
        (1 / rate) ^ (3 : ℝ) * Real.Gamma 3 := by
    rw [integral_Ici_eq_integral_Ioi]
    rw [show (fun t : ℝ =>
        t ^ 2 * Real.exp (-(rate * t))) =
        fun t =>
          t ^ ((3 : ℝ) - 1) * Real.exp (-(rate * t)) by
      funext t
      norm_num [Real.rpow_two]]
    exact Real.integral_rpow_mul_exp_neg_mul_Ioi
      (by norm_num) hrate
  have hpositive :
      0 < (1 / rate) ^ (3 : ℝ) * Real.Gamma 3 := by
    positivity
  rw [hzero] at hvalue
  linarith

/-- The manuscript's single quadratic Laplace-domination hypothesis makes
the explicit Taylor majorant integrable. -/
theorem integrableOn_largeOrderTaylorDominating
    (cumulativeHazard : ℝ → ℝ) (lower upper : ℝ)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hhazard : Measurable cumulativeHazard)
    (hhazardNonneg : ∀ t ∈ Set.Ici (0 : ℝ),
      0 ≤ cumulativeHazard t)
    (hdominated : IntegrableOn
      (fun t : ℝ =>
        Real.exp (-lower * t) *
          (1 + cumulativeHazard t ^ 2 + t ^ 2))
      (Set.Ici (0 : ℝ))) :
    IntegrableOn
      (largeOrderTaylorDominating
        cumulativeHazard lower upper)
      (Set.Ici (0 : ℝ)) := by
  have hlowerNonneg : 0 ≤ lower := hlower.le
  have hupperNonneg : 0 ≤ upper :=
    hlowerNonneg.trans hupper
  have hfirst :
      IntegrableOn
        (fun t : ℝ =>
          upper * Real.exp (-lower * t) *
            (upper * t + cumulativeHazard t))
        (Set.Ici (0 : ℝ)) := by
    apply
      (hdominated.const_mul (upper * (upper + 1))).mono'
    · fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have htNonneg : 0 ≤ t := ht
      have hHNonneg : 0 ≤ cumulativeHazard t :=
        hhazardNonneg t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg hupperNonneg,
        abs_of_pos (Real.exp_pos _),
        abs_of_nonneg
          (add_nonneg (mul_nonneg hupperNonneg htNonneg) hHNonneg)]
      have htLinear : t ≤ 1 + t ^ 2 := by
        nlinarith [sq_nonneg (t - 1 / 2)]
      have hHLinear :
          cumulativeHazard t ≤ 1 + cumulativeHazard t ^ 2 := by
        nlinarith [sq_nonneg (cumulativeHazard t - 1 / 2)]
      have hinner :
          upper * t + cumulativeHazard t ≤
            (upper + 1) *
              (1 + cumulativeHazard t ^ 2 + t ^ 2) := by
        calc
          upper * t + cumulativeHazard t ≤
              upper * (1 + t ^ 2) +
                (1 + cumulativeHazard t ^ 2) :=
            add_le_add
              (mul_le_mul_of_nonneg_left htLinear hupperNonneg)
              hHLinear
          _ ≤ upper * (1 + cumulativeHazard t ^ 2 + t ^ 2) +
                (1 + cumulativeHazard t ^ 2 + t ^ 2) := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_left _ hupperNonneg
              nlinarith [sq_nonneg (cumulativeHazard t)]
            · nlinarith [sq_nonneg t]
          _ = (upper + 1) *
              (1 + cumulativeHazard t ^ 2 + t ^ 2) := by ring
      have hpoly :
          upper * (upper * t + cumulativeHazard t) ≤
            upper * (upper + 1) *
              (1 + cumulativeHazard t ^ 2 + t ^ 2) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hinner hupperNonneg
      calc
        upper * Real.exp (-lower * t) *
            (upper * t + cumulativeHazard t) =
          Real.exp (-lower * t) *
            (upper * (upper * t + cumulativeHazard t)) := by ring
        _ ≤ Real.exp (-lower * t) *
            (upper * (upper + 1) *
              (1 + cumulativeHazard t ^ 2 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
        _ = upper * (upper + 1) *
            (Real.exp (-lower * t) *
              (1 + cumulativeHazard t ^ 2 + t ^ 2)) := by ring
  have hsecond :
      IntegrableOn
        (fun t : ℝ =>
          upper ^ 3 * t ^ 2 *
            Real.exp (-((lower / 2) * t)))
        (Set.Ici (0 : ℝ)) := by
    have htail :=
      (integrableOn_sq_mul_exp_neg_mul_Ici
        (lower / 2) (by positivity)).const_mul (upper ^ 3)
    apply htail.congr
    filter_upwards with t
    ring
  exact hfirst.add hsecond

/-- Quadratic Laplace domination implies the linear absolute-hazard
domination used to make the limiting residual continuous. -/
theorem integrableOn_exp_mul_abs_hazard_of_quadratic_domination
    (cumulativeHazard : ℝ → ℝ) (lower : ℝ)
    (hhazard : Measurable cumulativeHazard)
    (hdominated : IntegrableOn
      (fun t : ℝ =>
        Real.exp (-lower * t) *
          (1 + cumulativeHazard t ^ 2 + t ^ 2))
      (Set.Ici (0 : ℝ))) :
    IntegrableOn
      (fun t : ℝ =>
        Real.exp (-lower * t) * |cumulativeHazard t|)
      (Set.Ici (0 : ℝ)) := by
  apply hdominated.mono'
  · fun_prop
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_abs]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hAbs :
        |cumulativeHazard t| ≤
          1 + cumulativeHazard t ^ 2 := by
      by_cases hsmall : |cumulativeHazard t| ≤ 1
      · exact hsmall.trans (le_add_of_nonneg_right (sq_nonneg _))
      · have hone : 1 ≤ |cumulativeHazard t| :=
          le_of_not_ge hsmall
        have hsq :
            |cumulativeHazard t| ≤
              |cumulativeHazard t| * |cumulativeHazard t| := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hone
              (abs_nonneg (cumulativeHazard t))
        have hsq' :
            |cumulativeHazard t| ≤
              |cumulativeHazard t| ^ 2 := by
          simpa only [pow_two] using hsq
        rw [sq_abs] at hsq'
        exact hsq'.trans (le_add_of_nonneg_left zero_le_one)
    calc
      |cumulativeHazard t| ≤
          1 + cumulativeHazard t ^ 2 := hAbs
      _ ≤ 1 + cumulativeHazard t ^ 2 + t ^ 2 := by
        exact le_add_of_nonneg_right (sq_nonneg t)

/-- The explicit majorant bounds every Taylor-error integrand from
interaction order two onward. -/
theorem norm_largeOrderTaylorErrorIntegrand_le_dominating
    (cumulativeHazard : ℝ → ℝ) (rates : ℕ → ℝ)
    (lower upper : ℝ) (n : ℕ) (t : ℝ)
    (hlower : 0 < lower)
    (hrates : ∀ k, rates k ∈ Set.Icc lower upper)
    (hn : 1 ≤ n) (ht : t ∈ Set.Ici (0 : ℝ))
    (hhazardNonneg : 0 ≤ cumulativeHazard t) :
    ‖largeOrderTaylorErrorIntegrand
        cumulativeHazard rates n t‖ ≤
      largeOrderTaylorDominating
        cumulativeHazard lower upper t := by
  let rate := rates n
  let z := rate * t - cumulativeHazard t
  have hrate : rate ∈ Set.Icc lower upper := hrates n
  have hlowerNonneg : 0 ≤ lower := hlower.le
  have hrateNonneg : 0 ≤ rate :=
    hlowerNonneg.trans hrate.1
  have hupperNonneg : 0 ≤ upper :=
    hrateNonneg.trans hrate.2
  have htNonneg : 0 ≤ t := ht
  have hrtNonneg : 0 ≤ rate * t :=
    mul_nonneg hrateNonneg htNonneg
  have hfactor :
      rate * Real.exp (-rate * t) ≤
        upper * Real.exp (-lower * t) := by
    apply mul_le_mul hrate.2
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg hrate.1) htNonneg
    · exact (Real.exp_pos _).le
    · exact hupperNonneg
  rw [Real.norm_eq_abs]
  unfold largeOrderTaylorErrorIntegrand
  change
    |rate * Real.exp (-rate * t) *
        scaledExpLinearizationError n z| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg hrateNonneg,
    abs_of_pos (Real.exp_pos _)]
  by_cases hz : z ≤ 0
  · have hzabs :
        |z| ≤ upper * t + cumulativeHazard t := by
      calc
        |z| ≤ |rate * t| + |cumulativeHazard t| := by
          exact abs_sub _ _
        _ = rate * t + cumulativeHazard t := by
          rw [abs_of_nonneg hrtNonneg,
            abs_of_nonneg hhazardNonneg]
        _ ≤ upper * t + cumulativeHazard t := by
          gcongr
          exact hrate.2
    have hlinear :=
      abs_scaledExpLinearizationError_le_abs_of_nonpos n z hz
    have hmain :
        rate * Real.exp (-rate * t) *
            |scaledExpLinearizationError n z| ≤
          upper * Real.exp (-lower * t) *
            (upper * t + cumulativeHazard t) := by
      exact mul_le_mul hfactor (hlinear.trans hzabs)
        (abs_nonneg _) (by positivity)
    unfold largeOrderTaylorDominating
    exact hmain.trans
      (le_add_of_nonneg_right (by positivity))
  · have hzNonneg : 0 ≤ z := le_of_not_ge hz
    have hzRate : z ≤ rate * t := by
      dsimp [z]
      linarith
    have hzUpper : z ≤ upper * t :=
      hzRate.trans
        (mul_le_mul_of_nonneg_right hrate.2 htNonneg)
    have hzSq :
        z ^ 2 ≤ (upper * t) ^ 2 := by
      nlinarith
    have hqOne : (1 : ℝ) ≤ (n + 1 : ℝ) := by
      norm_num
    have hqPos : 0 < (n + 1 : ℝ) := by positivity
    have hzDiv :
        z ^ 2 / (n + 1 : ℝ) ≤ z ^ 2 := by
      exact (div_le_self (sq_nonneg z) hqOne)
    have hcoef :
        rate * (z ^ 2 / (n + 1 : ℝ)) ≤
          upper ^ 3 * t ^ 2 := by
      calc
        rate * (z ^ 2 / (n + 1 : ℝ)) ≤
            upper * (z ^ 2 / (n + 1 : ℝ)) := by
          gcongr
          exact hrate.2
        _ ≤ upper * z ^ 2 :=
          mul_le_mul_of_nonneg_left hzDiv hupperNonneg
        _ ≤ upper * (upper * t) ^ 2 :=
          mul_le_mul_of_nonneg_left hzSq hupperNonneg
        _ = upper ^ 3 * t ^ 2 := by ring
    have hqTwo : (2 : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hn 1
    have hinv :
        1 / (n + 1 : ℝ) ≤ (1 / 2 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hqTwo
    have hzHalf :
        z / (n + 1 : ℝ) ≤ rate * t / 2 := by
      calc
        z / (n + 1 : ℝ) ≤
            (rate * t) / (n + 1 : ℝ) :=
          div_le_div_of_nonneg_right hzRate hqPos.le
        _ = (rate * t) * (1 / (n + 1 : ℝ)) := by
          simp only [div_eq_mul_inv, one_mul]
        _ ≤ (rate * t) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hinv hrtNonneg
        _ = rate * t / 2 := by ring
    have hlowerRate :
        lower * t ≤ rate * t :=
      mul_le_mul_of_nonneg_right hrate.1 htNonneg
    have hexponent :
        -rate * t + z / (n + 1 : ℝ) ≤
          -((lower / 2) * t) := by
      nlinarith
    have hexponential :
        Real.exp (-rate * t) *
            Real.exp (z / (n + 1 : ℝ)) ≤
          Real.exp (-((lower / 2) * t)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hexponent
    have hquadratic :=
      abs_scaledExpLinearizationError_le_sq_div_mul_exp_of_nonneg
        n z hzNonneg
    have hmain :
        rate * Real.exp (-rate * t) *
            |scaledExpLinearizationError n z| ≤
          upper ^ 3 * t ^ 2 *
            Real.exp (-((lower / 2) * t)) := by
      calc
        rate * Real.exp (-rate * t) *
            |scaledExpLinearizationError n z| ≤
          rate * Real.exp (-rate * t) *
            (z ^ 2 / (n + 1 : ℝ) *
              Real.exp (z / (n + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hquadratic
              (mul_nonneg hrateNonneg (Real.exp_pos _).le)
        _ = (rate * (z ^ 2 / (n + 1 : ℝ))) *
            (Real.exp (-rate * t) *
              Real.exp (z / (n + 1 : ℝ))) := by ring
        _ ≤ upper ^ 3 * t ^ 2 *
            Real.exp (-((lower / 2) * t)) :=
          mul_le_mul hcoef hexponential
            (by positivity) (by positivity)
    unfold largeOrderTaylorDominating
    exact hmain.trans
      (le_add_of_nonneg_left (by positivity))

/-- Dominated convergence for the large-order Taylor-error integral.  The
remaining domination inequality is now a concrete pointwise estimate rather
than an assumed asymptotic expansion of the fixed-point functional. -/
theorem integral_largeOrderTaylorErrorIntegrand_tendsto_zero
    (cumulativeHazard : ℝ → ℝ) (rates : ℕ → ℝ)
    (lower upper : ℝ)
    (hlower : 0 ≤ lower)
    (hrates : ∀ n, rates n ∈ Set.Icc lower upper)
    (hhazard : Measurable cumulativeHazard)
    (dominating : ℝ → ℝ)
    (hdominating : IntegrableOn dominating (Set.Ici (0 : ℝ)))
    (hbound : ∀ᶠ n : ℕ in atTop,
      ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        ‖largeOrderTaylorErrorIntegrand
          cumulativeHazard rates n t‖ ≤ dominating t) :
    Tendsto
      (fun n =>
        ∫ t in Set.Ici (0 : ℝ),
          largeOrderTaylorErrorIntegrand cumulativeHazard rates n t)
      atTop (nhds 0) := by
  have hlimit :
      Tendsto
        (fun n =>
          ∫ t in Set.Ici (0 : ℝ),
            largeOrderTaylorErrorIntegrand cumulativeHazard rates n t)
        atTop
        (nhds (∫ _t in Set.Ici (0 : ℝ), (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ici (0 : ℝ))) dominating
    · exact Filter.Eventually.of_forall fun n => by
        have hmeasurable :
            Measurable
              (largeOrderTaylorErrorIntegrand cumulativeHazard rates n) := by
          unfold largeOrderTaylorErrorIntegrand
            scaledExpLinearizationError
          fun_prop
        exact hmeasurable.aestronglyMeasurable
    · exact hbound
    · exact hdominating
    · filter_upwards with t
      exact largeOrderTaylorErrorIntegrand_tendsto_zero
        cumulativeHazard rates lower upper t hlower hrates
  simpa using hlimit

/-- Integrating the pointwise Taylor identity gives exactly the expansion
used in the manuscript.  The two elementary exponential moments remove
all normalization terms, so the right-hand side is the finite-order
fixed-point residual minus the limiting rate residual. -/
theorem integral_largeOrderTaylorErrorIntegrand_eq_expansion
    (cumulativeHazard : ℝ → ℝ) (rate : ℝ) (n : ℕ)
    (hrate : 0 < rate)
    (hfinite :
      IntegrableOn
        (fun t : ℝ =>
          rate * Real.exp (-rate * t) *
            Real.exp
              ((rate * t - cumulativeHazard t) / (n + 1 : ℝ)))
        (Set.Ici (0 : ℝ)))
    (hbase :
      IntegrableOn
        (fun t : ℝ => rate * Real.exp (-rate * t))
        (Set.Ici (0 : ℝ)))
    (hmoment :
      IntegrableOn
        (fun t : ℝ => rate ^ 2 * t * Real.exp (-rate * t))
        (Set.Ici (0 : ℝ)))
    (hhazard :
      IntegrableOn
        (fun t : ℝ =>
          rate * Real.exp (-rate * t) * cumulativeHazard t)
        (Set.Ici (0 : ℝ))) :
    (∫ t in Set.Ici (0 : ℝ),
        largeOrderTaylorErrorIntegrand
          cumulativeHazard (fun _ => rate) n t) =
      (n + 1 : ℝ) *
          (largeOrderFixedPointValue cumulativeHazard (n + 1) rate - 1) -
        (1 - rate * (∫ t in Set.Ici (0 : ℝ),
          Real.exp (-rate * t) * cumulativeHazard t)) := by
  rw [setIntegral_congr_fun measurableSet_Ici
    (fun t _ => largeOrderTaylorErrorIntegrand_eq
      cumulativeHazard (fun _ => rate) n t)]
  have houter :
      (∫ t in Set.Ici (0 : ℝ),
          (n + 1 : ℝ) *
              (rate * Real.exp (-rate * t) *
                  Real.exp
                    ((rate * t - cumulativeHazard t) / (n + 1 : ℝ)) -
                rate * Real.exp (-rate * t)) -
            (rate ^ 2 * t * Real.exp (-rate * t) -
              rate * Real.exp (-rate * t) * cumulativeHazard t)) =
        (∫ t in Set.Ici (0 : ℝ),
          (n + 1 : ℝ) *
            (rate * Real.exp (-rate * t) *
                Real.exp
                  ((rate * t - cumulativeHazard t) / (n + 1 : ℝ)) -
              rate * Real.exp (-rate * t))) -
        (∫ t in Set.Ici (0 : ℝ),
          rate ^ 2 * t * Real.exp (-rate * t) -
            rate * Real.exp (-rate * t) * cumulativeHazard t) := by
    apply integral_sub
    · exact (hfinite.sub hbase).const_mul (n + 1 : ℝ)
    · exact hmoment.sub hhazard
  rw [houter]
  rw [integral_const_mul, integral_sub hfinite hbase,
    integral_sub hmoment hhazard]
  rw [show (∫ t in Set.Ici (0 : ℝ),
      rate * Real.exp (-rate * t) *
        Real.exp ((rate * t - cumulativeHazard t) / (n + 1 : ℝ))) =
      largeOrderFixedPointValue cumulativeHazard (n + 1) rate by
    unfold largeOrderFixedPointValue
    rw [show (fun t : ℝ =>
        rate * Real.exp (-rate * t) *
          Real.exp ((rate * t - cumulativeHazard t) / (n + 1 : ℝ))) =
        fun t =>
          rate * (Real.exp (-rate * t) *
            Real.exp ((rate * t - cumulativeHazard t) / (n + 1 : ℝ))) by
      funext t
      ring]
    rw [integral_const_mul]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    norm_num [Nat.cast_add, Nat.cast_one]]
  rw [show (∫ t in Set.Ici (0 : ℝ),
      rate * Real.exp (-rate * t)) = 1 by
    rw [integral_const_mul]
    simpa only [neg_mul] using
      rate_mul_integral_exp_neg_mul_Ici rate hrate]
  rw [show (∫ t in Set.Ici (0 : ℝ),
      rate ^ 2 * t * Real.exp (-rate * t)) = 1 by
    rw [show (fun t : ℝ => rate ^ 2 * t * Real.exp (-rate * t)) =
        fun t => rate ^ 2 * (t * Real.exp (-(rate * t))) by
      funext t
      ring_nf]
    rw [integral_const_mul]
    exact rate_sq_mul_integral_mul_exp_neg_mul_Ici rate hrate]
  rw [show (∫ t in Set.Ici (0 : ℝ),
      rate * Real.exp (-rate * t) * cumulativeHazard t) =
      rate * (∫ t in Set.Ici (0 : ℝ),
        Real.exp (-rate * t) * cumulativeHazard t) by
    rw [show (fun t : ℝ =>
        rate * Real.exp (-rate * t) * cumulativeHazard t) =
        fun t => rate *
          (Real.exp (-rate * t) * cumulativeHazard t) by
      funext t
      ring]
    rw [integral_const_mul]]

/-- A dominated Taylor remainder implies the manuscript's uniform
first-order expansion.  Unlike
`largeOrderRateResidual_tendsto_zero_of_expansion`, this theorem does not
assume that expansion: it derives it from the pointwise Taylor identity,
integrable component terms, and dominated convergence. -/
theorem largeOrderExpansion_tendsto_zero_of_taylor_domination
    (cumulativeHazard : ℝ → ℝ) (rates : ℕ → ℝ)
    (lower upper : ℝ)
    (hlower : 0 < lower)
    (hrates : ∀ n, rates n ∈ Set.Icc lower upper)
    (hhazardMeasurable : Measurable cumulativeHazard)
    (dominating : ℝ → ℝ)
    (hdominating : IntegrableOn dominating (Set.Ici (0 : ℝ)))
    (hbound : ∀ᶠ n : ℕ in atTop,
      ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        ‖largeOrderTaylorErrorIntegrand
          cumulativeHazard rates n t‖ ≤ dominating t)
    (hfinite : ∀ n,
      IntegrableOn
        (fun t : ℝ =>
          rates n * Real.exp (-rates n * t) *
            Real.exp
              ((rates n * t - cumulativeHazard t) / (n + 1 : ℝ)))
        (Set.Ici (0 : ℝ)))
    (hbase : ∀ n,
      IntegrableOn
        (fun t : ℝ => rates n * Real.exp (-rates n * t))
        (Set.Ici (0 : ℝ)))
    (hmoment : ∀ n,
      IntegrableOn
        (fun t : ℝ => rates n ^ 2 * t * Real.exp (-rates n * t))
        (Set.Ici (0 : ℝ)))
    (hhazardIntegrable : ∀ n,
      IntegrableOn
        (fun t : ℝ =>
          rates n * Real.exp (-rates n * t) * cumulativeHazard t)
        (Set.Ici (0 : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        (n + 1 : ℝ) *
            (largeOrderFixedPointValue cumulativeHazard
              (n + 1 : ℕ) (rates n) - 1) -
          (1 - rates n * (∫ t in Set.Ici (0 : ℝ),
            Real.exp (-rates n * t) * cumulativeHazard t)))
      atTop (nhds 0) := by
  have herrors :=
    integral_largeOrderTaylorErrorIntegrand_tendsto_zero
      cumulativeHazard rates lower upper hlower.le hrates
      hhazardMeasurable dominating hdominating hbound
  apply herrors.congr'
  filter_upwards with n
  simpa [largeOrderTaylorErrorIntegrand] using
    integral_largeOrderTaylorErrorIntegrand_eq_expansion
      cumulativeHazard (rates n) n
      (hlower.trans_le (hrates n).1)
      (hfinite n) (hbase n) (hmoment n)
      (hhazardIntegrable n)

/-- The limiting selected-rate residual is continuous on a compact rate
interval under the manuscript's Laplace domination at its lower endpoint. -/
theorem continuousOn_largeOrderRateResidual
    (cumulativeHazard : ℝ → ℝ) (lower upper : ℝ)
    (hhazard : Measurable cumulativeHazard)
    (hdominated : IntegrableOn
      (fun t : ℝ =>
        Real.exp (-lower * t) * |cumulativeHazard t|)
      (Set.Ici (0 : ℝ))) :
    ContinuousOn (largeOrderRateResidual cumulativeHazard)
      (Set.Icc lower upper) := by
  have hintegral : ContinuousOn
      (fun rate : ℝ => ∫ t in Set.Ici (0 : ℝ),
        Real.exp (-rate * t) * cumulativeHazard t)
      (Set.Icc lower upper) := by
    intro rate hrate
    apply tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ici (0 : ℝ)))
      (fun t : ℝ => Real.exp (-lower * t) * |cumulativeHazard t|)
    · apply Filter.Eventually.of_forall
      intro candidate
      have hlinear : Measurable (fun t : ℝ => -candidate * t) :=
        measurable_const.mul measurable_id
      have hexp : Measurable (fun t : ℝ => Real.exp (-candidate * t)) :=
        Real.continuous_exp.measurable.comp hlinear
      exact (hexp.mul hhazard).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with candidate hcandidate
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      have hrateLower : lower ≤ candidate := hcandidate.1
      exact mul_le_mul_of_nonneg_right (neg_le_neg hrateLower) ht
    · exact hdominated
    · filter_upwards with t
      have hlinear : Continuous (fun rate : ℝ => -rate * t) :=
        continuous_id.neg.mul continuous_const
      have hcontinuous : Continuous
          (fun rate : ℝ =>
            Real.exp (-rate * t) * cumulativeHazard t) :=
        (Real.continuous_exp.comp hlinear).mul continuous_const
      exact hcontinuous.continuousWithinAt
  exact (continuousOn_id.mul hintegral).sub continuousOn_const

/-- The manuscript's uniform first-order expansion turns the exact
finite-order fixed-point equation into convergence of the limiting rate
residual.  This lemma records the algebraic implication without hiding the
analytic expansion as an assumption on the conclusion. -/
theorem largeOrderRateResidual_tendsto_zero_of_expansion
    (cumulativeHazard : ℝ → ℝ) (rates : ℕ → ℝ)
    (hfixed : ∀ n,
      largeOrderFixedPointValue cumulativeHazard (n + 1) (rates n) = 1)
    (hexpansion : Tendsto
      (fun n : ℕ =>
        (n + 1 : ℝ) *
            (largeOrderFixedPointValue cumulativeHazard
              (n + 1 : ℕ) (rates n) - 1) -
          (1 - rates n * (∫ t in Set.Ici (0 : ℝ),
            Real.exp (-rates n * t) * cumulativeHazard t)))
      atTop (nhds 0)) :
    Tendsto
      (fun n => largeOrderRateResidual cumulativeHazard (rates n))
      atTop (nhds 0) := by
  apply hexpansion.congr'
  filter_upwards with n
  rw [hfixed n]
  simp only [sub_self, mul_zero, zero_sub]
  unfold largeOrderRateResidual
  ring

/-- A sequence confined to a compact interval converges to the unique zero
of a continuous residual as soon as its residual converges to zero. -/
theorem compact_unique_root_selection
    (residual : ℝ → ℝ) (rates : ℕ → ℝ) (lower upper root : ℝ)
    (hrates : ∀ n, rates n ∈ Set.Icc lower upper)
    (hresidual : ContinuousOn residual (Set.Icc lower upper))
    (hvanish : Tendsto (fun n => residual (rates n)) atTop (nhds 0))
    (hunique : ∀ r ∈ Set.Icc lower upper, residual r = 0 → r = root) :
    Tendsto rates atTop (nhds root) := by
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall hrates)
  intro r hr hcluster
  obtain ⟨subsequence, hsubsequence, hlimit⟩ :=
    hcluster.tendsto_subseq
  have hlimitWithin :
      Tendsto (rates ∘ subsequence) atTop
        (nhdsWithin r (Set.Icc lower upper)) := by
    exact tendsto_nhdsWithin_iff.2
      ⟨hlimit, Filter.Eventually.of_forall fun n => hrates (subsequence n)⟩
  have hresidualLimit :
      Tendsto (fun n => residual (rates (subsequence n)))
        atTop (nhds (residual r)) := by
    have hcontinuous :
        Tendsto residual (nhdsWithin r (Set.Icc lower upper))
          (nhds (residual r)) :=
      hresidual r hr
    simpa only [Function.comp_apply] using
      hcontinuous.comp hlimitWithin
  have hzeroLimit :
      Tendsto (fun n => residual (rates (subsequence n)))
        atTop (nhds 0) := by
    simpa only [Function.comp_apply] using
      hvanish.comp hsubsequence.tendsto_atTop
  exact hunique r hr (tendsto_nhds_unique hresidualLimit hzeroLimit)

/-- For a positive target survival value, the closed-form additive marginal
converges pointwise to the exponential law whenever the selected rates
converge.  Interaction order is indexed as `n + 1`, so it is always
positive. -/
theorem additiveLimitSurvival_large_order
    (rates : ℕ → ℝ) (root time targetSurvival : ℝ)
    (htarget : 0 < targetSurvival)
    (hrates : Tendsto rates atTop (nhds root)) :
    Tendsto
      (fun n =>
        additiveLimitSurvival (n + 1) (rates n) time targetSurvival)
      atTop (nhds (Real.exp (-root * time))) := by
  have hinv :
      Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (nhds 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htargetPower :
      Tendsto (fun n : ℕ => targetSurvival ^ (1 / (n + 1 : ℝ)))
        atTop (nhds 1) := by
    simpa using
      (tendsto_const_nhds.rpow hinv (Or.inl htarget.ne'))
  have honeMinus :
      Tendsto (fun n : ℕ => 1 - 1 / (n + 1 : ℝ))
        atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hexponent :
      Tendsto
        (fun n : ℕ =>
          -((1 - 1 / (n + 1 : ℝ)) * rates n * time))
        atTop (nhds (-(root * time))) := by
    simpa only [one_mul] using
      (honeMinus.mul hrates |>.mul_const time).neg
  have hexponential :
      Tendsto
        (fun n : ℕ =>
          Real.exp (-((1 - 1 / (n + 1 : ℝ)) * rates n * time)))
        atTop (nhds (Real.exp (-(root * time)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hexponent
  simpa [additiveLimitSurvival, Nat.cast_add, Nat.cast_one, neg_mul] using
    htargetPower.mul hexponential

/-- Abstract large-order additive-selection package.  The compactness,
unique limiting root, rate convergence, and pointwise exponential marginal
are all kernel consequences of the single residual-convergence input. -/
theorem large_order_additive_selection
    (residual : ℝ → ℝ) (rates : ℕ → ℝ)
    (lower upper root : ℝ)
    (targetSurvival : ℝ → ℝ)
    (hrates : ∀ n, rates n ∈ Set.Icc lower upper)
    (hresidual : ContinuousOn residual (Set.Icc lower upper))
    (hvanish : Tendsto (fun n => residual (rates n)) atTop (nhds 0))
    (hunique : ∀ r ∈ Set.Icc lower upper, residual r = 0 → r = root)
    (htarget : ∀ t, 0 < targetSurvival t) :
    Tendsto rates atTop (nhds root) ∧
      ∀ t,
        Tendsto
          (fun n =>
            additiveLimitSurvival (n + 1) (rates n) t
              (targetSurvival t))
          atTop (nhds (Real.exp (-root * t))) := by
  have hratesLimit :=
    compact_unique_root_selection residual rates lower upper root
      hrates hresidual hvanish hunique
  exact ⟨hratesLimit, fun t =>
    additiveLimitSurvival_large_order rates root t (targetSurvival t)
      (htarget t) hratesLimit⟩

/-- Large-order selection specialized to the manuscript's limiting Laplace
equation.  Once the explicit Taylor remainder is shown to vanish, all root
selection and marginal-convergence conclusions follow. -/
theorem large_order_additive_selection_of_expansion
    (cumulativeHazard : ℝ → ℝ) (rates : ℕ → ℝ)
    (lower upper root : ℝ)
    (targetSurvival : ℝ → ℝ)
    (hrates : ∀ n, rates n ∈ Set.Icc lower upper)
    (hhazard : Measurable cumulativeHazard)
    (hdominated : IntegrableOn
      (fun t : ℝ =>
        Real.exp (-lower * t) * |cumulativeHazard t|)
      (Set.Ici (0 : ℝ)))
    (hfixed : ∀ n,
      largeOrderFixedPointValue cumulativeHazard (n + 1) (rates n) = 1)
    (hexpansion : Tendsto
      (fun n : ℕ =>
        (n + 1 : ℝ) *
            (largeOrderFixedPointValue cumulativeHazard
              (n + 1 : ℕ) (rates n) - 1) -
          (1 - rates n * (∫ t in Set.Ici (0 : ℝ),
            Real.exp (-rates n * t) * cumulativeHazard t)))
      atTop (nhds 0))
    (hunique : ∀ r ∈ Set.Icc lower upper,
      largeOrderRateResidual cumulativeHazard r = 0 → r = root)
    (htarget : ∀ t, 0 < targetSurvival t) :
    Tendsto rates atTop (nhds root) ∧
      ∀ t,
        Tendsto
          (fun n =>
            additiveLimitSurvival (n + 1) (rates n) t
              (targetSurvival t))
          atTop (nhds (Real.exp (-root * t))) := by
  apply large_order_additive_selection
    (largeOrderRateResidual cumulativeHazard) rates lower upper root
    targetSurvival hrates
    (continuousOn_largeOrderRateResidual cumulativeHazard lower upper
      hhazard hdominated)
    (largeOrderRateResidual_tendsto_zero_of_expansion
      cumulativeHazard rates hfixed hexpansion)
    hunique htarget

/-- Large-order selection with the Taylor expansion discharged by the
kernel-checked pointwise remainder identity and dominated convergence.
The hypotheses expose only concrete integrability and domination facts;
there is no assumed asymptotic equality. -/
theorem large_order_additive_selection_of_taylor_domination
    (cumulativeHazard : ℝ → ℝ) (rates : ℕ → ℝ)
    (lower upper root : ℝ)
    (targetSurvival : ℝ → ℝ)
    (hlower : 0 < lower)
    (hrates : ∀ n, rates n ∈ Set.Icc lower upper)
    (hhazardMeasurable : Measurable cumulativeHazard)
    (hLaplaceDominated : IntegrableOn
      (fun t : ℝ =>
        Real.exp (-lower * t) * |cumulativeHazard t|)
      (Set.Ici (0 : ℝ)))
    (hfixed : ∀ n,
      largeOrderFixedPointValue cumulativeHazard (n + 1) (rates n) = 1)
    (dominating : ℝ → ℝ)
    (hdominating : IntegrableOn dominating (Set.Ici (0 : ℝ)))
    (hbound : ∀ᶠ n : ℕ in atTop,
      ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        ‖largeOrderTaylorErrorIntegrand
          cumulativeHazard rates n t‖ ≤ dominating t)
    (hfinite : ∀ n,
      IntegrableOn
        (fun t : ℝ =>
          rates n * Real.exp (-rates n * t) *
            Real.exp
              ((rates n * t - cumulativeHazard t) / (n + 1 : ℝ)))
        (Set.Ici (0 : ℝ)))
    (hbase : ∀ n,
      IntegrableOn
        (fun t : ℝ => rates n * Real.exp (-rates n * t))
        (Set.Ici (0 : ℝ)))
    (hmoment : ∀ n,
      IntegrableOn
        (fun t : ℝ => rates n ^ 2 * t * Real.exp (-rates n * t))
        (Set.Ici (0 : ℝ)))
    (hhazardIntegrable : ∀ n,
      IntegrableOn
        (fun t : ℝ =>
          rates n * Real.exp (-rates n * t) * cumulativeHazard t)
        (Set.Ici (0 : ℝ)))
    (hunique : ∀ r ∈ Set.Icc lower upper,
      largeOrderRateResidual cumulativeHazard r = 0 → r = root)
    (htarget : ∀ t, 0 < targetSurvival t) :
    Tendsto rates atTop (nhds root) ∧
      ∀ t,
        Tendsto
          (fun n =>
            additiveLimitSurvival (n + 1) (rates n) t
              (targetSurvival t))
          atTop (nhds (Real.exp (-root * t))) := by
  apply large_order_additive_selection_of_expansion
    cumulativeHazard rates lower upper root targetSurvival hrates
    hhazardMeasurable hLaplaceDominated hfixed
  · exact largeOrderExpansion_tendsto_zero_of_taylor_domination
      cumulativeHazard rates lower upper hlower hrates
      hhazardMeasurable dominating hdominating hbound
      hfinite hbase hmoment hhazardIntegrable
  · exact hunique
  · exact htarget

/-- The same selection theorem with all four auxiliary integrability
hypotheses discharged.  The only analytic remainder input is now a single
integrable pointwise majorant for the explicit Taylor-error integrand. -/
theorem large_order_additive_selection_of_remainder_domination
    (cumulativeHazard : ℝ → ℝ) (rates : ℕ → ℝ)
    (lower upper root : ℝ)
    (targetSurvival : ℝ → ℝ)
    (hlower : 0 < lower)
    (hrates : ∀ n, rates n ∈ Set.Icc lower upper)
    (hhazardMeasurable : Measurable cumulativeHazard)
    (hLaplaceDominated : IntegrableOn
      (fun t : ℝ =>
        Real.exp (-lower * t) * |cumulativeHazard t|)
      (Set.Ici (0 : ℝ)))
    (hfixed : ∀ n,
      largeOrderFixedPointValue cumulativeHazard (n + 1) (rates n) = 1)
    (dominating : ℝ → ℝ)
    (hdominating : IntegrableOn dominating (Set.Ici (0 : ℝ)))
    (hbound : ∀ᶠ n : ℕ in atTop,
      ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        ‖largeOrderTaylorErrorIntegrand
          cumulativeHazard rates n t‖ ≤ dominating t)
    (hunique : ∀ r ∈ Set.Icc lower upper,
      largeOrderRateResidual cumulativeHazard r = 0 → r = root)
    (htarget : ∀ t, 0 < targetSurvival t) :
    Tendsto rates atTop (nhds root) ∧
      ∀ t,
        Tendsto
          (fun n =>
            additiveLimitSurvival (n + 1) (rates n) t
              (targetSurvival t))
          atTop (nhds (Real.exp (-root * t))) := by
  apply large_order_additive_selection_of_taylor_domination
    cumulativeHazard rates lower upper root targetSurvival
    hlower hrates hhazardMeasurable hLaplaceDominated hfixed
    dominating hdominating hbound
  · intro n
    simpa only [Nat.cast_add, Nat.cast_one] using
      integrableOn_largeOrderFixedPointIntegrand_of_eq_one
        cumulativeHazard (n + 1) (rates n) (hfixed n)
  · intro n
    exact integrableOn_rate_mul_exp_neg_mul
      (rates n) (hlower.trans_le (hrates n).1)
  · intro n
    exact integrableOn_rate_sq_mul_mul_exp_neg_mul
      (rates n) (hlower.trans_le (hrates n).1)
  · intro n
    exact integrableOn_rate_mul_exp_mul_hazard_of_lower_domination
      cumulativeHazard (rates n) lower upper hlower.le (hrates n)
      hhazardMeasurable hLaplaceDominated
  · exact hunique
  · exact htarget

/-- Manuscript theorem `thm:large-m`: compact positive selected rates,
quadratic Laplace domination of the cumulative hazard, and uniqueness of the
limiting Laplace root imply convergence of both the rates and every
finite-order additive marginal to the selected exponential law. -/
theorem large_order_exponential_marginal_and_selected_rate
    (cumulativeHazard : ℝ → ℝ) (rates : ℕ → ℝ)
    (lower upper root : ℝ)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hrates : ∀ n, rates n ∈ Set.Icc lower upper)
    (hhazardMeasurable : Measurable cumulativeHazard)
    (hhazardNonneg : ∀ t ∈ Set.Ici (0 : ℝ),
      0 ≤ cumulativeHazard t)
    (hdominated : IntegrableOn
      (fun t : ℝ =>
        Real.exp (-lower * t) *
          (1 + cumulativeHazard t ^ 2 + t ^ 2))
      (Set.Ici (0 : ℝ)))
    (hfixed : ∀ n,
      largeOrderFixedPointValue cumulativeHazard (n + 1) (rates n) = 1)
    (hunique : ∀ r ∈ Set.Icc lower upper,
      largeOrderRateResidual cumulativeHazard r = 0 → r = root) :
    Tendsto rates atTop (nhds root) ∧
      ∀ t,
        Tendsto
          (fun n =>
            additiveLimitSurvival (n + 1) (rates n) t
              (Real.exp (-cumulativeHazard t)))
          atTop (nhds (Real.exp (-root * t))) := by
  have hLaplace :=
    integrableOn_exp_mul_abs_hazard_of_quadratic_domination
      cumulativeHazard lower hhazardMeasurable hdominated
  have hmajorant :=
    integrableOn_largeOrderTaylorDominating
      cumulativeHazard lower upper hlower hupper
      hhazardMeasurable hhazardNonneg hdominated
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
          ‖largeOrderTaylorErrorIntegrand
            cumulativeHazard rates n t‖ ≤
            largeOrderTaylorDominating
              cumulativeHazard lower upper t := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact norm_largeOrderTaylorErrorIntegrand_le_dominating
      cumulativeHazard rates lower upper n t hlower hrates hn ht
      (hhazardNonneg t ht)
  apply large_order_additive_selection_of_remainder_domination
    cumulativeHazard rates lower upper root
    (fun t => Real.exp (-cumulativeHazard t))
    hlower hrates hhazardMeasurable hLaplace hfixed
    (largeOrderTaylorDominating cumulativeHazard lower upper)
    hmajorant hbound hunique
  intro t
  positivity

end Renewal
