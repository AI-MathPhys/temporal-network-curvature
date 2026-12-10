import Renewal.AgePDEContraction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit bounded hazard families

Calculus and bounded-age metric estimates for the regularized-Weibull target.
-/

namespace Renewal

open AgePDE Set Filter

section FiniteWeights

variable {K : Type*} [Fintype K]

def finiteWeightedMean (weight value : K → ℝ) : ℝ :=
  ∑ i, weight i * value i

def finiteWeightedVariance (weight value : K → ℝ) : ℝ :=
  ∑ i, weight i * (value i - finiteWeightedMean weight value) ^ 2

theorem finiteWeightedMean_mem_Icc
    (weight value : K → ℝ) (lower upper : ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hvalue : ∀ i, value i ∈ Set.Icc lower upper) :
    finiteWeightedMean weight value ∈ Set.Icc lower upper := by
  constructor
  · calc
      lower = ∑ i, weight i * lower := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ i, weight i * value i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvalue i).1 (hweight i)
      _ = finiteWeightedMean weight value := rfl
  · calc
      finiteWeightedMean weight value = ∑ i, weight i * value i := rfl
      _ ≤ ∑ i, weight i * upper :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvalue i).2 (hweight i)
      _ = upper := by rw [← Finset.sum_mul, hsum, one_mul]

theorem finiteWeightedVariance_eq_secondMoment_sub_sq
    (weight value : K → ℝ) (hsum : ∑ i, weight i = 1) :
    finiteWeightedVariance weight value =
      (∑ i, weight i * value i ^ 2) - (finiteWeightedMean weight value) ^ 2 := by
  let mean := finiteWeightedMean weight value
  calc
    finiteWeightedVariance weight value =
        ∑ i, (weight i * value i ^ 2 -
          2 * mean * (weight i * value i) + mean ^ 2 * weight i) := by
      unfold finiteWeightedVariance
      apply Finset.sum_congr rfl
      intro i _
      dsimp [mean]
      ring
    _ = (∑ i, weight i * value i ^ 2) -
        2 * mean * (∑ i, weight i * value i) + mean ^ 2 * (∑ i, weight i) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (∑ i, weight i * value i ^ 2) -
        (finiteWeightedMean weight value) ^ 2 := by
      dsimp [mean, finiteWeightedMean]
      rw [hsum]
      ring

/-- Popoviciu's variance bound for an explicit finite probability vector. -/
theorem finiteWeightedVariance_le_quarter_range_sq
    (weight value : K → ℝ) (lower upper : ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hvalue : ∀ i, value i ∈ Set.Icc lower upper) :
    finiteWeightedVariance weight value ≤ (upper - lower) ^ 2 / 4 := by
  let mean := finiteWeightedMean weight value
  have hmean := finiteWeightedMean_mem_Icc weight value lower upper
    hweight hsum hvalue
  have hpoint : ∀ i, value i ^ 2 ≤
      (lower + upper) * value i - lower * upper := by
    intro i
    have hprod : 0 ≤ (value i - lower) * (upper - value i) :=
      mul_nonneg (sub_nonneg.mpr (hvalue i).1) (sub_nonneg.mpr (hvalue i).2)
    nlinarith
  have hsecond : (∑ i, weight i * value i ^ 2) ≤
      (lower + upper) * mean - lower * upper := by
    calc
      (∑ i, weight i * value i ^ 2) ≤
          ∑ i, weight i * ((lower + upper) * value i - lower * upper) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpoint i) (hweight i)
      _ = (lower + upper) * mean - lower * upper := by
        dsimp [mean, finiteWeightedMean]
        have hfirst : (∑ i, weight i * ((lower + upper) * value i)) =
            (lower + upper) * ∑ i, weight i * value i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        have hconstant : (∑ i, weight i * (lower * upper)) = lower * upper := by
          rw [← Finset.sum_mul, hsum, one_mul]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, hfirst, hconstant]
  rw [finiteWeightedVariance_eq_secondMoment_sub_sq weight value hsum]
  have hsquare : 0 ≤ (mean - (lower + upper) / 2) ^ 2 := sq_nonneg _
  dsimp [mean] at hmean hsecond hsquare ⊢
  nlinarith

end FiniteWeights

/-- The two-branch regularized-Weibull shape on the physical half-line. -/
noncomputable def regularizedWeibullShape (alpha u : ℝ) : ℝ :=
  if alpha < 1 then (1 + u) ^ (alpha - 1)
  else 1 - (1 + u) ^ (1 - alpha)

noncomputable def regularizedWeibullHazard
    (lambda0 Delta tau alpha age : ℝ) : ℝ :=
  lambda0 + Delta * regularizedWeibullShape alpha (age / tau)

noncomputable def regularizedWeibullHazardDeriv
    (Delta tau alpha age : ℝ) : ℝ :=
  if alpha < 1 then
    Delta * ((alpha - 1) / tau * (1 + age / tau) ^ (alpha - 2))
  else
    Delta * ((alpha - 1) / tau * (1 + age / tau) ^ (-alpha))

theorem regularizedWeibullShape_range
    (alpha u : ℝ) (halpha : 0 < alpha) (halphaOne : alpha ≠ 1)
    (hu : 0 ≤ u) :
    0 ≤ regularizedWeibullShape alpha u ∧
      regularizedWeibullShape alpha u ≤ 1 := by
  unfold regularizedWeibullShape
  split_ifs with hlt
  · have hbase : 1 ≤ 1 + u := by linarith
    constructor
    · exact (Real.rpow_pos_of_pos (by linarith) _).le
    · exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  · have hgt : 1 < alpha := lt_of_le_of_ne (le_of_not_gt hlt) halphaOne.symm
    have hbase : 1 ≤ 1 + u := by linarith
    have hpow0 : 0 ≤ (1 + u) ^ (1 - alpha) :=
      Real.rpow_nonneg (by linarith) _
    have hpow1 : (1 + u) ^ (1 - alpha) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
    constructor <;> linarith

theorem regularizedWeibullHazard_range
    (lambda0 Delta tau alpha age : ℝ)
    (halpha : 0 < alpha) (halphaOne : alpha ≠ 1)
    (hDelta : 0 ≤ Delta) (hage : 0 ≤ age) (htau : 0 < tau) :
    lambda0 ≤ regularizedWeibullHazard lambda0 Delta tau alpha age ∧
      regularizedWeibullHazard lambda0 Delta tau alpha age ≤ lambda0 + Delta := by
  have hu : 0 ≤ age / tau := div_nonneg hage htau.le
  have hrange := regularizedWeibullShape_range alpha (age / tau)
    halpha halphaOne hu
  unfold regularizedWeibullHazard
  constructor
  · linarith [mul_nonneg hDelta hrange.1]
  · nlinarith [mul_le_mul_of_nonneg_left hrange.2 hDelta]

theorem regularizedWeibullHazard_hasDerivAt
    (lambda0 Delta tau alpha age : ℝ)
    (htau : 0 < tau) (hage : 0 ≤ age) :
    HasDerivAt (regularizedWeibullHazard lambda0 Delta tau alpha)
      (regularizedWeibullHazardDeriv Delta tau alpha age) age := by
  have hbase : 0 < 1 + age / tau := by positivity
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + x / tau) (1 / tau) age := by
    convert (hasDerivAt_const age (1 : ℝ)).add ((hasDerivAt_id age).div_const tau)
      using 1
    all_goals ring_nf
  unfold regularizedWeibullHazard regularizedWeibullHazardDeriv
  split_ifs with hlt
  · have hp := hinner.rpow_const (Or.inl hbase.ne') (p := alpha - 1)
    simp only [regularizedWeibullShape, hlt, if_pos]
    convert (hasDerivAt_const age lambda0).add (hp.const_mul Delta) using 1
    all_goals ring_nf
  · have hp := hinner.rpow_const (Or.inl hbase.ne') (p := 1 - alpha)
    have hshape := (hasDerivAt_const age (1 : ℝ)).sub hp
    simp only [regularizedWeibullShape, hlt, if_false]
    convert (hasDerivAt_const age lambda0).add (hshape.const_mul Delta) using 1
    all_goals ring_nf

theorem abs_regularizedWeibullHazardDeriv_le
    (Delta tau alpha age : ℝ)
    (hDelta : 0 ≤ Delta) (htau : 0 < tau)
    (halphaOne : alpha ≠ 1)
    (hage : 0 ≤ age) :
    |regularizedWeibullHazardDeriv Delta tau alpha age| ≤
      Delta * |alpha - 1| / tau := by
  have hdiv : 0 ≤ age / tau := div_nonneg hage htau.le
  have hbase : 1 ≤ 1 + age / tau := by linarith
  unfold regularizedWeibullHazardDeriv
  split_ifs with hlt
  · have hexp : alpha - 2 ≤ 0 := by linarith
    have hpow0 : 0 ≤ (1 + age / tau) ^ (alpha - 2) :=
      Real.rpow_nonneg (zero_le_one.trans hbase) _
    have hpow1 : (1 + age / tau) ^ (alpha - 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase hexp
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hDelta, abs_of_pos htau]
    rw [abs_of_nonneg hpow0]
    calc
      Delta * (|alpha - 1| / tau * (1 + age / tau) ^ (alpha - 2)) ≤
          Delta * (|alpha - 1| / tau) :=
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) htau.le) hpow1)
          hDelta
      _ = Delta * |alpha - 1| / tau := by ring
  · have hgt : 1 < alpha := lt_of_le_of_ne (le_of_not_gt hlt) halphaOne.symm
    have hexp : -alpha ≤ 0 := by linarith
    have hpow0 : 0 ≤ (1 + age / tau) ^ (-alpha) :=
      Real.rpow_nonneg (zero_le_one.trans hbase) _
    have hpow1 : (1 + age / tau) ^ (-alpha) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase hexp
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hDelta, abs_of_pos htau]
    rw [abs_of_nonneg hpow0]
    calc
      Delta * (|alpha - 1| / tau * (1 + age / tau) ^ (-alpha)) ≤
          Delta * (|alpha - 1| / tau) :=
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) htau.le) hpow1)
          hDelta
      _ = Delta * |alpha - 1| / tau := by ring

/-- Metric Lipschitz semantics on the physical age half-line. -/
def HazardMetricLipschitzOnNonneg (eta ell : ℝ) (hazard : ℝ → ℝ) : Prop :=
  ∀ a ∈ Set.Ici (0 : ℝ), ∀ b ∈ Set.Ici (0 : ℝ),
    |hazard a - hazard b| ≤ ell * boundedAgeCost eta a b

theorem hazardMetricLipschitzOnNonneg_of_lipschitz_and_oscillation
    (eta L C : ℝ) (hazard : ℝ → ℝ) (heta : 0 < eta)
    (hlip : ∀ a ∈ Set.Ici (0 : ℝ), ∀ b ∈ Set.Ici (0 : ℝ),
      |hazard a - hazard b| ≤ L * |a - b|)
    (hosc : ∀ a ∈ Set.Ici (0 : ℝ), ∀ b ∈ Set.Ici (0 : ℝ),
      |hazard a - hazard b| ≤ C) :
    HazardMetricLipschitzOnNonneg eta (max (L / eta) C) hazard := by
  intro a ha b hb
  unfold boundedAgeCost
  by_cases hsmall : eta * |a - b| ≤ 1
  · rw [min_eq_right hsmall]
    calc
      |hazard a - hazard b| ≤ L * |a - b| := hlip a ha b hb
      _ = (L / eta) * (eta * |a - b|) := by field_simp [heta.ne']
      _ ≤ max (L / eta) C * (eta * |a - b|) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg heta.le (abs_nonneg _))
  · rw [min_eq_left (le_of_not_ge hsmall)]
    simpa only [mul_one] using (hosc a ha b hb).trans (le_max_right _ _)

theorem regularizedWeibullHazard_lipschitzOn_nonneg
    (lambda0 Delta tau alpha : ℝ)
    (hDelta : 0 ≤ Delta) (htau : 0 < tau)
    (halphaOne : alpha ≠ 1) :
    ∀ a ∈ Set.Ici (0 : ℝ), ∀ b ∈ Set.Ici (0 : ℝ),
      |regularizedWeibullHazard lambda0 Delta tau alpha a -
        regularizedWeibullHazard lambda0 Delta tau alpha b| ≤
      (Delta * |alpha - 1| / tau) * |a - b| := by
  intro a ha b hb
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Ici (0 : ℝ))
    (f := regularizedWeibullHazard lambda0 Delta tau alpha)
    (f' := regularizedWeibullHazardDeriv Delta tau alpha)
    (fun x hx ↦ (regularizedWeibullHazard_hasDerivAt
      lambda0 Delta tau alpha x htau hx).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact abs_regularizedWeibullHazardDeriv_le
        Delta tau alpha x hDelta htau halphaOne hx)
    (convex_Ici (0 : ℝ)) ha hb
  simpa only [Real.norm_eq_abs, abs_sub_comm] using hmv

theorem regularizedWeibullHazard_oscillationOn_nonneg
    (lambda0 Delta tau alpha : ℝ)
    (hDelta : 0 ≤ Delta) (htau : 0 < tau)
    (halpha : 0 < alpha) (halphaOne : alpha ≠ 1) :
    ∀ a ∈ Set.Ici (0 : ℝ), ∀ b ∈ Set.Ici (0 : ℝ),
      |regularizedWeibullHazard lambda0 Delta tau alpha a -
        regularizedWeibullHazard lambda0 Delta tau alpha b| ≤ Delta := by
  intro a ha b hb
  have hra := regularizedWeibullHazard_range
    lambda0 Delta tau alpha a halpha halphaOne hDelta ha htau
  have hrb := regularizedWeibullHazard_range
    lambda0 Delta tau alpha b halpha halphaOne hDelta hb htau
  rw [abs_le]
  constructor <;> linarith

theorem regularizedWeibullHazard_metricModulus
    (lambda0 Delta tau alpha : ℝ)
    (hDelta : 0 ≤ Delta) (htau : 0 < tau)
    (halpha : 0 < alpha) (halphaOne : alpha ≠ 1) :
    HazardMetricLipschitzOnNonneg (|alpha - 1| / tau) Delta
      (regularizedWeibullHazard lambda0 Delta tau alpha) := by
  have habs : 0 < |alpha - 1| := abs_pos.mpr (sub_ne_zero.mpr halphaOne)
  have heta : 0 < |alpha - 1| / tau := div_pos habs htau
  have hmetric := hazardMetricLipschitzOnNonneg_of_lipschitz_and_oscillation
    (|alpha - 1| / tau) (Delta * |alpha - 1| / tau) Delta
    (regularizedWeibullHazard lambda0 Delta tau alpha) heta
    (regularizedWeibullHazard_lipschitzOn_nonneg
      lambda0 Delta tau alpha hDelta htau halphaOne)
    (regularizedWeibullHazard_oscillationOn_nonneg
      lambda0 Delta tau alpha hDelta htau halpha halphaOne)
  have hratio : (Delta * |alpha - 1| / tau) /
      (|alpha - 1| / tau) = Delta := by
    field_simp [habs.ne', htau.ne']
  simpa only [hratio, max_self] using hmetric

/-- Complete regularized-Weibull range, derivative, and bounded-metric
modulus lemma from the manuscript. -/
theorem regularized_weibull_modulus
    (lambda0 Delta tau alpha : ℝ)
    (hDelta : 0 ≤ Delta) (htau : 0 < tau)
    (halpha : 0 < alpha) (halphaOne : alpha ≠ 1) :
    (∀ age ∈ Set.Ici (0 : ℝ),
      lambda0 ≤ regularizedWeibullHazard lambda0 Delta tau alpha age ∧
        regularizedWeibullHazard lambda0 Delta tau alpha age ≤ lambda0 + Delta) ∧
    (∀ age ∈ Set.Ici (0 : ℝ),
      HasDerivAt (regularizedWeibullHazard lambda0 Delta tau alpha)
        (regularizedWeibullHazardDeriv Delta tau alpha age) age ∧
      |regularizedWeibullHazardDeriv Delta tau alpha age| ≤
        Delta * |alpha - 1| / tau) ∧
    HazardMetricLipschitzOnNonneg (|alpha - 1| / tau) Delta
      (regularizedWeibullHazard lambda0 Delta tau alpha) := by
  refine ⟨?_, ?_, regularizedWeibullHazard_metricModulus
    lambda0 Delta tau alpha hDelta htau halpha halphaOne⟩
  · intro age hage
    exact regularizedWeibullHazard_range lambda0 Delta tau alpha age
      halpha halphaOne hDelta hage htau
  · intro age hage
    exact ⟨regularizedWeibullHazard_hasDerivAt
      lambda0 Delta tau alpha age htau hage,
      abs_regularizedWeibullHazardDeriv_le
        Delta tau alpha age hDelta htau halphaOne hage⟩

/-! ## Reset-aware power profile -/

noncomputable def resetAwarePowerProfile (p x : ℝ) : ℝ :=
  p * x * (1 + x) ^ (-p - 1)

noncomputable def resetAwarePowerTheta (p : ℝ) : ℝ :=
  (1 + p⁻¹) ^ (-p - 1)

theorem resetAwarePowerProfile_hasDerivAt
    (p x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (resetAwarePowerProfile p)
      (p * (1 + x) ^ (-p - 2) * (1 - p * x)) x := by
  have hbase : 0 < 1 + x := by linarith
  have hinner : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
    convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x) using 1
    ring
  have hpow := hinner.rpow_const (Or.inl hbase.ne') (p := -p - 1)
  unfold resetAwarePowerProfile
  convert ((hasDerivAt_id x).const_mul p).mul hpow using 1
  rw [show -p - 1 - 1 = -p - 2 by ring]
  rw [show -p - 1 = (-p - 2) + 1 by ring,
    Real.rpow_add hbase, Real.rpow_one]
  simp only [id_eq]
  ring

theorem resetAwarePowerProfile_monotoneOn
    (p : ℝ) (hp : 0 < p) :
    MonotoneOn (resetAwarePowerProfile p) (Set.Icc 0 p⁻¹) := by
  have hinv : 0 < p⁻¹ := inv_pos.mpr hp
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 p⁻¹)
  · exact (continuousOn_of_forall_continuousAt fun x hx ↦
      (resetAwarePowerProfile_hasDerivAt p x hx.1).continuousAt)
  · intro x hx
    exact (resetAwarePowerProfile_hasDerivAt p x (by
      rw [interior_Icc] at hx
      exact hx.1.le)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 ≤ x := hx.1.le
    rw [(resetAwarePowerProfile_hasDerivAt p x hx.1.le).deriv]
    have hfactor : 0 ≤ 1 - p * x := by
      have hxle : x ≤ p⁻¹ := hx.2.le
      have := mul_le_mul_of_nonneg_left hxle hp.le
      simpa [hp.ne'] using this
    exact mul_nonneg
      (mul_nonneg hp.le (Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) _))
      hfactor

theorem resetAwarePowerProfile_le_theta
    (p x : ℝ) (hp : 0 < p) (hx : 0 ≤ x) :
    p * (1 + x) ^ (-p - 1) * min x p⁻¹ ≤
      resetAwarePowerTheta p := by
  have hinv : 0 < p⁻¹ := inv_pos.mpr hp
  by_cases hsmall : x ≤ p⁻¹
  · rw [min_eq_left hsmall]
    have hmono := resetAwarePowerProfile_monotoneOn p hp
      ⟨hx, hsmall⟩ ⟨hinv.le, le_rfl⟩ hsmall
    unfold resetAwarePowerProfile at hmono
    unfold resetAwarePowerTheta
    have hpInv : p * p⁻¹ = 1 := by field_simp [hp.ne']
    rw [hpInv, one_mul] at hmono
    convert hmono using 1
    all_goals ring
  · have hlarge : p⁻¹ ≤ x := le_of_not_ge hsmall
    rw [min_eq_right hlarge]
    have hpow := Real.rpow_le_rpow_of_nonpos
      (by positivity : 0 < 1 + p⁻¹)
      (by linarith : 1 + p⁻¹ ≤ 1 + x)
      (by linarith : -p - 1 ≤ 0)
    have hpInv : p * p⁻¹ = 1 := by field_simp [hp.ne']
    unfold resetAwarePowerTheta
    calc
      p * (1 + x) ^ (-p - 1) * p⁻¹ =
          (p * p⁻¹) * (1 + x) ^ (-p - 1) := by ring
      _ = (1 + x) ^ (-p - 1) := by rw [hpInv, one_mul]
      _ ≤ (1 + p⁻¹) ^ (-p - 1) := hpow

theorem min_age_scaled_inverse
    (p tau age : ℝ) (hp : 0 < p) (htau : 0 < tau) :
    min age (p / tau)⁻¹ = tau * min (age / tau) p⁻¹ := by
  rw [mul_min_of_nonneg _ _ htau.le]
  have hfirst : tau * (age / tau) = age := by field_simp [htau.ne']
  have hsecond : tau * p⁻¹ = (p / tau)⁻¹ := by
    field_simp [hp.ne', htau.ne']
  rw [hfirst, hsecond]

noncomputable def regularizedWeibullResetTheta (alpha : ℝ) : ℝ :=
  if alpha < 1 then resetAwarePowerTheta (1 - alpha)
  else resetAwarePowerTheta (alpha - 1)

theorem regularizedWeibullResetTheta_pos_lt_one
    (alpha : ℝ) (halpha : 0 < alpha) (halphaOne : alpha ≠ 1) :
    0 < regularizedWeibullResetTheta alpha ∧
      regularizedWeibullResetTheta alpha < 1 := by
  unfold regularizedWeibullResetTheta resetAwarePowerTheta
  split_ifs with hlt
  · have hp : 0 < 1 - alpha := sub_pos.mpr hlt
    constructor
    · exact Real.rpow_pos_of_pos (by positivity) _
    · apply Real.rpow_lt_one_of_one_lt_of_neg
      · have : 0 < (1 - alpha)⁻¹ := inv_pos.mpr hp
        linarith
      · linarith
  · have hp : 0 < alpha - 1 :=
      sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hlt) halphaOne.symm)
    constructor
    · exact Real.rpow_pos_of_pos (by positivity) _
    · apply Real.rpow_lt_one_of_one_lt_of_neg
      · have : 0 < (alpha - 1)⁻¹ := inv_pos.mpr hp
        linarith
      · linarith

theorem regularizedWeibullResetTheta_eq_of_lt_one
    (alpha : ℝ) (halpha : alpha < 1) :
    regularizedWeibullResetTheta alpha =
      ((2 - alpha) / (1 - alpha)) ^ (alpha - 2) := by
  have hp : 1 - alpha ≠ 0 := (sub_pos.mpr halpha).ne'
  unfold regularizedWeibullResetTheta resetAwarePowerTheta
  rw [if_pos halpha]
  congr 1
  · field_simp [hp]
    ring
  · ring

theorem regularizedWeibullResetTheta_eq_of_one_lt
    (alpha : ℝ) (halpha : 1 < alpha) :
    regularizedWeibullResetTheta alpha =
      ((alpha - 1) / alpha) ^ alpha := by
  have hp : 0 < alpha - 1 := sub_pos.mpr halpha
  have halpha0 : alpha ≠ 0 := (zero_lt_one.trans halpha).ne'
  unfold regularizedWeibullResetTheta resetAwarePowerTheta
  rw [if_neg (not_lt.mpr halpha.le)]
  have hbase : 0 < 1 + (alpha - 1)⁻¹ := by positivity
  rw [show -(alpha - 1) - 1 = -alpha by ring,
    Real.rpow_neg_eq_inv_rpow]
  congr 1
  field_simp [hp.ne', halpha0]
  ring

theorem regularizedWeibull_derivative_weighted
    (Delta tau alpha age : ℝ)
    (hDelta : 0 ≤ Delta) (htau : 0 < tau)
    (halphaOne : alpha ≠ 1)
    (hage : 0 ≤ age) :
    |regularizedWeibullHazardDeriv Delta tau alpha age| *
        min age (|alpha - 1| / tau)⁻¹ ≤
      regularizedWeibullResetTheta alpha * Delta := by
  unfold regularizedWeibullHazardDeriv regularizedWeibullResetTheta
  split_ifs with hlt
  · have hp : 0 < 1 - alpha := sub_pos.mpr hlt
    have habs : |alpha - 1| = 1 - alpha := by
      rw [abs_of_neg (sub_neg.mpr hlt)]
      ring
    rw [habs, min_age_scaled_inverse (1 - alpha) tau age hp htau]
    have hpow0 : 0 ≤ (1 + age / tau) ^ (alpha - 2) :=
      Real.rpow_nonneg (by positivity) _
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hDelta,
      abs_of_neg (sub_neg.mpr hlt), abs_of_pos htau, abs_of_nonneg hpow0]
    have hprofile := resetAwarePowerProfile_le_theta
      (1 - alpha) (age / tau) hp (div_nonneg hage htau.le)
    have hexp : alpha - 2 = -(1 - alpha) - 1 := by ring
    rw [hexp]
    calc
      Delta * (-(alpha - 1) / tau * (1 + age / tau) ^ (-(1 - alpha) - 1)) *
          (tau * min (age / tau) (1 - alpha)⁻¹) =
        Delta * ((1 - alpha) * (1 + age / tau) ^ (-(1 - alpha) - 1) *
          min (age / tau) (1 - alpha)⁻¹) := by
            field_simp [htau.ne']
            ring
      _ ≤ Delta * resetAwarePowerTheta (1 - alpha) :=
        mul_le_mul_of_nonneg_left hprofile hDelta
      _ = resetAwarePowerTheta (1 - alpha) * Delta := by ring
  · have hgt : 1 < alpha :=
      lt_of_le_of_ne (le_of_not_gt hlt) halphaOne.symm
    have hp : 0 < alpha - 1 := sub_pos.mpr hgt
    have habs : |alpha - 1| = alpha - 1 := abs_of_pos hp
    rw [habs, min_age_scaled_inverse (alpha - 1) tau age hp htau]
    have hpow0 : 0 ≤ (1 + age / tau) ^ (-alpha) :=
      Real.rpow_nonneg (by positivity) _
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hDelta,
      abs_of_pos hp, abs_of_pos htau, abs_of_nonneg hpow0]
    have hprofile := resetAwarePowerProfile_le_theta
      (alpha - 1) (age / tau) hp (div_nonneg hage htau.le)
    have hexp : -alpha = -(alpha - 1) - 1 := by ring
    rw [hexp]
    calc
      Delta * ((alpha - 1) / tau * (1 + age / tau) ^ (-(alpha - 1) - 1)) *
          (tau * min (age / tau) (alpha - 1)⁻¹) =
        Delta * ((alpha - 1) * (1 + age / tau) ^ (-(alpha - 1) - 1) *
          min (age / tau) (alpha - 1)⁻¹) := by field_simp [htau.ne']
      _ ≤ Delta * resetAwarePowerTheta (alpha - 1) :=
        mul_le_mul_of_nonneg_left hprofile hDelta
      _ = resetAwarePowerTheta (alpha - 1) * Delta := by ring

theorem regularizedWeibull_resetAwareModulus
    (lambda0 Delta tau alpha : ℝ)
    (hDelta : 0 ≤ Delta) (htau : 0 < tau)
    (halpha : 0 < alpha) (halphaOne : alpha ≠ 1) :
    ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess (|alpha - 1| / tau)
          (regularizedWeibullHazard lambda0 Delta tau alpha) a b ≤
        (regularizedWeibullResetTheta alpha * Delta) *
          boundedAgeCost (|alpha - 1| / tau) a b := by
  have heta : 0 < |alpha - 1| / tau :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr halphaOne)) htau
  apply derivative_weighted_reset_bound
    (|alpha - 1| / tau) (regularizedWeibullResetTheta alpha * Delta)
    (regularizedWeibullHazard lambda0 Delta tau alpha)
    (regularizedWeibullHazardDeriv Delta tau alpha) heta
  · exact mul_nonneg (regularizedWeibullResetTheta_pos_lt_one
      alpha halpha halphaOne).1.le hDelta
  · intro age hage
    exact regularizedWeibullHazard_hasDerivAt
      lambda0 Delta tau alpha age htau hage
  · intro age hage
    exact regularizedWeibull_derivative_weighted
      Delta tau alpha age hDelta htau halphaOne hage

/-- The strict reset-aware regularized-Weibull modulus, with the manuscript's
piecewise constant exposed exactly. -/
theorem regularizedWeibull_strict_resetAware_modulus
    (lambda0 Delta tau alpha : ℝ)
    (hDelta : 0 ≤ Delta) (htau : 0 < tau)
    (halpha : 0 < alpha) (halphaOne : alpha ≠ 1) :
    (0 < regularizedWeibullResetTheta alpha ∧
      regularizedWeibullResetTheta alpha < 1) ∧
    (if alpha < 1 then
        regularizedWeibullResetTheta alpha =
          ((2 - alpha) / (1 - alpha)) ^ (alpha - 2)
      else
        regularizedWeibullResetTheta alpha =
          ((alpha - 1) / alpha) ^ alpha) ∧
    (∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess (|alpha - 1| / tau)
          (regularizedWeibullHazard lambda0 Delta tau alpha) a b ≤
        (regularizedWeibullResetTheta alpha * Delta) *
          boundedAgeCost (|alpha - 1| / tau) a b) := by
  refine ⟨regularizedWeibullResetTheta_pos_lt_one
      alpha halpha halphaOne, ?_,
    regularizedWeibull_resetAwareModulus lambda0 Delta tau alpha
      hDelta htau halpha halphaOne⟩
  split_ifs with hlt
  · exact regularizedWeibullResetTheta_eq_of_lt_one alpha hlt
  · exact regularizedWeibullResetTheta_eq_of_one_lt alpha
      (lt_of_le_of_ne (le_of_not_gt hlt) halphaOne.symm)

/-- The reset-aware regularized-Weibull coefficient at the bursty exponent
`alpha = 1/2` is exactly `1 / (3 * sqrt 3)`. -/
theorem regularizedWeibullResetTheta_one_half :
    regularizedWeibullResetTheta (1 / 2 : ℝ) =
      1 / (3 * Real.sqrt 3) := by
  rw [regularizedWeibullResetTheta_eq_of_lt_one (1 / 2 : ℝ) (by norm_num)]
  norm_num only [one_div, sub_eq_add_neg, neg_div]
  have hthree : (0 : ℝ) < 3 := by norm_num
  rw [show (-(3 / 2) : ℝ) = -(1 + 1 / 2) by ring]
  rw [Real.rpow_neg hthree.le, Real.rpow_add hthree, Real.rpow_one]
  rw [← Real.sqrt_eq_rpow]

/-- Complete strict reset-aware regularized-Weibull criterion.  This packages
the old metric modulus, the improved positive-reset modulus, the displayed
interaction inequality, and the exact bursty coefficient.  It is the
statement of Proposition `prop:RW-reset-aware-modulus`. -/
theorem regularizedWeibull_resetAware_interaction_criterion
    (m : ℕ) (lambda0 Delta tau alpha : ℝ)
    (_hm : 2 <= m) (hlambda0 : 0 < lambda0) (hDelta : 0 < Delta)
    (htau : 0 < tau) (halpha : 0 < alpha) (halphaOne : alpha ≠ 1)
    (hCriterion :
      lambda0 ^ m >
        (((m - 1 : ℕ) : ℝ) + regularizedWeibullResetTheta alpha) *
          Delta * (lambda0 + Delta) ^ (m - 1)) :
    let theta := regularizedWeibullResetTheta alpha
    (∀ age ∈ Set.Ici (0 : ℝ),
      0 < regularizedWeibullHazard lambda0 Delta tau alpha age ∧
        regularizedWeibullHazard lambda0 Delta tau alpha age <=
          lambda0 + Delta) ∧
    HazardMetricLipschitzOnNonneg (|alpha - 1| / tau) Delta
      (regularizedWeibullHazard lambda0 Delta tau alpha) ∧
    theta * Delta < Delta ∧
    (∀ a, 0 <= a -> ∀ b, 0 <= b ->
      positiveResetExcess (|alpha - 1| / tau)
          (regularizedWeibullHazard lambda0 Delta tau alpha) a b <=
        (theta * Delta) * boundedAgeCost (|alpha - 1| / tau) a b) ∧
    ((((m - 1 : ℕ) : ℝ) * Delta + theta * Delta) *
        (lambda0 + Delta) ^ (m - 1) < lambda0 ^ m) ∧
    regularizedWeibullResetTheta (1 / 2 : ℝ) =
      1 / (3 * Real.sqrt 3) := by
  dsimp only
  have hTheta := regularizedWeibullResetTheta_pos_lt_one
    alpha halpha halphaOne
  refine ⟨?_, regularizedWeibullHazard_metricModulus
    lambda0 Delta tau alpha hDelta.le htau halpha halphaOne,
    (by simpa using mul_lt_mul_of_pos_right hTheta.2 hDelta), ?_, ?_,
    regularizedWeibullResetTheta_one_half⟩
  · intro age hage
    have hrange := regularizedWeibullHazard_range
      lambda0 Delta tau alpha age halpha halphaOne hDelta.le hage htau
    exact ⟨hlambda0.trans_le hrange.1, hrange.2⟩
  · exact regularizedWeibull_resetAwareModulus
      lambda0 Delta tau alpha hDelta.le htau halpha halphaOne
  · calc
      ((((m - 1 : ℕ) : ℝ) * Delta +
          regularizedWeibullResetTheta alpha * Delta) *
          (lambda0 + Delta) ^ (m - 1)) =
        ((((m - 1 : ℕ) : ℝ) + regularizedWeibullResetTheta alpha) *
          Delta * (lambda0 + Delta) ^ (m - 1)) := by ring
      _ < lambda0 ^ m := hCriterion

section Hyperexponential

variable {K : Type*} [Fintype K]

noncomputable def hyperexponentialDenominator
    (weight rate : K → ℝ) (age : ℝ) : ℝ :=
  ∑ i, weight i * Real.exp (-rate i * age)

noncomputable def hyperexponentialNumerator
    (weight rate : K → ℝ) (age : ℝ) : ℝ :=
  ∑ i, weight i * rate i * Real.exp (-rate i * age)

noncomputable def hyperexponentialSecondNumerator
    (weight rate : K → ℝ) (age : ℝ) : ℝ :=
  ∑ i, weight i * rate i ^ 2 * Real.exp (-rate i * age)

noncomputable def hyperexponentialHazard
    (weight rate : K → ℝ) (age : ℝ) : ℝ :=
  hyperexponentialNumerator weight rate age /
    hyperexponentialDenominator weight rate age

noncomputable def hyperexponentialPosterior
    (weight rate : K → ℝ) (age : ℝ) (i : K) : ℝ :=
  weight i * Real.exp (-rate i * age) /
    hyperexponentialDenominator weight rate age

theorem hyperexponentialDenominator_pos
    (weight rate : K → ℝ) (age : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1) :
    0 < hyperexponentialDenominator weight rate age := by
  have huniv : (Finset.univ : Finset K).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : (∑ i, weight i) = 0 := by simp [hempty]
    linarith
  unfold hyperexponentialDenominator
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hweight i) (Real.exp_pos _)) huniv

theorem hyperexponentialPosterior_nonneg
    (weight rate : K → ℝ) (age : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1) (i : K) :
    0 ≤ hyperexponentialPosterior weight rate age i := by
  unfold hyperexponentialPosterior
  exact div_nonneg (mul_nonneg (hweight i).le (Real.exp_pos _).le)
    (hyperexponentialDenominator_pos weight rate age hweight hsum).le

theorem sum_hyperexponentialPosterior
    (weight rate : K → ℝ) (age : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1) :
    ∑ i, hyperexponentialPosterior weight rate age i = 1 := by
  have hD := (hyperexponentialDenominator_pos weight rate age hweight hsum).ne'
  unfold hyperexponentialPosterior hyperexponentialDenominator
  rw [← Finset.sum_div]
  exact div_self hD

theorem finiteWeightedMean_hyperexponentialPosterior
    (weight rate : K → ℝ) (age : ℝ) :
    finiteWeightedMean (hyperexponentialPosterior weight rate age) rate =
      hyperexponentialHazard weight rate age := by
  unfold finiteWeightedMean hyperexponentialPosterior hyperexponentialHazard
  unfold hyperexponentialNumerator
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem hyperexponentialHazard_range
    (weight rate : K → ℝ) (lower upper age : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1)
    (hrate : ∀ i, rate i ∈ Set.Icc lower upper) :
    hyperexponentialHazard weight rate age ∈ Set.Icc lower upper := by
  rw [← finiteWeightedMean_hyperexponentialPosterior]
  exact finiteWeightedMean_mem_Icc _ _ lower upper
    (fun i ↦ hyperexponentialPosterior_nonneg weight rate age hweight hsum i)
    (sum_hyperexponentialPosterior weight rate age hweight hsum) hrate

theorem hyperexponentialDenominator_hasDerivAt
    (weight rate : K → ℝ) (age : ℝ) :
    HasDerivAt (hyperexponentialDenominator weight rate)
      (-hyperexponentialNumerator weight rate age) age := by
  have hterm : ∀ i, HasDerivAt
      (fun x : ℝ ↦ weight i * Real.exp (-rate i * x))
      (-(weight i * rate i * Real.exp (-rate i * age))) age := by
    intro i
    convert ((Real.hasDerivAt_exp (-rate i * age)).comp age
      ((hasDerivAt_id age).const_mul (-rate i))).const_mul (weight i) using 1
    all_goals ring
  unfold hyperexponentialDenominator hyperexponentialNumerator
  simpa only [Finset.sum_neg_distrib] using
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset K))
      (fun i _ ↦ hterm i))

theorem hyperexponentialNumerator_hasDerivAt
    (weight rate : K → ℝ) (age : ℝ) :
    HasDerivAt (hyperexponentialNumerator weight rate)
      (-hyperexponentialSecondNumerator weight rate age) age := by
  have hterm : ∀ i, HasDerivAt
      (fun x : ℝ ↦ weight i * rate i * Real.exp (-rate i * x))
      (-(weight i * rate i ^ 2 * Real.exp (-rate i * age))) age := by
    intro i
    convert ((Real.hasDerivAt_exp (-rate i * age)).comp age
      ((hasDerivAt_id age).const_mul (-rate i))).const_mul
        (weight i * rate i) using 1
    all_goals ring
  unfold hyperexponentialNumerator hyperexponentialSecondNumerator
  simpa only [Finset.sum_neg_distrib] using
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset K))
      (fun i _ ↦ hterm i))

theorem finiteWeightedSecondMoment_hyperexponentialPosterior
    (weight rate : K → ℝ) (age : ℝ) :
    (∑ i, hyperexponentialPosterior weight rate age i * rate i ^ 2) =
      hyperexponentialSecondNumerator weight rate age /
        hyperexponentialDenominator weight rate age := by
  unfold hyperexponentialPosterior hyperexponentialSecondNumerator
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem hyperexponentialHazard_hasDerivAt
    (weight rate : K → ℝ) (age : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1) :
    HasDerivAt (hyperexponentialHazard weight rate)
      (-finiteWeightedVariance
        (hyperexponentialPosterior weight rate age) rate) age := by
  have hDpos := hyperexponentialDenominator_pos weight rate age hweight hsum
  have hD : hyperexponentialDenominator weight rate age ≠ 0 := hDpos.ne'
  have hquot := (hyperexponentialNumerator_hasDerivAt weight rate age).div
    (hyperexponentialDenominator_hasDerivAt weight rate age) hD
  rw [finiteWeightedVariance_eq_secondMoment_sub_sq _ _
    (sum_hyperexponentialPosterior weight rate age hweight hsum)]
  rw [finiteWeightedSecondMoment_hyperexponentialPosterior,
    finiteWeightedMean_hyperexponentialPosterior]
  unfold hyperexponentialHazard at hquot ⊢
  convert hquot using 1
  field_simp [hD]
  ring

theorem abs_hyperexponentialHazard_deriv_le
    (weight rate : K → ℝ) (lower upper age : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1)
    (hrate : ∀ i, rate i ∈ Set.Icc lower upper) :
    |finiteWeightedVariance (hyperexponentialPosterior weight rate age) rate| ≤
      (upper - lower) ^ 2 / 4 := by
  have hnonneg : 0 ≤ finiteWeightedVariance
      (hyperexponentialPosterior weight rate age) rate :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (hyperexponentialPosterior_nonneg weight rate age hweight hsum i) (sq_nonneg _)
  rw [abs_of_nonneg hnonneg]
  exact finiteWeightedVariance_le_quarter_range_sq _ _ lower upper
    (fun i ↦ hyperexponentialPosterior_nonneg weight rate age hweight hsum i)
    (sum_hyperexponentialPosterior weight rate age hweight hsum) hrate

theorem hyperexponentialHazard_lipschitz
    (weight rate : K → ℝ) (lower upper : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1)
    (hrate : ∀ i, rate i ∈ Set.Icc lower upper) :
    ∀ a b : ℝ,
      |hyperexponentialHazard weight rate a -
        hyperexponentialHazard weight rate b| ≤
      ((upper - lower) ^ 2 / 4) * |a - b| := by
  intro a b
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ)
    (f := hyperexponentialHazard weight rate)
    (f' := fun x ↦ -finiteWeightedVariance
      (hyperexponentialPosterior weight rate x) rate)
    (fun x _ ↦ (hyperexponentialHazard_hasDerivAt
      weight rate x hweight hsum).hasDerivWithinAt)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_neg]
      exact abs_hyperexponentialHazard_deriv_le
        weight rate lower upper x hweight hsum hrate)
    convex_univ (Set.mem_univ a) (Set.mem_univ b)
  simpa only [Real.norm_eq_abs, abs_sub_comm] using hmv

theorem hyperexponentialHazard_oscillation
    (weight rate : K → ℝ) (lower upper : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1)
    (hrate : ∀ i, rate i ∈ Set.Icc lower upper) :
    ∀ a b : ℝ,
      |hyperexponentialHazard weight rate a -
        hyperexponentialHazard weight rate b| ≤ upper - lower := by
  intro a b
  have ha := hyperexponentialHazard_range
    weight rate lower upper a hweight hsum hrate
  have hb := hyperexponentialHazard_range
    weight rate lower upper b hweight hsum hrate
  rcases ha with ⟨haLower, haUpper⟩
  rcases hb with ⟨hbLower, hbUpper⟩
  rw [abs_le]
  constructor <;> linarith

theorem hyperexponentialHazard_metricModulus
    (weight rate : K → ℝ) (lower upper : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1)
    (hrate : ∀ i, rate i ∈ Set.Icc lower upper)
    (hrange : 0 < upper - lower) :
    HazardMetricLipschitzOnNonneg ((upper - lower) / 4) (upper - lower)
      (hyperexponentialHazard weight rate) := by
  have heta : 0 < (upper - lower) / 4 := div_pos hrange (by norm_num)
  have hmetric := hazardMetricLipschitzOnNonneg_of_lipschitz_and_oscillation
    ((upper - lower) / 4) ((upper - lower) ^ 2 / 4) (upper - lower)
    (hyperexponentialHazard weight rate) heta
    (fun a _ b _ ↦ hyperexponentialHazard_lipschitz
      weight rate lower upper hweight hsum hrate a b)
    (fun a _ b _ ↦ hyperexponentialHazard_oscillation
      weight rate lower upper hweight hsum hrate a b)
  have hratio : ((upper - lower) ^ 2 / 4) / ((upper - lower) / 4) =
      upper - lower := by
    field_simp [hrange.ne']
  simpa only [hratio, max_self] using hmetric

/-- Complete finite hyperexponential range, derivative-as-variance, sharp
derivative bound, and bounded-age metric modulus lemma from the manuscript. -/
theorem hyperexponential_modulus
    (weight rate : K → ℝ) (lower upper : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1)
    (hrate : ∀ i, rate i ∈ Set.Icc lower upper) :
    (∀ age : ℝ, hyperexponentialHazard weight rate age ∈ Set.Icc lower upper) ∧
    (∀ age : ℝ,
      HasDerivAt (hyperexponentialHazard weight rate)
        (-finiteWeightedVariance
          (hyperexponentialPosterior weight rate age) rate) age ∧
      |finiteWeightedVariance
          (hyperexponentialPosterior weight rate age) rate| ≤
        (upper - lower) ^ 2 / 4) ∧
    (0 < upper - lower →
      HazardMetricLipschitzOnNonneg ((upper - lower) / 4) (upper - lower)
        (hyperexponentialHazard weight rate)) ∧
    (upper - lower = 0 →
      ∀ a b : ℝ, hyperexponentialHazard weight rate a =
        hyperexponentialHazard weight rate b) := by
  refine ⟨fun age ↦ hyperexponentialHazard_range
      weight rate lower upper age hweight hsum hrate,
    fun age ↦ ⟨hyperexponentialHazard_hasDerivAt
      weight rate age hweight hsum,
      abs_hyperexponentialHazard_deriv_le
        weight rate lower upper age hweight hsum hrate⟩,
    fun hDelta ↦ hyperexponentialHazard_metricModulus
      weight rate lower upper hweight hsum hrate hDelta, ?_⟩
  intro hDelta a b
  have ha := hyperexponentialHazard_range
    weight rate lower upper a hweight hsum hrate
  have hb := hyperexponentialHazard_range
    weight rate lower upper b hweight hsum hrate
  rcases ha with ⟨haLower, haUpper⟩
  rcases hb with ⟨hbLower, hbUpper⟩
  linarith

/-! ## Explicit hyperexponential contraction constants -/

noncomputable def hyperexponentialBetaHat
    (c lower Delta : ℝ) : ℝ := c * (lower - Delta)

noncomputable def hyperexponentialAHat
    (m : ℕ) (lower Delta : ℝ) : ℝ :=
  (lower + Delta) ^ m / lower ^ (m - 1)

noncomputable def hyperexponentialBHat
    (m : ℕ) (c lower Delta : ℝ) : ℝ :=
  ((Delta / 4 + c * (lower + Delta)) * ((m : ℝ) - 1) *
      (lower + Delta) ^ (m - 1) * Delta) /
    (lower ^ m * c * (lower - Delta))

noncomputable def hyperexponentialQHat
    (m : ℕ) (c lower Delta : ℝ) : ℝ :=
  hyperexponentialAHat m lower Delta /
      (hyperexponentialAHat m lower Delta +
        hyperexponentialBetaHat c lower Delta) +
    hyperexponentialBHat m c lower Delta

theorem hyperexponentialQHat_zero
    (m : ℕ) (c lower : ℝ) (hm : 1 ≤ m)
    (hc : 0 < c) (hlower : 0 < lower) :
    hyperexponentialQHat m c lower 0 = 1 / (1 + c) := by
  have hlowerPow : lower ^ (m - 1) ≠ 0 :=
    pow_ne_zero _ hlower.ne'
  have hpow : lower ^ m / lower ^ (m - 1) = lower := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [pow_succ, hlower.ne', mul_div_cancel_left₀]
  unfold hyperexponentialQHat hyperexponentialAHat
    hyperexponentialBetaHat hyperexponentialBHat
  simp only [add_zero, zero_div, mul_zero, add_zero]
  rw [hpow]
  have hden : lower + lower * c ≠ 0 := by positivity
  simp only [sub_zero]
  field_simp [hden, hlower.ne', (by linarith : 1 + c ≠ 0)]

theorem continuousAt_hyperexponentialQHat_zero
    (m : ℕ) (c lower : ℝ) (hm : 1 ≤ m)
    (hc : 0 < c) (hlower : 0 < lower) :
    ContinuousAt (hyperexponentialQHat m c lower) 0 := by
  have hA0 : hyperexponentialAHat m lower 0 = lower := by
    unfold hyperexponentialAHat
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [pow_succ, hlower.ne', mul_div_cancel_left₀]
  have hdenA : hyperexponentialAHat m lower 0 +
      hyperexponentialBetaHat c lower 0 ≠ 0 := by
    rw [hA0]
    unfold hyperexponentialBetaHat
    simp only [sub_zero]
    nlinarith [mul_pos hc hlower]
  have hdenB : lower ^ m * c * (lower - 0) ≠ 0 := by
    simpa only [sub_zero] using
      (mul_ne_zero (mul_ne_zero (pow_ne_zero m hlower.ne') hc.ne') hlower.ne')
  have hA : ContinuousAt (hyperexponentialAHat m lower) 0 := by
    unfold hyperexponentialAHat
    exact ((continuousAt_const.add continuousAt_id).pow m).div_const _
  have hBeta : ContinuousAt (hyperexponentialBetaHat c lower) 0 := by
    unfold hyperexponentialBetaHat
    fun_prop
  have hB : ContinuousAt (hyperexponentialBHat m c lower) 0 := by
    unfold hyperexponentialBHat
    apply ContinuousAt.div₀
    · fun_prop
    · fun_prop
    · exact hdenB
  unfold hyperexponentialQHat
  exact (hA.div₀ (hA.add hBeta) hdenA).add hB

/-- For every fixed interaction order and positive refresh multiplier, the
fully explicit hyperexponential bound is strictly contractive throughout a
nonempty open neighborhood of the exponential point. -/
theorem hyperexponentialQHat_eventually_lt_one
    (m : ℕ) (c lower : ℝ) (hm : 1 ≤ m)
    (hc : 0 < c) (hlower : 0 < lower) :
    ∀ᶠ Delta in nhds (0 : ℝ),
      Delta < lower ∧ hyperexponentialQHat m c lower Delta < 1 := by
  have hvalue : (1 : ℝ) / (1 + c) < 1 := by
    have hc1 : 1 < 1 + c := by linarith
    exact (div_lt_one (by linarith : 0 < 1 + c)).2 hc1
  have hQ : Tendsto (hyperexponentialQHat m c lower) (nhds 0)
      (nhds (1 / (1 + c))) := by
    rw [← hyperexponentialQHat_zero m c lower hm hc hlower]
    exact continuousAt_hyperexponentialQHat_zero m c lower hm hc hlower
  filter_upwards [tendsto_id.eventually (eventually_lt_nhds hlower),
    hQ.eventually (eventually_lt_nhds hvalue)] with Delta hDelta hQDelta
  exact ⟨hDelta, hQDelta⟩

noncomputable def regularizedWeibullBHat
    (m : ℕ) (c lower eta Delta : ℝ) : ℝ :=
  ((eta + c * (lower + Delta)) * ((m : ℝ) - 1) *
      (lower + Delta) ^ (m - 1) * Delta) /
    (lower ^ m * c * (lower - Delta))

noncomputable def regularizedWeibullQHat
    (m : ℕ) (c lower eta Delta : ℝ) : ℝ :=
  hyperexponentialAHat m lower Delta /
      (hyperexponentialAHat m lower Delta +
        hyperexponentialBetaHat c lower Delta) +
    regularizedWeibullBHat m c lower eta Delta

theorem regularizedWeibullQHat_zero
    (m : ℕ) (c lower eta : ℝ) (hm : 1 ≤ m)
    (hc : 0 < c) (hlower : 0 < lower) :
    regularizedWeibullQHat m c lower eta 0 = 1 / (1 + c) := by
  have hpow : lower ^ m / lower ^ (m - 1) = lower := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [pow_succ, hlower.ne', mul_div_cancel_left₀]
  unfold regularizedWeibullQHat hyperexponentialAHat
    hyperexponentialBetaHat regularizedWeibullBHat
  simp only [add_zero, zero_div, mul_zero]
  rw [hpow]
  simp only [sub_zero]
  have hden : lower + lower * c ≠ 0 := by positivity
  field_simp [hden, hlower.ne', (by linarith : 1 + c ≠ 0)]

theorem continuousAt_regularizedWeibullQHat_zero
    (m : ℕ) (c lower eta : ℝ) (hm : 1 ≤ m)
    (hc : 0 < c) (hlower : 0 < lower) :
    ContinuousAt (regularizedWeibullQHat m c lower eta) 0 := by
  have hA0 : hyperexponentialAHat m lower 0 = lower := by
    unfold hyperexponentialAHat
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [pow_succ, hlower.ne', mul_div_cancel_left₀]
  have hdenA : hyperexponentialAHat m lower 0 +
      hyperexponentialBetaHat c lower 0 ≠ 0 := by
    rw [hA0]
    unfold hyperexponentialBetaHat
    simp only [sub_zero]
    nlinarith [mul_pos hc hlower]
  have hdenB : lower ^ m * c * (lower - 0) ≠ 0 := by
    simpa only [sub_zero] using
      (mul_ne_zero (mul_ne_zero (pow_ne_zero m hlower.ne') hc.ne') hlower.ne')
  have hA : ContinuousAt (hyperexponentialAHat m lower) 0 := by
    unfold hyperexponentialAHat
    exact ((continuousAt_const.add continuousAt_id).pow m).div_const _
  have hBeta : ContinuousAt (hyperexponentialBetaHat c lower) 0 := by
    unfold hyperexponentialBetaHat
    fun_prop
  have hB : ContinuousAt (regularizedWeibullBHat m c lower eta) 0 := by
    unfold regularizedWeibullBHat
    apply ContinuousAt.div₀
    · fun_prop
    · fun_prop
    · exact hdenB
  unfold regularizedWeibullQHat
  exact (hA.div₀ (hA.add hBeta) hdenA).add hB

theorem regularizedWeibullQHat_eventually_lt_one
    (m : ℕ) (c lower eta : ℝ) (hm : 1 ≤ m)
    (hc : 0 < c) (hlower : 0 < lower) :
    ∀ᶠ Delta in nhds (0 : ℝ),
      Delta < lower ∧ regularizedWeibullQHat m c lower eta Delta < 1 := by
  have hvalue : (1 : ℝ) / (1 + c) < 1 := by
    exact (div_lt_one (by linarith : 0 < 1 + c)).2 (by linarith)
  have hQ : Tendsto (regularizedWeibullQHat m c lower eta) (nhds 0)
      (nhds (1 / (1 + c))) := by
    rw [← regularizedWeibullQHat_zero m c lower eta hm hc hlower]
    exact continuousAt_regularizedWeibullQHat_zero
      m c lower eta hm hc hlower
  filter_upwards [tendsto_id.eventually (eventually_lt_nhds hlower),
    hQ.eventually (eventually_lt_nhds hvalue)] with Delta hDelta hQDelta
  exact ⟨hDelta, hQDelta⟩

theorem hyperexponentialQHat_three_body_example :
    hyperexponentialQHat 3 1 1 (1 / 10 : ℝ) < 9 / 10 := by
  norm_num [hyperexponentialQHat, hyperexponentialAHat,
    hyperexponentialBetaHat, hyperexponentialBHat]

theorem regularizedWeibullQHat_bursty_example :
    regularizedWeibullQHat 3 1 1 (1 / 20 : ℝ) (1 / 10 : ℝ) <
      907 / 1000 := by
  norm_num [regularizedWeibullQHat, hyperexponentialAHat,
    hyperexponentialBetaHat, regularizedWeibullBHat]

end Hyperexponential

end Renewal
