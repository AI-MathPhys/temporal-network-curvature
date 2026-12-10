import Renewal.AgePDEWellPosed
import Renewal.TransportReward
import Mathlib.Analysis.ODE.Gronwall

/-!
# Reset-aware contraction algebra for the nonlinear age equation

This file formalizes the pointwise signed-reset estimate and the deterministic
Gronwall step used in the manuscript's global age-PDE contraction proof.  It
does not assume the analytic `AgePDEContraction` interface.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace Renewal.AgePDE

noncomputable section

/-- The bounded age metric `1 ∧ η |a-b|`. -/
def boundedAgeCost (η a b : ℝ) : ℝ := min 1 (η * |a - b|)

theorem boundedAgeCost_nonneg {η a b : ℝ} (hη : 0 ≤ η) :
    0 ≤ boundedAgeCost η a b := by
  unfold boundedAgeCost
  exact le_min zero_le_one (mul_nonneg hη (abs_nonneg _))

@[simp] theorem boundedAgeCost_self (η a : ℝ) : boundedAgeCost η a a = 0 := by
  simp [boundedAgeCost]

theorem boundedAgeCost_comm (η a b : ℝ) :
    boundedAgeCost η a b = boundedAgeCost η b a := by
  unfold boundedAgeCost
  rw [abs_sub_comm]

theorem boundedAgeCost_le_one (η a b : ℝ) : boundedAgeCost η a b ≤ 1 := by
  exact min_le_left _ _

/-- The truncated linear age cost is a pseudometric for every nonnegative
scale. -/
theorem boundedAgeCost_triangle (η a b c : ℝ) (hη : 0 ≤ η) :
    boundedAgeCost η a c ≤
      boundedAgeCost η a b + boundedAgeCost η b c := by
  by_cases hlarge : 1 ≤ boundedAgeCost η a b + boundedAgeCost η b c
  · exact (boundedAgeCost_le_one η a c).trans hlarge
  · have hablt : η * |a - b| < 1 := by
      by_contra hab
      have hab' : 1 ≤ η * |a - b| := le_of_not_gt hab
      have hcost : boundedAgeCost η a b = 1 := by
        unfold boundedAgeCost
        exact min_eq_left hab'
      have hbc0 := boundedAgeCost_nonneg (a := b) (b := c) hη
      linarith
    have hbclt : η * |b - c| < 1 := by
      by_contra hbc
      have hbc' : 1 ≤ η * |b - c| := le_of_not_gt hbc
      have hcost : boundedAgeCost η b c = 1 := by
        unfold boundedAgeCost
        exact min_eq_left hbc'
      have hab0 := boundedAgeCost_nonneg (a := a) (b := b) hη
      linarith
    simp only [boundedAgeCost]
    rw [show min 1 (η * |a - b|) = η * |a - b| by
      exact min_eq_right hablt.le]
    rw [show min 1 (η * |b - c|) = η * |b - c| by
      exact min_eq_right hbclt.le]
    exact (min_le_right _ _).trans <| by
      have habs : |a - c| ≤ |a - b| + |b - c| := by
        calc
          |a - c| = |(a - b) + (b - c)| := by ring_nf
          _ ≤ |a - b| + |b - c| := abs_add_le _ _
      nlinarith

/-- If both ages are at least `aStar`, the reset triangle slack contains the
full truncated distance from the reset state to `aStar`. -/
theorem boundedAgeCost_triangleSlack_lower
    (η aStar a b : ℝ) (hη : 0 ≤ η) (haStar : 0 ≤ aStar)
    (ha : aStar ≤ a) (hb : aStar ≤ b) :
    min 1 (η * aStar) ≤
      Renewal.TransportReward.triangleSlack (boundedAgeCost η) a b := by
  have ha0 : 0 ≤ a := haStar.trans ha
  have hb0 : 0 ≤ b := haStar.trans hb
  wlog hab : a ≤ b generalizing a b
  · rw [show Renewal.TransportReward.triangleSlack (boundedAgeCost η) a b =
        Renewal.TransportReward.triangleSlack (boundedAgeCost η) b a by
      unfold Renewal.TransportReward.triangleSlack
      rw [boundedAgeCost_comm η 0 b, boundedAgeCost_comm η b a,
        boundedAgeCost_comm η a 0]
      ring]
    exact this b a hb ha hb0 ha0 (le_of_not_ge hab)
  have hresetDom : boundedAgeCost η a b ≤ boundedAgeCost η 0 b := by
    unfold boundedAgeCost
    apply min_le_min_left
    rw [abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (by linarith : 0 - b ≤ 0)]
    exact mul_le_mul_of_nonneg_left (by linarith) hη
  have hfloor : min 1 (η * aStar) ≤ boundedAgeCost η a 0 := by
    unfold boundedAgeCost
    rw [sub_zero, abs_of_nonneg ha0]
    exact min_le_min_left 1 (mul_le_mul_of_nonneg_left ha hη)
  unfold Renewal.TransportReward.triangleSlack
  linarith

/-- A common core of reset coordinates gives the sunflower overlap-slack
lower bound in the manuscript. -/
theorem overlapReward_boundedAgeCost_core_lower
    {V : Type*} [Fintype V] [DecidableEq V]
    (weight : V → ℝ) (η aStar : ℝ)
    (e f core : Finset V) (x y : V → ℝ)
    (hη : 0 ≤ η) (haStar : 0 ≤ aStar)
    (hweight : ∀ u, 0 ≤ weight u)
    (hcore : core ⊆ e ∩ f)
    (hx : ∀ u ∈ core, aStar ≤ x u)
    (hy : ∀ u ∈ core, aStar ≤ y u) :
    min 1 (η * aStar) * (∑ u ∈ core, weight u) ≤
      Renewal.TransportReward.overlapReward weight (boundedAgeCost η) e f x y := by
  rw [Renewal.TransportReward.overlapReward_eq_intersection weight
    (boundedAgeCost η) (boundedAgeCost_self η 0)]
  rw [Finset.mul_sum]
  simp_rw [mul_comm (min 1 (η * aStar))]
  calc
    (∑ u ∈ core, weight u * min 1 (η * aStar)) ≤
        ∑ u ∈ core, weight u *
          Renewal.TransportReward.triangleSlack (boundedAgeCost η) (x u) (y u) := by
      apply Finset.sum_le_sum
      intro u hu
      exact mul_le_mul_of_nonneg_left
        (boundedAgeCost_triangleSlack_lower η aStar (x u) (y u) hη haStar
          (hx u hu) (hy u hu)) (hweight u)
    _ ≤ ∑ u ∈ e ∩ f, weight u *
          Renewal.TransportReward.triangleSlack (boundedAgeCost η) (x u) (y u) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hcore
      intro u _ _
      exact mul_nonneg (hweight u) (by
        unfold Renewal.TransportReward.triangleSlack
        linarith [boundedAgeCost_triangle η (x u) 0 (y u) hη])

/-- Residual-product form of the explicit single-coordinate overlap bound.
The positive-mass assumptions are necessary because `meanProductReward` is
defined to be zero when either residual measure vanishes. -/
theorem meanOverlapReward_boundedAgeCost_single_lower
    {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Finset V → ℝ) (weight : V → ℝ)
    (η aStar weightStar : ℝ) (x y : V → ℝ)
    (hη : 0 ≤ η) (haStar : 0 ≤ aStar)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (hP : 0 < Renewal.TransportOptimization.totalMass p)
    (hQ : 0 < Renewal.TransportOptimization.totalMass q)
    (hweight : ∀ u, 0 ≤ weight u)
    (hoverlap : ∀ e f, 0 < p e → 0 < q f →
      ∃ u ∈ e ∩ f,
        weightStar ≤ weight u ∧ aStar ≤ x u ∧ aStar ≤ y u) :
    weightStar * min 1 (η * aStar) ≤
      Renewal.TransportOptimization.meanProductReward p q
        (fun e f ↦ Renewal.TransportReward.overlapReward
          weight (boundedAgeCost η) e f x y) := by
  apply Renewal.TransportOptimization.le_meanProductReward_of_le_on_positive_support
    p q _ _ hp hq hP hQ
  intro e f hpe hqf
  obtain ⟨u, hu, hwu, hxu, hyu⟩ := hoverlap e f hpe hqf
  have hcore := overlapReward_boundedAgeCost_core_lower weight η aStar e f {u}
    x y hη haStar hweight (by simpa using hu)
    (by simpa using hxu) (by simpa using hyu)
  have hminNonneg : 0 ≤ min 1 (η * aStar) :=
    le_min zero_le_one (mul_nonneg hη haStar)
  calc
    weightStar * min 1 (η * aStar) =
        min 1 (η * aStar) * weightStar := by ring
    _ ≤ min 1 (η * aStar) * weight u :=
      mul_le_mul_of_nonneg_left hwu hminNonneg
    _ ≤ Renewal.TransportReward.overlapReward
        weight (boundedAgeCost η) e f x y := by simpa using hcore

/-- Residual-product sunflower bound for a fixed common core. -/
theorem meanOverlapReward_boundedAgeCost_core_lower
    {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Finset V → ℝ) (weight : V → ℝ)
    (η aStar : ℝ) (core : Finset V) (x y : V → ℝ)
    (hη : 0 ≤ η) (haStar : 0 ≤ aStar)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (hP : 0 < Renewal.TransportOptimization.totalMass p)
    (hQ : 0 < Renewal.TransportOptimization.totalMass q)
    (hweight : ∀ u, 0 ≤ weight u)
    (hcore : ∀ e f, 0 < p e → 0 < q f → core ⊆ e ∩ f)
    (hx : ∀ u ∈ core, aStar ≤ x u)
    (hy : ∀ u ∈ core, aStar ≤ y u) :
    min 1 (η * aStar) * (∑ u ∈ core, weight u) ≤
      Renewal.TransportOptimization.meanProductReward p q
        (fun e f ↦ Renewal.TransportReward.overlapReward
          weight (boundedAgeCost η) e f x y) := by
  apply Renewal.TransportOptimization.le_meanProductReward_of_le_on_positive_support
    p q _ _ hp hq hP hQ
  intro e f hpe hqf
  exact overlapReward_boundedAgeCost_core_lower weight η aStar e f core x y
    hη haStar hweight (hcore e f hpe hqf) hx hy

/-- The two explicit overlap-slack bounds of Proposition
`prop:explicit-overlap-slack`: a pair-dependent common coordinate gives the
single-weight lower bound, while a fixed common core gives the sunflower
sum. -/
theorem explicit_overlap_slack
    {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Finset V -> ℝ) (weight : V -> ℝ)
    (η aStar weightStar : ℝ) (core : Finset V) (x y : V -> ℝ)
    (hη : 0 <= η) (haStar : 0 < aStar) (_hweightStar : 0 < weightStar)
    (hp : ∀ e, 0 <= p e) (hq : ∀ f, 0 <= q f)
    (hP : 0 < Renewal.TransportOptimization.totalMass p)
    (hQ : 0 < Renewal.TransportOptimization.totalMass q)
    (hweight : ∀ u, 0 <= weight u) :
    ((∀ e f, 0 < p e -> 0 < q f ->
        ∃ u ∈ e ∩ f,
          weightStar <= weight u ∧ aStar <= x u ∧ aStar <= y u) ->
      weightStar * min 1 (η * aStar) <=
        Renewal.TransportOptimization.meanProductReward p q
          (fun e f => Renewal.TransportReward.overlapReward
            weight (boundedAgeCost η) e f x y)) ∧
    (((∀ e f, 0 < p e -> 0 < q f -> core ⊆ e ∩ f) ∧
        (∀ u ∈ core, aStar <= x u) ∧
        (∀ u ∈ core, aStar <= y u)) ->
      min 1 (η * aStar) * (∑ u ∈ core, weight u) <=
        Renewal.TransportOptimization.meanProductReward p q
          (fun e f => Renewal.TransportReward.overlapReward
            weight (boundedAgeCost η) e f x y)) := by
  constructor
  · intro hoverlap
    exact meanOverlapReward_boundedAgeCost_single_lower
      p q weight η aStar weightStar x y hη haStar.le hp hq hP hQ
        hweight hoverlap
  · rintro ⟨hcore, hx, hy⟩
    exact meanOverlapReward_boundedAgeCost_core_lower
      p q weight η aStar core x y hη haStar.le hp hq hP hQ hweight
        hcore hx hy

/-- A bounded positive hazard has a bare mean between the same bounds under
every probability density slice. -/
theorem bareMean_mem_hazard_bounds
    (hazard : ℝ → ℝ) (density : ℝ → ℝ → ℝ) (hminus hplus t : ℝ)
    (hhminus : 0 ≤ hminus)
    (hhazardMeasurable : Measurable hazard)
    (hhazardBounds : ∀ a ∈ Set.Ici (0 : ℝ),
      hminus ≤ hazard a ∧ hazard a ≤ hplus)
    (hdensity : IsProbabilityDensitySlice density t) :
    bareMean hazard density t ∈ Set.Icc hminus hplus := by
  have hhazardAbs : ∀ a ∈ Set.Ici (0 : ℝ), |hazard a| ≤ hplus := by
    intro a ha
    rw [abs_of_nonneg (hhminus.trans (hhazardBounds a ha).1)]
    exact (hhazardBounds a ha).2
  have hprod : Integrable (fun a ↦ hazard a * density a t)
      (volume.restrict (Set.Ici (0 : ℝ))) := by
    apply hdensity.1.bdd_mul hhazardMeasurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
    simpa [Real.norm_eq_abs] using hhazardAbs a ha
  constructor
  · unfold bareMean
    calc
      hminus = ∫ a in Set.Ici (0 : ℝ), hminus * density a t := by
        rw [integral_const_mul, hdensity.2.2, mul_one]
      _ ≤ ∫ a in Set.Ici (0 : ℝ), hazard a * density a t := by
        apply integral_mono_ae (hdensity.1.const_mul hminus) hprod
        filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
        exact mul_le_mul_of_nonneg_right (hhazardBounds a ha).1
          (hdensity.2.1 a ha)
  · unfold bareMean
    calc
      (∫ a in Set.Ici (0 : ℝ), hazard a * density a t) ≤
          ∫ a in Set.Ici (0 : ℝ), hplus * density a t := by
        apply integral_mono_ae hprod (hdensity.1.const_mul hplus)
        filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
        exact mul_le_mul_of_nonneg_right (hhazardBounds a ha).2
          (hdensity.2.1 a ha)
      _ = hplus := by rw [integral_const_mul, hdensity.2.2, mul_one]

/-- Metric Lipschitz hypothesis for the hazard.  This is the literal
inequality encoded by the manuscript's modulus `ℓ_{h,η}`. -/
def HazardMetricLipschitz (η ell : ℝ) (hazard : ℝ → ℝ) : Prop :=
  ∀ a b, |hazard a - hazard b| ≤ ell * boundedAgeCost η a b

/-- Ordinary Lipschitz control plus a global oscillation bound gives the
exact bounded-age-metric modulus used throughout the manuscript. -/
theorem hazardMetricLipschitz_of_lipschitz_and_oscillation
    (η L C : ℝ) (hazard : ℝ → ℝ)
    (hη : 0 < η)
    (hlip : ∀ a b, |hazard a - hazard b| ≤ L * |a - b|)
    (hosc : ∀ a b, |hazard a - hazard b| ≤ C) :
    HazardMetricLipschitz η (max (L / η) C) hazard := by
  intro a b
  unfold boundedAgeCost
  by_cases hsmall : η * |a - b| ≤ 1
  · rw [min_eq_right hsmall]
    have hmax : L / η ≤ max (L / η) C := le_max_left _ _
    calc
      |hazard a - hazard b| ≤ L * |a - b| := hlip a b
      _ = (L / η) * (η * |a - b|) := by field_simp [hη.ne']
      _ ≤ max (L / η) C * (η * |a - b|) :=
        mul_le_mul_of_nonneg_right hmax (mul_nonneg hη.le (abs_nonneg _))
  · rw [min_eq_left (le_of_not_ge hsmall)]
    simpa only [mul_one] using (hosc a b).trans (le_max_right _ _)

/-- Feedback multiplier written with the manuscript exponent `k = m-1`. -/
def feedbackPower (rho : ℝ) (k : ℕ) (M : ℝ) : ℝ := (M / rho) ^ k

/-- Exact Lipschitz coefficient for the feedback power on `[0,hplus]`. -/
def feedbackPowerLipschitzCoefficient (rho hplus : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * (hplus / rho) ^ (k - 1) / rho

theorem feedbackPower_bounds
    (rho hminus hplus M : ℝ) (k : ℕ) (hrho : 0 < rho)
    (hhminus : 0 ≤ hminus) (hM : M ∈ Set.Icc hminus hplus) :
    feedbackPower rho k M ∈
      Set.Icc (feedbackPower rho k hminus) (feedbackPower rho k hplus) := by
  have hlow : 0 ≤ hminus / rho := div_nonneg hhminus hrho.le
  have hMlow : hminus / rho ≤ M / rho :=
    div_le_div_of_nonneg_right hM.1 hrho.le
  have hMhigh : M / rho ≤ hplus / rho :=
    div_le_div_of_nonneg_right hM.2 hrho.le
  unfold feedbackPower
  exact ⟨pow_le_pow_left₀ hlow hMlow k,
    pow_le_pow_left₀ (div_nonneg (hhminus.trans hM.1) hrho.le) hMhigh k⟩

theorem feedbackPower_lipschitz
    (rho hplus M N : ℝ) (k : ℕ) (hrho : 0 < rho)
    (hM : M ∈ Set.Icc (0 : ℝ) hplus)
    (hN : N ∈ Set.Icc (0 : ℝ) hplus) :
    |feedbackPower rho k M - feedbackPower rho k N| ≤
      feedbackPowerLipschitzCoefficient rho hplus k * |M - N| := by
  have hx : M / rho ∈ Set.Icc (0 : ℝ) (hplus / rho) :=
    ⟨div_nonneg hM.1 hrho.le, div_le_div_of_nonneg_right hM.2 hrho.le⟩
  have hy : N / rho ∈ Set.Icc (0 : ℝ) (hplus / rho) :=
    ⟨div_nonneg hN.1 hrho.le, div_le_div_of_nonneg_right hN.2 hrho.le⟩
  have hpow := abs_pow_sub_pow_le_on_Icc (M / rho) (N / rho)
    (hplus / rho) k hx hy
  have hdiv : M / rho - N / rho = (M - N) / rho := by ring
  rw [hdiv, abs_div, abs_of_pos hrho] at hpow
  unfold feedbackPower feedbackPowerLipschitzCoefficient
  calc
    |(M / rho) ^ k - (N / rho) ^ k| ≤
        (|M - N| / rho) * (k : ℝ) * (hplus / rho) ^ (k - 1) := hpow
    _ = ((k : ℝ) * (hplus / rho) ^ (k - 1) / rho) * |M - N| := by ring

/-- Signed metric change when only the first age resets. -/
def firstResetChange (η a b : ℝ) : ℝ :=
  boundedAgeCost η 0 b - boundedAgeCost η a b

/-- Signed metric change when only the second age resets. -/
def secondResetChange (η a b : ℝ) : ℝ :=
  boundedAgeCost η a 0 - boundedAgeCost η a b

/-- Positive unmatched-reset contribution for a scalar hazard. -/
def positiveResetExcess (η : ℝ) (hazard : ℝ → ℝ) (a b : ℝ) : ℝ :=
  max (hazard a - hazard b) 0 * max (firstResetChange η a b) 0 +
    max (hazard b - hazard a) 0 * max (secondResetChange η a b) 0

/-- The positive part of either signed reset increment is controlled by the
distance of the younger endpoint from the reset age. -/
theorem max_resetChange_le_min_origin_cost
    (η a b : ℝ) (hη : 0 ≤ η) :
    max (firstResetChange η a b) 0 ≤
        min (boundedAgeCost η 0 a) (boundedAgeCost η 0 b) ∧
      max (secondResetChange η a b) 0 ≤
        min (boundedAgeCost η 0 a) (boundedAgeCost η 0 b) := by
  have h0a := boundedAgeCost_nonneg (a := 0) (b := a) hη
  have h0b := boundedAgeCost_nonneg (a := 0) (b := b) hη
  have hab := boundedAgeCost_nonneg (a := a) (b := b) hη
  have htriab := boundedAgeCost_triangle η 0 a b hη
  have htriba := boundedAgeCost_triangle η 0 b a hη
  have hcomm := boundedAgeCost_comm η b a
  constructor
  · apply max_le
    · apply le_min
      · unfold firstResetChange
        linarith
      · unfold firstResetChange
        linarith
    · exact le_min h0a h0b
  · apply max_le
    · apply le_min
      · unfold secondResetChange
        rw [boundedAgeCost_comm η a 0]
        linarith
      · unfold secondResetChange
        rw [boundedAgeCost_comm η a 0]
        linarith
    · exact le_min h0a h0b

/-- Exact reset geometry: the positive unmatched drift is at most the rate
secant times the reset visibility of the younger age. -/
theorem positiveResetExcess_le_abs_mul_min_origin_cost
    (η : ℝ) (hazard : ℝ → ℝ) (a b : ℝ) (hη : 0 ≤ η) :
    positiveResetExcess η hazard a b ≤
      |hazard a - hazard b| *
        min (boundedAgeCost η 0 a) (boundedAgeCost η 0 b) := by
  let r0 := min (boundedAgeCost η 0 a) (boundedAgeCost η 0 b)
  have hreset := max_resetChange_le_min_origin_cost η a b hη
  have hpos1 : 0 ≤ max (hazard a - hazard b) 0 := le_max_right _ _
  have hpos2 : 0 ≤ max (hazard b - hazard a) 0 := le_max_right _ _
  unfold positiveResetExcess
  calc
    max (hazard a - hazard b) 0 * max (firstResetChange η a b) 0 +
        max (hazard b - hazard a) 0 * max (secondResetChange η a b) 0 ≤
      max (hazard a - hazard b) 0 * r0 +
        max (hazard b - hazard a) 0 * r0 :=
      add_le_add (mul_le_mul_of_nonneg_left hreset.1 hpos1)
        (mul_le_mul_of_nonneg_left hreset.2 hpos2)
    _ = |hazard a - hazard b| * r0 := by
      rw [show hazard b - hazard a = -(hazard a - hazard b) by ring]
      rw [← add_mul, max_zero_add_max_neg_zero_eq_abs_self]

theorem boundedAgeCost_zero_eq_mul_min
    (η a : ℝ) (hη : 0 < η) (ha : 0 ≤ a) :
    boundedAgeCost η 0 a = η * min a η⁻¹ := by
  unfold boundedAgeCost
  have habs : |0 - a| = a := by
    rw [abs_of_nonpos (by linarith : 0 - a ≤ 0)]
    ring
  rw [habs]
  by_cases hsmall : a ≤ η⁻¹
  · rw [min_eq_left hsmall]
    rw [min_eq_right]
    have := mul_le_mul_of_nonneg_left hsmall hη.le
    simpa [hη.ne'] using this
  · have hlarge : η⁻¹ ≤ a := le_of_not_ge hsmall
    rw [min_eq_right hlarge]
    have hprod : η * η⁻¹ = 1 := by field_simp [hη.ne']
    have hone : 1 ≤ η * a := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left hlarge hη.le
    rw [min_eq_left hone, hprod]

/-- A derivative bound weighted by reset visibility controls every secant
from the younger endpoint. -/
theorem abs_secant_mul_min_le_of_derivative_weighted
    (η C : ℝ) (hazard hazardDeriv : ℝ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b)
    (hderiv : ∀ s, 0 ≤ s → HasDerivAt hazard (hazardDeriv s) s)
    (hweighted : ∀ s, 0 ≤ s →
      |hazardDeriv s| * min s η⁻¹ ≤ C) :
    |hazard a - hazard b| * min a η⁻¹ ≤ C * |a - b| := by
  have hcontinuous : ContinuousOn hazard (Set.Icc a b) := by
    intro s hs
    exact (hderiv s (ha.trans hs.1)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope
    hazard hazardDeriv hab hcontinuous
      (fun s hs ↦ hderiv s (ha.trans hs.1.le))
  have hmin : min a η⁻¹ ≤ min s η⁻¹ :=
    min_le_min hs.1.le le_rfl
  have hmul : |hazardDeriv s| * min a η⁻¹ ≤ C :=
    (mul_le_mul_of_nonneg_left hmin (abs_nonneg _)).trans
      (hweighted s (ha.trans hs.1.le))
  have hba : 0 < b - a := sub_pos.mpr hab
  have habs : |a - b| = b - a := by
    rw [abs_of_nonpos (sub_nonpos.mpr hab.le)]
    ring
  have hslopeAbs : |hazardDeriv s| =
      |hazard a - hazard b| / (b - a) := by
    rw [hslope, abs_div, abs_of_pos hba]
    rw [abs_sub_comm]
  rw [hslopeAbs] at hmul
  rw [habs]
  calc
    |hazard a - hazard b| * min a η⁻¹ =
        (|hazard a - hazard b| / (b - a) * min a η⁻¹) * (b - a) := by
      field_simp [hba.ne']
    _ ≤ C * (b - a) := mul_le_mul_of_nonneg_right hmul hba.le

/-- Formal derivative-weighted reset bound.  The constant `C` is any upper
bound for `|q'(s)| min(s, η⁻¹)` on nonnegative ages; the conclusion is the
literal pointwise meaning of `χ_{q,η} ≤ C`. -/
theorem derivative_weighted_reset_bound
    (η C : ℝ) (hazard hazardDeriv : ℝ → ℝ)
    (hη : 0 < η) (hC : 0 ≤ C)
    (hderiv : ∀ s, 0 ≤ s → HasDerivAt hazard (hazardDeriv s) s)
    (hweighted : ∀ s, 0 ≤ s →
      |hazardDeriv s| * min s η⁻¹ ≤ C) :
    ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess η hazard a b ≤ C * boundedAgeCost η a b := by
  intro a ha b hb
  by_cases hsaturated : boundedAgeCost η a b = 1
  · have hfirst : firstResetChange η a b ≤ 0 := by
      unfold firstResetChange
      linarith [boundedAgeCost_le_one η 0 b]
    have hsecond : secondResetChange η a b ≤ 0 := by
      unfold secondResetChange
      linarith [boundedAgeCost_le_one η a 0]
    simp [positiveResetExcess, max_eq_right hfirst, max_eq_right hsecond,
      hsaturated, hC]
  · have hcostlt : η * |a - b| < 1 := by
      unfold boundedAgeCost at hsaturated
      by_contra hnot
      exact hsaturated (min_eq_left (le_of_not_gt hnot))
    have hcost : boundedAgeCost η a b = η * |a - b| := by
      unfold boundedAgeCost
      exact min_eq_right hcostlt.le
    have hgeom := positiveResetExcess_le_abs_mul_min_origin_cost
      η hazard a b hη.le
    rcases lt_trichotomy a b with hab | hab | hab
    · have hsec := abs_secant_mul_min_le_of_derivative_weighted
        η C hazard hazardDeriv a b ha hab hderiv hweighted
      have hmin : min (boundedAgeCost η 0 a) (boundedAgeCost η 0 b) ≤
          boundedAgeCost η 0 a := min_le_left _ _
      calc
        positiveResetExcess η hazard a b ≤
            |hazard a - hazard b| *
              min (boundedAgeCost η 0 a) (boundedAgeCost η 0 b) := hgeom
        _ ≤ |hazard a - hazard b| * boundedAgeCost η 0 a :=
          mul_le_mul_of_nonneg_left hmin (abs_nonneg _)
        _ = η * (|hazard a - hazard b| * min a η⁻¹) := by
          rw [boundedAgeCost_zero_eq_mul_min η a hη ha]
          ring
        _ ≤ η * (C * |a - b|) := mul_le_mul_of_nonneg_left hsec hη.le
        _ = C * boundedAgeCost η a b := by rw [hcost]; ring
    · subst b
      simp [positiveResetExcess, boundedAgeCost]
    · have hsec := abs_secant_mul_min_le_of_derivative_weighted
        η C hazard hazardDeriv b a hb hab hderiv hweighted
      have hmin : min (boundedAgeCost η 0 a) (boundedAgeCost η 0 b) ≤
          boundedAgeCost η 0 b := min_le_right _ _
      calc
        positiveResetExcess η hazard a b ≤
            |hazard a - hazard b| *
              min (boundedAgeCost η 0 a) (boundedAgeCost η 0 b) := hgeom
        _ ≤ |hazard a - hazard b| * boundedAgeCost η 0 b :=
          mul_le_mul_of_nonneg_left hmin (abs_nonneg _)
        _ = η * (|hazard b - hazard a| * min b η⁻¹) := by
          rw [boundedAgeCost_zero_eq_mul_min η b hη hb, abs_sub_comm]
          ring
        _ ≤ η * (C * |b - a|) := mul_le_mul_of_nonneg_left hsec hη.le
        _ = C * boundedAgeCost η a b := by
          rw [hcost, abs_sub_comm]
          ring

/-- Upper bound on the common/excess coupling generator applied to the
bounded age cost. -/
def scalarCouplingDriftBound (η : ℝ) (hazard : ℝ → ℝ) (a b : ℝ) : ℝ :=
  -min (hazard a) (hazard b) * boundedAgeCost η a b +
    positiveResetExcess η hazard a b

/-- Exact generator contribution of the common/excess hazard coupling at a
fixed common multiplier. -/
def scalarCouplingDrift (η : ℝ) (hazard : ℝ → ℝ) (a b : ℝ) : ℝ :=
  -min (hazard a) (hazard b) * boundedAgeCost η a b +
    max (hazard a - hazard b) 0 * firstResetChange η a b +
    max (hazard b - hazard a) 0 * secondResetChange η a b

/-- Exact generator contribution from the unmatched part of two feedback
multipliers. -/
def multiplierMismatchDrift (η : ℝ) (hazard : ℝ → ℝ)
    (cμ cν a b : ℝ) : ℝ :=
  max (cμ - cν) 0 * hazard a * firstResetChange η a b +
    max (cν - cμ) 0 * hazard b * secondResetChange η a b

/-- Exact reset part of the nonlinear two-age coupling generator. -/
def nonlinearAgeCouplingDrift (η : ℝ) (hazard : ℝ → ℝ)
    (cμ cν a b : ℝ) : ℝ :=
  min cμ cν * scalarCouplingDrift η hazard a b +
    multiplierMismatchDrift η hazard cμ cν a b

theorem scalarCouplingDrift_le_bound
    (η : ℝ) (hazard : ℝ → ℝ) (a b : ℝ) :
    scalarCouplingDrift η hazard a b ≤
      scalarCouplingDriftBound η hazard a b := by
  have hfirst : firstResetChange η a b ≤ max (firstResetChange η a b) 0 :=
    le_max_left _ _
  have hsecond : secondResetChange η a b ≤ max (secondResetChange η a b) 0 :=
    le_max_left _ _
  have hfa : 0 ≤ max (hazard a - hazard b) 0 := le_max_right _ _
  have hfb : 0 ≤ max (hazard b - hazard a) 0 := le_max_right _ _
  have hfirst' := mul_le_mul_of_nonneg_left hfirst hfa
  have hsecond' := mul_le_mul_of_nonneg_left hsecond hfb
  unfold scalarCouplingDrift scalarCouplingDriftBound positiveResetExcess
  linarith

theorem firstResetChange_le_one (η a b : ℝ) (hη : 0 ≤ η) :
    firstResetChange η a b ≤ 1 := by
  unfold firstResetChange
  calc
    boundedAgeCost η 0 b - boundedAgeCost η a b ≤ boundedAgeCost η 0 b := by
      linarith [boundedAgeCost_nonneg (η := η) (a := a) (b := b) hη]
    _ ≤ 1 := boundedAgeCost_le_one η 0 b

theorem secondResetChange_le_one (η a b : ℝ) (hη : 0 ≤ η) :
    secondResetChange η a b ≤ 1 := by
  unfold secondResetChange
  have hcost : 0 ≤ boundedAgeCost η a b := boundedAgeCost_nonneg hη
  calc
    boundedAgeCost η a 0 - boundedAgeCost η a b ≤ boundedAgeCost η a 0 := by linarith
    _ ≤ 1 := boundedAgeCost_le_one η a 0

/-- The unmatched multiplier part costs at most the upper hazard bound times
the absolute multiplier discrepancy. -/
theorem multiplierMismatchDrift_le
    (η hplus cμ cν : ℝ) (hazard : ℝ → ℝ) (a b : ℝ)
    (hη : 0 ≤ η)
    (ha0 : 0 ≤ hazard a) (hb0 : 0 ≤ hazard b)
    (ha : hazard a ≤ hplus) (hb : hazard b ≤ hplus) :
    multiplierMismatchDrift η hazard cμ cν a b ≤ hplus * |cμ - cν| := by
  have hfirst : hazard a * firstResetChange η a b ≤ hplus := by
    calc
      hazard a * firstResetChange η a b ≤ hazard a * 1 :=
        mul_le_mul_of_nonneg_left (firstResetChange_le_one η a b hη) ha0
      _ ≤ hplus := by simpa using ha
  have hsecond : hazard b * secondResetChange η a b ≤ hplus := by
    calc
      hazard b * secondResetChange η a b ≤ hazard b * 1 :=
        mul_le_mul_of_nonneg_left (secondResetChange_le_one η a b hη) hb0
      _ ≤ hplus := by simpa using hb
  have hcμν : 0 ≤ max (cμ - cν) 0 := le_max_right _ _
  have hcνμ : 0 ≤ max (cν - cμ) 0 := le_max_right _ _
  unfold multiplierMismatchDrift
  calc
    max (cμ - cν) 0 * hazard a * firstResetChange η a b +
        max (cν - cμ) 0 * hazard b * secondResetChange η a b =
      max (cμ - cν) 0 * (hazard a * firstResetChange η a b) +
        max (cν - cμ) 0 * (hazard b * secondResetChange η a b) := by ring
    _ ≤ max (cμ - cν) 0 * hplus + max (cν - cμ) 0 * hplus :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst hcμν)
        (mul_le_mul_of_nonneg_left hsecond hcνμ)
    _ = hplus * |cμ - cν| := by
      rcases le_total cμ cν with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        simp [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        simp [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
        ring

theorem nonlinearAgeCouplingDrift_le
    (η hplus cμ cν : ℝ) (hazard : ℝ → ℝ) (a b : ℝ)
    (hη : 0 ≤ η)
    (hc0 : 0 ≤ min cμ cν)
    (ha0 : 0 ≤ hazard a) (hb0 : 0 ≤ hazard b)
    (ha : hazard a ≤ hplus) (hb : hazard b ≤ hplus) :
    nonlinearAgeCouplingDrift η hazard cμ cν a b ≤
      min cμ cν * scalarCouplingDriftBound η hazard a b +
        hplus * |cμ - cν| := by
  unfold nonlinearAgeCouplingDrift
  exact add_le_add
    (mul_le_mul_of_nonneg_left (scalarCouplingDrift_le_bound η hazard a b) hc0)
    (multiplierMismatchDrift_le η hplus cμ cν hazard a b hη ha0 hb0 ha hb)

/-- Exact algebraic core of the manuscript's reset-aware scalar estimate. -/
theorem scalarCouplingDriftBound_le
    (η hminus chi : ℝ) (hazard : ℝ → ℝ) (a b : ℝ)
    (hη : 0 ≤ η) (ha : hminus ≤ hazard a) (hb : hminus ≤ hazard b)
    (hexcess : positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b) :
    scalarCouplingDriftBound η hazard a b ≤
      -(hminus - chi) * boundedAgeCost η a b := by
  have hr : 0 ≤ boundedAgeCost η a b := boundedAgeCost_nonneg hη
  have hmin : hminus ≤ min (hazard a) (hazard b) := le_min ha hb
  have hmul := mul_le_mul_of_nonneg_right hmin hr
  unfold scalarCouplingDriftBound
  linarith

/-- Constants appearing in the nonlinear PDE contraction margin. -/
def nonlinearPDEContractionMargin
    (cminus hminus chi hplus Lc ell : ℝ) : ℝ :=
  cminus * (hminus - chi) - hplus * Lc * ell

/-- Pointwise coupling estimate before taking expectation.  The term `W` is
the current mean transportation cost; the two explicit hypotheses are the
scalar reset-aware drift bound and the feedback-multiplier mismatch bound. -/
theorem nonlinearCouplingDrift_le
    (η cminus hminus chi hplus Lc ell W cμ cν : ℝ)
    (hazard : ℝ → ℝ) (a b : ℝ)
    (hη : 0 ≤ η) (hgap : 0 ≤ hminus - chi)
    (hcminus : cminus ≤ min cμ cν)
    (hc0 : 0 ≤ min cμ cν)
    (hscalar : scalarCouplingDriftBound η hazard a b ≤
      -(hminus - chi) * boundedAgeCost η a b)
    (hmismatch : |cμ - cν| ≤ Lc * ell * W)
    (hhplus : 0 ≤ hplus) :
    min cμ cν * scalarCouplingDriftBound η hazard a b +
        hplus * |cμ - cν| ≤
      -cminus * (hminus - chi) * boundedAgeCost η a b +
        hplus * Lc * ell * W := by
  have hfirst := mul_le_mul_of_nonneg_left hscalar hc0
  have hr := boundedAgeCost_nonneg hη (a := a) (b := b)
  have hc : cminus * (hminus - chi) ≤ min cμ cν * (hminus - chi) :=
    mul_le_mul_of_nonneg_right hcminus hgap
  have hcr : cminus * (hminus - chi) * boundedAgeCost η a b ≤
      min cμ cν * (hminus - chi) * boundedAgeCost η a b :=
    mul_le_mul_of_nonneg_right hc hr
  have hsecond := mul_le_mul_of_nonneg_left hmismatch hhplus
  linarith

/-- Fully instantiated pointwise nonlinear drift estimate.  The scalar
reset-aware estimate, feedback lower bound, and feedback mismatch are derived
from the manuscript's primitive hazard-mean hypotheses. -/
theorem nonlinearCouplingDrift_le_margin_explicit
    (η rho hminus hplus ell chi W M N : ℝ) (k : ℕ)
    (hazard : ℝ → ℝ) (a b : ℝ)
    (hη : 0 ≤ η) (hrho : 0 < rho) (hhminus : 0 ≤ hminus)
    (hhplus : 0 ≤ hplus) (hgap : 0 ≤ hminus - chi)
    (hM : M ∈ Set.Icc hminus hplus) (hN : N ∈ Set.Icc hminus hplus)
    (ha : hminus ≤ hazard a) (hb : hminus ≤ hazard b)
    (hexcess : positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hmeanMismatch : |M - N| ≤ ell * W) :
    min (feedbackPower rho k M) (feedbackPower rho k N) *
        scalarCouplingDriftBound η hazard a b +
      hplus * |feedbackPower rho k M - feedbackPower rho k N| ≤
    -feedbackPower rho k hminus * (hminus - chi) *
        boundedAgeCost η a b +
      hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W := by
  have hscalar := scalarCouplingDriftBound_le η hminus chi hazard a b
    hη ha hb hexcess
  have hMb := feedbackPower_bounds rho hminus hplus M k hrho hhminus hM
  have hNb := feedbackPower_bounds rho hminus hplus N k hrho hhminus hN
  have hc0M : 0 ≤ feedbackPower rho k M := by
    unfold feedbackPower
    exact pow_nonneg (div_nonneg (hhminus.trans hM.1) hrho.le) _
  have hc0N : 0 ≤ feedbackPower rho k N := by
    unfold feedbackPower
    exact pow_nonneg (div_nonneg (hhminus.trans hN.1) hrho.le) _
  have hmismatch0 := feedbackPower_lipschitz rho hplus M N k hrho
    ⟨hhminus.trans hM.1, hM.2⟩ ⟨hhminus.trans hN.1, hN.2⟩
  have hLc : 0 ≤ feedbackPowerLipschitzCoefficient rho hplus k := by
    unfold feedbackPowerLipschitzCoefficient
    positivity
  have hmismatch :
      |feedbackPower rho k M - feedbackPower rho k N| ≤
        feedbackPowerLipschitzCoefficient rho hplus k * ell * W := by
    calc
      |feedbackPower rho k M - feedbackPower rho k N| ≤
          feedbackPowerLipschitzCoefficient rho hplus k * |M - N| := hmismatch0
      _ ≤ feedbackPowerLipschitzCoefficient rho hplus k * (ell * W) :=
        mul_le_mul_of_nonneg_left hmeanMismatch hLc
      _ = feedbackPowerLipschitzCoefficient rho hplus k * ell * W := by ring
  exact nonlinearCouplingDrift_le η (feedbackPower rho k hminus) hminus chi
    hplus (feedbackPowerLipschitzCoefficient rho hplus k) ell W
    (feedbackPower rho k M) (feedbackPower rho k N) hazard a b hη hgap
    (le_min hMb.1 hNb.1) (le_min hc0M hc0N) hscalar hmismatch hhplus

/-- Exact nonlinear two-age reset generator bounded by the manuscript's
contraction margin.  Unlike the preceding algebraic transfer, this theorem
starts from the concrete common/excess coupling generator itself. -/
theorem nonlinearAgeCouplingDrift_le_margin_explicit
    (η rho hminus hplus ell chi W M N : ℝ) (k : ℕ)
    (hazard : ℝ → ℝ) (a b : ℝ)
    (hη : 0 ≤ η) (hrho : 0 < rho) (hhminus : 0 ≤ hminus)
    (hhplus : 0 ≤ hplus) (hgap : 0 ≤ hminus - chi)
    (hM : M ∈ Set.Icc hminus hplus) (hN : N ∈ Set.Icc hminus hplus)
    (ha0 : 0 ≤ hazard a) (hb0 : 0 ≤ hazard b)
    (ha : hminus ≤ hazard a) (hb : hminus ≤ hazard b)
    (haUpper : hazard a ≤ hplus) (hbUpper : hazard b ≤ hplus)
    (hexcess : positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hmeanMismatch : |M - N| ≤ ell * W) :
    nonlinearAgeCouplingDrift η hazard (feedbackPower rho k M)
        (feedbackPower rho k N) a b ≤
      -feedbackPower rho k hminus * (hminus - chi) *
          boundedAgeCost η a b +
        hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W := by
  have hcM : 0 ≤ feedbackPower rho k M := by
    unfold feedbackPower
    exact pow_nonneg (div_nonneg (hhminus.trans hM.1) hrho.le) _
  have hcN : 0 ≤ feedbackPower rho k N := by
    unfold feedbackPower
    exact pow_nonneg (div_nonneg (hhminus.trans hN.1) hrho.le) _
  calc
    nonlinearAgeCouplingDrift η hazard (feedbackPower rho k M)
        (feedbackPower rho k N) a b ≤
      min (feedbackPower rho k M) (feedbackPower rho k N) *
          scalarCouplingDriftBound η hazard a b +
        hplus * |feedbackPower rho k M - feedbackPower rho k N| :=
      nonlinearAgeCouplingDrift_le η hplus (feedbackPower rho k M)
        (feedbackPower rho k N) hazard a b hη (le_min hcM hcN)
        ha0 hb0 haUpper hbUpper
    _ ≤ -feedbackPower rho k hminus * (hminus - chi) *
          boundedAgeCost η a b +
        hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W :=
      nonlinearCouplingDrift_le_margin_explicit η rho hminus hplus ell chi W
        M N k hazard a b hη hrho hhminus hhplus hgap hM hN ha hb hexcess
        hmeanMismatch

/-- Expectation-level algebra: once the pointwise common/excess contribution
integrates to `-cminus*(hminus-chi) W`, the multiplier mismatch changes the
coefficient by exactly `hplus*Lc*ell`. -/
theorem expectedCouplingDrift_le_margin
    (cminus hminus chi hplus Lc ell W : ℝ) :
    -cminus * (hminus - chi) * W + hplus * Lc * ell * W =
      -nonlinearPDEContractionMargin cminus hminus chi hplus Lc ell * W := by
  unfold nonlinearPDEContractionMargin
  ring

/-- Continuous Gronwall transfer used after Dynkin's formula.  This theorem
isolates the deterministic analytic step: any continuous cost path with a
right derivative bounded by `-Γ D` decays at rate `Γ`. -/
theorem exponential_decay_of_right_derivative
    (D D' : ℝ → ℝ) (Γ T : ℝ) (_hT : 0 ≤ T)
    (hcontinuous : ContinuousOn D (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt D (D' t) (Set.Ici t) t)
    (hbound : ∀ t ∈ Set.Ico (0 : ℝ) T, D' t ≤ -Γ * D t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      D t ≤ Real.exp (-Γ * t) * D 0 := by
  intro t ht
  have hliminf : ∀ x ∈ Set.Ico (0 : ℝ) T, ∀ r, D' x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (D z - D x) < r := by
    intro x hx r hr
    exact (hderiv x hx).liminf_right_slope_le hr
  have hgr := le_gronwallBound_of_liminf_deriv_right_le
    (δ := D 0) (K := -Γ) (ε := 0)
    hcontinuous hliminf (le_refl (D 0))
    (fun x hx ↦ by simpa only [add_zero] using hbound x hx) t ht
  rw [gronwallBound_ε0] at hgr
  simpa [mul_comm] using hgr

end

end Renewal.AgePDE
