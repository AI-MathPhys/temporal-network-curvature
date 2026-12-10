import Renewal.HazardFamilies
import Renewal.HomogeneousContraction
import Renewal.InteractionOrder

/-!
# Hazard-family contrast tests

The analytic hazard-family lemmas and the finite homogeneous influence
criterion meet here.  The result is the manuscript's common sufficient
condition `Δ / h₋ ≤ 1 / (3m)` for both the hyperexponential and bounded
regularized-Weibull families.
-/

namespace Renewal
namespace FamilyContrast

open HomogeneousContraction NormalizedIncidence

variable {V K : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype K]

/-- The elementary relative-contrast bound supplies an actual contracting
positive metric for a finite homogeneous block. -/
theorem positiveMetricContraction_of_simple_contrast
    (H : Finset (Finset V)) (m : ℕ) (hm : 2 ≤ m)
    (huniform : ∀ e ∈ H, e.card = m)
    (hNoIsolated : ∀ v, 0 < degree H v)
    (c lower Delta : ℝ)
    (hc : 0 < c) (hlower : 0 < lower) (hDelta : 0 < Delta)
    (hsimple : Delta / lower ≤ 1 / (3 * (m : ℝ))) :
    HasPositiveMetricContraction H
      (c * Delta * (lower + Delta) ^ (m - 1))
      (c * lower ^ m) := by
  let δ := Delta / lower
  have hδ : 0 < δ := div_pos hDelta hlower
  have hcontrast :=
    interactionContrast_lt_one_of_le_one_div_three_mul
      m hm δ hδ hsimple
  have hupper :
      lower + Delta ≤ (1 + δ) * lower := by
    dsimp [δ]
    field_simp [hlower.ne']
    norm_num
  have hell : Delta ≤ δ * lower := by
    dsimp [δ]
    field_simp [hlower.ne']
    norm_num
  have hsharp :=
    relative_hazard_bounds_imply_common_excess_contraction
      m hm δ lower (lower + Delta) Delta hδ.le hlower
      (by linarith) hupper hell hcontrast
  rw [hasPositiveMetricContraction_iff H m huniform hNoIsolated]
  have hscaled := mul_lt_mul_of_pos_left hsharp hc
  convert hscaled using 1
  all_goals ring

/-- Hyperexponential branch of the manuscript's family-contrast
corollary: the range and bounded-age modulus are proved from the mixture,
and the simple contrast test contracts the homogeneous block. -/
theorem hyperexponential_contrast_test
    (H : Finset (Finset V)) (m : ℕ) (hm : 2 ≤ m)
    (huniform : ∀ e ∈ H, e.card = m)
    (hNoIsolated : ∀ v, 0 < degree H v)
    (weight rate : K → ℝ) (lower upper c : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1)
    (hrate : ∀ i, rate i ∈ Set.Icc lower upper)
    (hc : 0 < c) (hlower : 0 < lower) (hcontrast : lower < upper)
    (hsimple : (upper - lower) / lower ≤ 1 / (3 * (m : ℝ))) :
    ((∀ age,
        hyperexponentialHazard weight rate age ∈ Set.Icc lower upper) ∧
      HazardMetricLipschitzOnNonneg
        ((upper - lower) / 4) (upper - lower)
        (hyperexponentialHazard weight rate)) ∧
      HasPositiveMetricContraction H
        (c * (upper - lower) * upper ^ (m - 1))
        (c * lower ^ m) := by
  have hmod :=
    hyperexponential_modulus weight rate lower upper
      hweight hsum hrate
  have hmetric := hmod.2.2.1 (sub_pos.mpr hcontrast)
  constructor
  · exact ⟨hmod.1, hmetric⟩
  · have hcontract :=
      positiveMetricContraction_of_simple_contrast
        H m hm huniform hNoIsolated c lower (upper - lower)
        hc hlower (sub_pos.mpr hcontrast) hsimple
    rw [show lower + (upper - lower) = upper by ring] at hcontract
    exact hcontract

/-- Regularized-Weibull branch of the manuscript's family-contrast
corollary. -/
theorem regularizedWeibull_contrast_test
    (H : Finset (Finset V)) (m : ℕ) (hm : 2 ≤ m)
    (huniform : ∀ e ∈ H, e.card = m)
    (hNoIsolated : ∀ v, 0 < degree H v)
    (lambda0 Delta tau alpha c : ℝ)
    (hc : 0 < c) (hlambda0 : 0 < lambda0) (hDelta : 0 < Delta)
    (htau : 0 < tau) (halpha : 0 < alpha) (halphaOne : alpha ≠ 1)
    (hsimple : Delta / lambda0 ≤ 1 / (3 * (m : ℝ))) :
    ((∀ age ∈ Set.Ici (0 : ℝ),
        regularizedWeibullHazard lambda0 Delta tau alpha age ∈
          Set.Icc lambda0 (lambda0 + Delta)) ∧
      HazardMetricLipschitzOnNonneg
        (|alpha - 1| / tau) Delta
        (regularizedWeibullHazard lambda0 Delta tau alpha)) ∧
      HasPositiveMetricContraction H
        (c * Delta * (lambda0 + Delta) ^ (m - 1))
        (c * lambda0 ^ m) := by
  have hmod :=
    regularized_weibull_modulus lambda0 Delta tau alpha
      hDelta.le htau halpha halphaOne
  constructor
  · exact ⟨hmod.1, hmod.2.2⟩
  · exact positiveMetricContraction_of_simple_contrast
      H m hm huniform hNoIsolated c lambda0 Delta
      hc hlambda0 hDelta hsimple

/-- Combined statement-shaped wrapper for both concrete target classes. -/
theorem family_contrast_tests
    (Hhyp Hrw : Finset (Finset V)) (m : ℕ) (hm : 2 ≤ m)
    (hhypUniform : ∀ e ∈ Hhyp, e.card = m)
    (hrwUniform : ∀ e ∈ Hrw, e.card = m)
    (hhypNoIsolated : ∀ v, 0 < degree Hhyp v)
    (hrwNoIsolated : ∀ v, 0 < degree Hrw v)
    (weight rate : K → ℝ) (lower upper : ℝ)
    (hweight : ∀ i, 0 < weight i) (hsum : ∑ i, weight i = 1)
    (hrate : ∀ i, rate i ∈ Set.Icc lower upper)
    (lambda0 Delta tau alpha c : ℝ)
    (hc : 0 < c) (hlower : 0 < lower) (hcontrast : lower < upper)
    (hlambda0 : 0 < lambda0) (hDelta : 0 < Delta)
    (htau : 0 < tau) (halpha : 0 < alpha) (halphaOne : alpha ≠ 1)
    (hhypSimple : (upper - lower) / lower ≤ 1 / (3 * (m : ℝ)))
    (hrwSimple : Delta / lambda0 ≤ 1 / (3 * (m : ℝ))) :
    (((∀ age,
          hyperexponentialHazard weight rate age ∈ Set.Icc lower upper) ∧
        HazardMetricLipschitzOnNonneg
          ((upper - lower) / 4) (upper - lower)
          (hyperexponentialHazard weight rate)) ∧
        HasPositiveMetricContraction Hhyp
          (c * (upper - lower) * upper ^ (m - 1))
          (c * lower ^ m)) ∧
      (((∀ age ∈ Set.Ici (0 : ℝ),
          regularizedWeibullHazard lambda0 Delta tau alpha age ∈
            Set.Icc lambda0 (lambda0 + Delta)) ∧
        HazardMetricLipschitzOnNonneg
          (|alpha - 1| / tau) Delta
          (regularizedWeibullHazard lambda0 Delta tau alpha)) ∧
        HasPositiveMetricContraction Hrw
          (c * Delta * (lambda0 + Delta) ^ (m - 1))
          (c * lambda0 ^ m)) := by
  exact ⟨
    hyperexponential_contrast_test Hhyp m hm hhypUniform hhypNoIsolated
      weight rate lower upper c hweight hsum hrate hc hlower hcontrast
      hhypSimple,
    regularizedWeibull_contrast_test Hrw m hm hrwUniform hrwNoIsolated
      lambda0 Delta tau alpha c hc hlambda0 hDelta htau halpha halphaOne
      hrwSimple⟩

end FamilyContrast
end Renewal
