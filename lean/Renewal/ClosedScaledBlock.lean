import Renewal.HazardFamilies
import Renewal.StationaryAge

/-!
# Closed scaled-renewal block coefficients

This file performs the exact substitution from the abstract post-event
contraction coefficient to the scaled-renewal block constants and proves
the elementary partner-mean bound used by the two explicit target families.
-/

namespace Renewal
namespace ClosedScaledBlock

open Set Filter MeasureTheory

/-- Abstract coefficient `a₊/(a₊+β) + v Cτ`. -/
noncomputable def contractionCoefficient
    (aPlus beta v cTau : ℝ) : ℝ :=
  aPlus / (aPlus + beta) + v * cTau

noncomputable def scaledBlockBeta (c lower ell : ℝ) : ℝ :=
  c * (lower - ell)

noncomputable def scaledBlockV (c upper eta : ℝ) : ℝ :=
  eta + c * upper

noncomputable def scaledBlockAPlus
    (m : ℕ) (upper partnerMean : ℝ) : ℝ :=
  upper ^ m / partnerMean

noncomputable def scaledBlockLw
    (m : ℕ) (upper ell : ℝ) : ℝ :=
  ((m : ℝ) - 1) * upper ^ (m - 2) * ell

noncomputable def scaledBlockCTau
    (m : ℕ) (c lower upper ell : ℝ) : ℝ :=
  upper * scaledBlockLw m upper ell /
    (lower ^ m * scaledBlockBeta c lower ell)

/-- The completely substituted closed coefficient. -/
noncomputable def closedScaledBlockQ
    (m : ℕ) (c lower upper ell eta partnerMean : ℝ) : ℝ :=
  let beta := scaledBlockBeta c lower ell
  let aPlus := scaledBlockAPlus m upper partnerMean
  aPlus / (aPlus + beta) +
    ((eta + c * upper) * ((m : ℝ) - 1) *
      upper ^ (m - 1) * ell) /
      (lower ^ m * beta)

/-- Exact algebraic substitution in the manuscript's closed scaled-block
criterion. -/
theorem closed_scaled_block_criterion
    (m : ℕ) (hm : 2 ≤ m)
    (c lower upper ell eta partnerMean : ℝ) :
    contractionCoefficient
        (scaledBlockAPlus m upper partnerMean)
        (scaledBlockBeta c lower ell)
        (scaledBlockV c upper eta)
        (scaledBlockCTau m c lower upper ell) =
      closedScaledBlockQ m c lower upper ell eta partnerMean := by
  simp only [contractionCoefficient, scaledBlockAPlus, scaledBlockBeta,
    scaledBlockV, scaledBlockCTau, scaledBlockLw, closedScaledBlockQ]
  have hsub : m - 2 + 1 = m - 1 := by omega
  have hpow :
      upper * (((m : ℝ) - 1) * upper ^ (m - 2) * ell) =
        ((m : ℝ) - 1) * upper ^ (m - 1) * ell := by
    rw [← hsub, pow_succ]
    ring
  rw [hpow]
  ring

/-- A normalized nonnegative stationary age density transfers pointwise
hazard bounds to its bare mean. -/
theorem stationaryBareMean_mem_Icc
    (density hazard : ℝ → ℝ) (lower upper : ℝ)
    (hdensity : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ density a)
    (hnorm : ∫ a in Ioi (0 : ℝ), density a = 1)
    (hrange : ∀ a ∈ Ioi (0 : ℝ), hazard a ∈ Icc lower upper)
    (hdensityInt : MeasureTheory.IntegrableOn density (Ioi (0 : ℝ)))
    (hproductInt :
      MeasureTheory.IntegrableOn (fun a => hazard a * density a) (Ioi (0 : ℝ))) :
    (∫ a in Ioi (0 : ℝ), hazard a * density a) ∈ Icc lower upper := by
  constructor
  · calc
      lower = ∫ a in Ioi (0 : ℝ), lower * density a := by
        rw [MeasureTheory.integral_const_mul, hnorm, mul_one]
      _ ≤ ∫ a in Ioi (0 : ℝ), hazard a * density a := by
        apply MeasureTheory.integral_mono_ae
          (hdensityInt.const_mul lower) hproductInt
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with a ha
        exact mul_le_mul_of_nonneg_right (hrange a ha).1
          (hdensity a ha)
  · calc
      (∫ a in Ioi (0 : ℝ), hazard a * density a) ≤
          ∫ a in Ioi (0 : ℝ), upper * density a := by
        apply MeasureTheory.integral_mono_ae
          hproductInt (hdensityInt.const_mul upper)
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with a ha
        exact mul_le_mul_of_nonneg_right (hrange a ha).2
          (hdensity a ha)
      _ = upper := by
        rw [MeasureTheory.integral_const_mul, hnorm, mul_one]

/-- Independent product blocks inherit the elementary partner-mean bounds. -/
theorem partnerMean_power_bounds
    (m : ℕ) (lower upper mean : ℝ)
    (hlower : 0 ≤ lower) (hmean : mean ∈ Icc lower upper) :
    lower ^ (m - 1) ≤ mean ^ (m - 1) ∧
      mean ^ (m - 1) ≤ upper ^ (m - 1) := by
  exact ⟨pow_le_pow_left₀ hlower hmean.1 _,
    pow_le_pow_left₀ (hlower.trans hmean.1) hmean.2 _⟩

private theorem fraction_mono
    {A Ahat beta : ℝ} (hA : 0 ≤ A) (hAAhat : A ≤ Ahat)
    (hbeta : 0 < beta) :
    A / (A + beta) ≤ Ahat / (Ahat + beta) := by
  have hdenA : 0 < A + beta := add_pos_of_nonneg_of_pos hA hbeta
  have hAhat : 0 ≤ Ahat := hA.trans hAAhat
  have hdenHat : 0 < Ahat + beta := add_pos_of_nonneg_of_pos hAhat hbeta
  rw [div_le_div_iff₀ hdenA hdenHat]
  nlinarith

/-- Replacing the unknown partner mean by its lower endpoint gives the
fully algebraic hyperexponential coefficient in the manuscript. -/
theorem hyperexponential_contraction_region
    (m : ℕ)
    (c lower Delta partnerMean : ℝ)
    (hc : 0 < c) (hlower : 0 < lower)
    (hDelta : 0 ≤ Delta) (hcontrast : Delta < lower)
    (hpartner :
      lower ^ (m - 1) ≤ partnerMean) :
    closedScaledBlockQ m c lower (lower + Delta) Delta
        (Delta / 4) partnerMean ≤
      hyperexponentialQHat m c lower Delta := by
  have hpartnerPos : 0 < partnerMean :=
    (pow_pos hlower (m - 1)).trans_le hpartner
  have hlowerPow : 0 < lower ^ (m - 1) := pow_pos hlower _
  have hupperNonneg : 0 ≤ lower + Delta := by positivity
  have hA :
      0 ≤ scaledBlockAPlus m (lower + Delta) partnerMean := by
    unfold scaledBlockAPlus
    positivity
  have hAhat :
      scaledBlockAPlus m (lower + Delta) partnerMean ≤
        hyperexponentialAHat m lower Delta := by
    unfold scaledBlockAPlus hyperexponentialAHat
    exact div_le_div_of_nonneg_left
      (pow_nonneg hupperNonneg _) hlowerPow hpartner
  have hbeta : 0 < scaledBlockBeta c lower Delta := by
    unfold scaledBlockBeta
    positivity
  have hfrac := fraction_mono hA hAhat hbeta
  let B : ℝ :=
    ((Delta / 4 + c * (lower + Delta)) * ((m : ℝ) - 1) *
      (lower + Delta) ^ (m - 1) * Delta) /
      (lower ^ m * c * (lower - Delta))
  have hsum := add_le_add_right hfrac B
  dsimp [B, closedScaledBlockQ, hyperexponentialQHat,
    hyperexponentialBHat, scaledBlockBeta] at hsum ⊢
  simpa [hyperexponentialBetaHat, add_comm, mul_assoc] using hsum

/-- Regularized-Weibull version of the same closed coefficient bound. -/
theorem regularizedWeibull_contraction_region
    (m : ℕ)
    (c lower eta Delta partnerMean : ℝ)
    (hc : 0 < c) (hlower : 0 < lower)
    (hDelta : 0 ≤ Delta) (hcontrast : Delta < lower)
    (hpartner :
      lower ^ (m - 1) ≤ partnerMean) :
    closedScaledBlockQ m c lower (lower + Delta) Delta eta partnerMean ≤
      regularizedWeibullQHat m c lower eta Delta := by
  have hpartnerPos : 0 < partnerMean :=
    (pow_pos hlower (m - 1)).trans_le hpartner
  have hlowerPow : 0 < lower ^ (m - 1) := pow_pos hlower _
  have hupperNonneg : 0 ≤ lower + Delta := by positivity
  have hA :
      0 ≤ scaledBlockAPlus m (lower + Delta) partnerMean := by
    unfold scaledBlockAPlus
    positivity
  have hAhat :
      scaledBlockAPlus m (lower + Delta) partnerMean ≤
        hyperexponentialAHat m lower Delta := by
    unfold scaledBlockAPlus hyperexponentialAHat
    exact div_le_div_of_nonneg_left
      (pow_nonneg hupperNonneg _) hlowerPow hpartner
  have hbeta : 0 < scaledBlockBeta c lower Delta := by
    unfold scaledBlockBeta
    positivity
  have hfrac := fraction_mono hA hAhat hbeta
  let B : ℝ :=
    ((eta + c * (lower + Delta)) * ((m : ℝ) - 1) *
      (lower + Delta) ^ (m - 1) * Delta) /
      (lower ^ m * c * (lower - Delta))
  have hsum := add_le_add_right hfrac B
  dsimp [B, closedScaledBlockQ, regularizedWeibullQHat,
    regularizedWeibullBHat, scaledBlockBeta] at hsum ⊢
  simpa [hyperexponentialBetaHat, add_comm, mul_assoc] using hsum

/-- Explicit closed coefficient for the rooted cavity hypertree. -/
noncomputable def closedTreeQHat
    (D m : ℕ) (c hminus hplus ell eta epsilon beta : ℝ) : ℝ :=
  hplus ^ m / (hplus ^ m + hminus ^ (m - 1) * beta) +
    ((eta + c * (D : ℝ) * hplus ^ m) * ((m : ℝ) - 1) *
      ell * hplus ^ (m - 1)) /
      (epsilon * hminus ^ m * beta)

/-- Substitution of the depth-uniform tree constants into the abstract
post-event coefficient.  This is the closed hypertree `Q` bound. -/
theorem closed_tree_q
    (D m : ℕ) (hm : 2 ≤ m)
    (c hminus hplus ell eta epsilon beta partnerMean v Lw : ℝ)
    (hc : 0 ≤ c) (hhminus : 0 < hminus) (hhplus : 0 ≤ hplus)
    (heta : 0 ≤ eta)
    (hepsilon : 0 < epsilon) (hbeta : 0 < beta)
    (hpartner : hminus ^ (m - 1) ≤ partnerMean)
    (hv : v ≤ eta + c * (D : ℝ) * hplus ^ m)
    (hLw : Lw ≤ ((m : ℝ) - 1) * hplus ^ (m - 2) * ell / epsilon)
    (hLwNonneg : 0 ≤ Lw) :
    contractionCoefficient
        (hplus ^ m / partnerMean) beta v
        (hplus * Lw / (hminus ^ m * beta)) ≤
      closedTreeQHat D m c hminus hplus ell eta epsilon beta := by
  have hpartnerPos : 0 < partnerMean :=
    (pow_pos hhminus (m - 1)).trans_le hpartner
  have hhminusPow : 0 < hminus ^ (m - 1) := pow_pos hhminus _
  have hA : 0 ≤ hplus ^ m / partnerMean := by positivity
  have hAhat :
      hplus ^ m / partnerMean ≤ hplus ^ m / hminus ^ (m - 1) :=
    div_le_div_of_nonneg_left (pow_nonneg hhplus _)
      hhminusPow hpartner
  have hfrac := fraction_mono hA hAhat hbeta
  have hfirstIdentity :
      (hplus ^ m / hminus ^ (m - 1)) /
          (hplus ^ m / hminus ^ (m - 1) + beta) =
        hplus ^ m / (hplus ^ m + hminus ^ (m - 1) * beta) := by
    field_simp [hhminusPow.ne']
  rw [hfirstIdentity] at hfrac
  have hden : 0 < hminus ^ m * beta := mul_pos (pow_pos hhminus _) hbeta
  have hCTauNonneg :
      0 ≤ hplus * Lw / (hminus ^ m * beta) := by positivity
  have hsecondV :
      v * (hplus * Lw / (hminus ^ m * beta)) ≤
        (eta + c * (D : ℝ) * hplus ^ m) *
          (hplus * Lw / (hminus ^ m * beta)) :=
    mul_le_mul_of_nonneg_right hv hCTauNonneg
  have hcoefNonneg :
      0 ≤ eta + c * (D : ℝ) * hplus ^ m := by positivity
  have hLwScaled :
      hplus * Lw / (hminus ^ m * beta) ≤
        hplus * ((((m : ℝ) - 1) * hplus ^ (m - 2) * ell) /
          epsilon) / (hminus ^ m * beta) := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLw hhplus) hden.le
  have hsecond :
      v * (hplus * Lw / (hminus ^ m * beta)) ≤
        ((eta + c * (D : ℝ) * hplus ^ m) * ((m : ℝ) - 1) *
          ell * hplus ^ (m - 1)) /
          (epsilon * hminus ^ m * beta) := by
    calc
      _ ≤ (eta + c * (D : ℝ) * hplus ^ m) *
          (hplus * Lw / (hminus ^ m * beta)) := hsecondV
      _ ≤ (eta + c * (D : ℝ) * hplus ^ m) *
          (hplus * ((((m : ℝ) - 1) * hplus ^ (m - 2) * ell) /
            epsilon) / (hminus ^ m * beta)) :=
        mul_le_mul_of_nonneg_left hLwScaled hcoefNonneg
      _ = _ := by
        have hsub : m - 2 + 1 = m - 1 := by omega
        field_simp [hepsilon.ne', hden.ne']
        rw [← hsub, pow_succ]
        ring
  unfold contractionCoefficient closedTreeQHat
  exact add_le_add hfrac hsecond

end ClosedScaledBlock
end Renewal
