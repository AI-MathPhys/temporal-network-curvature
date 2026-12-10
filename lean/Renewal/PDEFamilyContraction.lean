import Renewal.AgePDEGlobalAttraction
import Renewal.AgePDEPhysicalContraction
import Renewal.AgePDEPhysicalMarginalContraction
import Renewal.HazardFamilies
import Renewal.BalancedHyperexponential

/-!
# Explicit family bounds for nonlinear age-PDE contraction

This file evaluates the exact contraction margin from
`Renewal.AgePDEGlobalAttraction` for the two bounded hazard families used in
the manuscript. The arguments below are purely algebraic; the global
characteristic-solution contraction itself is already proved in
`boundedAgeWasserstein_gluedSlabDensities_decay`.
-/

namespace Renewal.AgePDE

open Set MeasureTheory

noncomputable section

/-- Continuous extension of a physical-age hazard to all real arguments by
freezing it at age zero on the negative half-line. -/
def physicalHazardExtension (hazard : ℝ → ℝ) (age : ℝ) : ℝ :=
  hazard (max age 0)

@[simp] theorem physicalHazardExtension_of_nonneg
    (hazard : ℝ → ℝ) (age : ℝ) (hage : 0 ≤ age) :
    physicalHazardExtension hazard age = hazard age := by
  simp [physicalHazardExtension, max_eq_left hage]

theorem continuous_physicalHazardExtension
    (hazard : ℝ → ℝ) (hhazard : ContinuousOn hazard (Set.Ici (0 : ℝ))) :
    Continuous (physicalHazardExtension hazard) := by
  have hmax : Continuous (fun age : ℝ => max age 0) :=
    continuous_id.max continuous_const
  have hrange : ∀ age : ℝ, max age 0 ∈ Set.Ici (0 : ℝ) := by
    intro age
    exact (le_max_right age (0 : ℝ))
  simpa only [physicalHazardExtension, Function.comp_def] using
    hhazard.comp_continuous hmax hrange

/-- All analytic family estimates needed by the physical-support
contraction theorem for a regularized-Weibull target. -/
theorem regularizedWeibull_physicalHazardExtension_data
    (lambda0 Delta tau alpha : ℝ)
    (hlambda0 : 0 < lambda0) (hDelta : 0 ≤ Delta)
    (htau : 0 < tau) (halpha : 0 < alpha) (halphaOne : alpha ≠ 1) :
    let hazard := physicalHazardExtension
      (regularizedWeibullHazard lambda0 Delta tau alpha)
    Continuous hazard ∧
    (∀ age, 0 ≤ hazard age) ∧
    (∀ age, |hazard age| ≤ lambda0 + Delta) ∧
    (∀ age, 0 ≤ age →
      hazard age ∈ Set.Icc lambda0 (lambda0 + Delta)) ∧
    (∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      |hazard a - hazard b| ≤
        Delta * boundedAgeCost (|alpha - 1| / tau) a b) ∧
    (∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess (|alpha - 1| / tau) hazard a b ≤
        (regularizedWeibullResetTheta alpha * Delta) *
          boundedAgeCost (|alpha - 1| / tau) a b) := by
  dsimp only
  have hcontOn :
      ContinuousOn
        (regularizedWeibullHazard lambda0 Delta tau alpha)
        (Set.Ici (0 : ℝ)) := by
    intro age hage
    exact (regularizedWeibullHazard_hasDerivAt
      lambda0 Delta tau alpha age htau hage).continuousAt.continuousWithinAt
  have hrange (age : ℝ) :
      lambda0 ≤ physicalHazardExtension
          (regularizedWeibullHazard lambda0 Delta tau alpha) age ∧
        physicalHazardExtension
          (regularizedWeibullHazard lambda0 Delta tau alpha) age ≤
            lambda0 + Delta := by
    unfold physicalHazardExtension
    exact regularizedWeibullHazard_range lambda0 Delta tau alpha (max age 0)
      halpha halphaOne hDelta (le_max_right _ _) htau
  refine ⟨continuous_physicalHazardExtension _ hcontOn,
    fun age => hlambda0.le.trans (hrange age).1, ?_, ?_, ?_, ?_⟩
  · intro age
    rw [abs_of_nonneg (hlambda0.le.trans (hrange age).1)]
    exact (hrange age).2
  · intro age hage
    simpa [physicalHazardExtension_of_nonneg _ age hage] using
      (regularizedWeibullHazard_range lambda0 Delta tau alpha age
        halpha halphaOne hDelta hage htau)
  · intro a ha b hb
    simpa [physicalHazardExtension_of_nonneg _ a ha,
      physicalHazardExtension_of_nonneg _ b hb] using
        (regularizedWeibullHazard_metricModulus
          lambda0 Delta tau alpha hDelta htau halpha halphaOne a ha b hb)
  · intro a ha b hb
    simpa only [positiveResetExcess,
      physicalHazardExtension_of_nonneg _ a ha,
      physicalHazardExtension_of_nonneg _ b hb] using
        (regularizedWeibull_resetAwareModulus
          lambda0 Delta tau alpha hDelta htau halpha halphaOne a ha b hb)

/-- Physical-extension data for the balanced two-component
hyperexponential target. -/
theorem balancedHyperexponential_physicalHazardExtension_data
    (mu Delta : ℝ) (hmu : 0 < mu) (hDelta : 0 < Delta) :
    let hazard := physicalHazardExtension
      (balancedHyperexponentialHazard mu Delta)
    Continuous hazard ∧
    (∀ age, 0 ≤ hazard age) ∧
    (∀ age, |hazard age| ≤ mu + Delta / 2) ∧
    (∀ age, 0 ≤ age →
      hazard age ∈ Set.Icc mu (mu + Delta / 2)) ∧
    (∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      |hazard a - hazard b| ≤
        (Delta / 2) * boundedAgeCost (Delta / 2) a b) ∧
    (∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess (Delta / 2) hazard a b ≤
        (balancedHyperexponentialTheta * Delta) *
          boundedAgeCost (Delta / 2) a b) := by
  dsimp only
  have hcont :
      Continuous (balancedHyperexponentialHazard mu Delta) := by
    rw [continuous_iff_continuousAt]
    intro age
    exact (balancedHyperexponentialHazard_hasDerivAt
      mu Delta age).continuousAt
  have hrange (age : ℝ) :
      mu ≤ physicalHazardExtension
          (balancedHyperexponentialHazard mu Delta) age ∧
        physicalHazardExtension
          (balancedHyperexponentialHazard mu Delta) age ≤ mu + Delta / 2 := by
    unfold physicalHazardExtension
    exact balancedHyperexponentialHazard_range mu Delta (max age 0)
      hDelta.le (le_max_right _ _)
  refine ⟨continuous_physicalHazardExtension _ hcont.continuousOn,
    fun age => hmu.le.trans (hrange age).1, ?_, ?_, ?_, ?_⟩
  · intro age
    rw [abs_of_nonneg (hmu.le.trans (hrange age).1)]
    exact (hrange age).2
  · intro age hage
    simpa [physicalHazardExtension_of_nonneg _ age hage] using
      (balancedHyperexponentialHazard_range mu Delta age hDelta.le hage)
  · intro a ha b hb
    simpa [physicalHazardExtension_of_nonneg _ a ha,
      physicalHazardExtension_of_nonneg _ b hb] using
        (balancedHyperexponentialHazard_metricModulus
          mu Delta hDelta a ha b hb)
  · intro a ha b hb
    simpa only [positiveResetExcess,
      physicalHazardExtension_of_nonneg _ a ha,
      physicalHazardExtension_of_nonneg _ b hb] using
        (balancedHyperexponential_resetAwareModulus
          mu Delta hDelta a ha b hb)

/-- The dimensionless lower bound in the regularized-Weibull PDE
contraction rate, with `k = m - 1`. -/
def regularizedWeibullPDERateFactor (k : ℕ) (delta theta : ℝ) : ℝ :=
  ((1 + delta) ^ k)⁻¹ * (1 - theta * delta) -
    (k : ℝ) * delta * (1 + delta) ^ k

/-- The manuscript's displayed regularized-Weibull rate. -/
def regularizedWeibullPDERate
    (k : ℕ) (lambda0 delta theta : ℝ) : ℝ :=
  lambda0 * regularizedWeibullPDERateFactor k delta theta

/-- The displayed contrast condition is exactly strong enough to make the
explicit regularized-Weibull rate positive. -/
theorem regularizedWeibullPDERate_pos
    (k : ℕ) (lambda0 delta theta : ℝ)
    (hlambda0 : 0 < lambda0) (hdelta : 0 ≤ delta)
    (hcriterion :
      1 - theta * delta >
        (k : ℝ) * delta * (1 + delta) ^ (2 * k)) :
    0 < regularizedWeibullPDERate k lambda0 delta theta := by
  have hbase : 0 < 1 + delta := by linarith
  have hpow : 0 < (1 + delta) ^ k := pow_pos hbase _
  have hfactor :
      0 < ((1 + delta) ^ k)⁻¹ * (1 - theta * delta) -
        (k : ℝ) * delta * (1 + delta) ^ k := by
    have hscaled := mul_lt_mul_of_pos_left hcriterion (inv_pos.mpr hpow)
    have hpowTwo : (1 + delta) ^ (2 * k) = ((1 + delta) ^ k) ^ 2 := by
      rw [show 2 * k = k + k by omega, pow_add]
      ring
    rw [hpowTwo] at hscaled
    have hsimp :
        ((1 + delta) ^ k)⁻¹ *
            ((k : ℝ) * delta * ((1 + delta) ^ k) ^ 2) =
          (k : ℝ) * delta * (1 + delta) ^ k := by
      field_simp [hpow.ne']
    rw [hsimp] at hscaled
    linarith
  exact mul_pos hlambda0 hfactor

/-- Uniform evaluation of the exact nonlinear contraction margin for a
regularized-Weibull hazard.  The renewal rate may be any value in the
manuscript's a priori interval
`[lambda0, lambda0 * (1 + delta)]`. -/
theorem regularizedWeibullPDERate_le_exactMargin
    (k : ℕ) (lambda0 delta theta rho : ℝ)
    (hk : 1 ≤ k) (hlambda0 : 0 < lambda0) (hdelta : 0 ≤ delta)
    (hrho : rho ∈ Set.Icc lambda0 (lambda0 * (1 + delta)))
    (hcriterion :
      1 - theta * delta >
        (k : ℝ) * delta * (1 + delta) ^ (2 * k)) :
    regularizedWeibullPDERate k lambda0 delta theta ≤
      nonlinearPDEContractionMargin
        (feedbackPower rho k lambda0)
        lambda0 (theta * lambda0 * delta)
        (lambda0 * (1 + delta))
        (feedbackPowerLipschitzCoefficient
          rho (lambda0 * (1 + delta)) k)
        (lambda0 * delta) := by
  have hbase : 0 < 1 + delta := by linarith
  have hrhoPos : 0 < rho := hlambda0.trans_le hrho.1
  have hgood : 0 ≤ 1 - theta * delta := by
    have hright :
        0 ≤ (k : ℝ) * delta * (1 + delta) ^ (2 * k) := by positivity
    linarith
  have hratioLow : (1 + delta)⁻¹ ≤ lambda0 / rho := by
    calc
      (1 + delta)⁻¹ = 1 / (1 + delta) := by simp
      _ ≤ lambda0 / rho := by
        rw [div_le_div_iff₀ hbase hrhoPos]
        simpa only [one_mul] using hrho.2
  have hratioHigh :
      lambda0 * (1 + delta) / rho ≤ 1 + delta := by
    rw [div_le_iff₀ hrhoPos]
    simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_right hrho.1 hbase.le)
  have hfirst :
      lambda0 * ((1 + delta) ^ k)⁻¹ * (1 - theta * delta) ≤
        feedbackPower rho k lambda0 *
          (lambda0 - theta * lambda0 * delta) := by
    have hpowLow :
        ((1 + delta)⁻¹) ^ k ≤ (lambda0 / rho) ^ k :=
      pow_le_pow_left₀ (inv_nonneg.mpr hbase.le) hratioLow k
    have hinvPow : ((1 + delta) ^ k)⁻¹ = ((1 + delta)⁻¹) ^ k := by
      exact (inv_pow (1 + delta) k).symm
    rw [hinvPow]
    unfold feedbackPower
    calc
      lambda0 * ((1 + delta)⁻¹) ^ k * (1 - theta * delta) ≤
          lambda0 * (lambda0 / rho) ^ k * (1 - theta * delta) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowLow hlambda0.le) hgood
      _ = (lambda0 / rho) ^ k *
          (lambda0 - theta * lambda0 * delta) := by ring
  have hpowerHigh :
      (lambda0 * (1 + delta) / rho) ^ k ≤ (1 + delta) ^ k :=
    pow_le_pow_left₀
      (div_nonneg (mul_nonneg hlambda0.le hbase.le) hrhoPos.le)
      hratioHigh k
  have hsecondIdentity :
      lambda0 * (1 + delta) *
          feedbackPowerLipschitzCoefficient
            rho (lambda0 * (1 + delta)) k *
          (lambda0 * delta) =
        (k : ℝ) * (lambda0 * delta) *
          (lambda0 * (1 + delta) / rho) ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hsub : j.succ - 1 = j := by omega
    simp only [feedbackPowerLipschitzCoefficient, hsub, pow_succ]
    field_simp [hrhoPos.ne']
  have hsecond :
      lambda0 * (1 + delta) *
          feedbackPowerLipschitzCoefficient
            rho (lambda0 * (1 + delta)) k *
          (lambda0 * delta) ≤
        lambda0 * ((k : ℝ) * delta * (1 + delta) ^ k) := by
    rw [hsecondIdentity]
    have hcoef : 0 ≤ (k : ℝ) * (lambda0 * delta) := by positivity
    calc
      (k : ℝ) * (lambda0 * delta) *
          (lambda0 * (1 + delta) / rho) ^ k ≤
          (k : ℝ) * (lambda0 * delta) * (1 + delta) ^ k :=
        mul_le_mul_of_nonneg_left hpowerHigh hcoef
      _ = lambda0 * ((k : ℝ) * delta * (1 + delta) ^ k) := by ring
  unfold regularizedWeibullPDERate regularizedWeibullPDERateFactor
    nonlinearPDEContractionMargin
  linarith

/-- The numerical example quoted in the manuscript: for three-body
interactions, ten-percent contrast, and shape `alpha = 1/2`, the
dimensionless rate is larger than `0.568`. -/
theorem regularizedWeibullPDERateFactor_three_body_example :
    568 / 1000 <
      regularizedWeibullPDERateFactor 2 (1 / 10)
        (regularizedWeibullResetTheta (1 / 2)) := by
  rw [regularizedWeibullResetTheta_one_half]
  unfold regularizedWeibullPDERateFactor
  have hsqrt : 17 / 10 < Real.sqrt 3 := by
    have hsquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hsqrtNonneg := Real.sqrt_nonneg 3
    nlinarith
  have hsqrtPos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have htheta : 1 / (3 * Real.sqrt 3) < 10 / 51 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * Real.sqrt 3)]
    nlinarith
  have htheta' : (Real.sqrt 3)⁻¹ * (1 / 3 : ℝ) < 10 / 51 := by
    calc
      (Real.sqrt 3)⁻¹ * (1 / 3 : ℝ) =
          1 / (3 * Real.sqrt 3) := by
        field_simp [hsqrtPos.ne']
      _ < 10 / 51 := htheta
  norm_num
  linarith [htheta']

/-- Law-level global regularized-Weibull selection with the manuscript's
explicit exponent.  The time horizon is arbitrary, so this is the direct
physical-time specialization of the nonlinear Dynkin contraction theorem. -/
theorem regularizedWeibull_nonlinearCouplingDynkin_decay
    (k : ℕ) (lambda0 delta tau alpha rho T : ℝ)
    (hk : 1 ≤ k) (hlambda0 : 0 < lambda0) (hdelta : 0 ≤ delta)
    (htau : 0 < tau) (halpha : 0 < alpha) (halphaOne : alpha ≠ 1)
    (hrho : rho ∈ Set.Icc lambda0 (lambda0 * (1 + delta)))
    (hcriterion :
      1 - regularizedWeibullResetTheta alpha * delta >
        (k : ℝ) * delta * (1 + delta) ^ (2 * k))
    (P : Measure (ℝ → ℝ × ℝ)) (hP : IsProbabilityMeasure P)
    (mu nu : ℝ → Measure ℝ)
    (hmuProb : ∀ t, IsProbabilityMeasure (mu t))
    (hnuProb : ∀ t, IsProbabilityMeasure (nu t))
    (hmuPhysical : ∀ t, ∀ᵐ a ∂mu t, 0 ≤ a)
    (hnuPhysical : ∀ t, ∀ᵐ b ∂nu t, 0 ≤ b)
    (hT : 0 ≤ T)
    (hcoupling : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsAgeCoupling (mu t) (nu t) (ageCouplingRealTimeMarginal P t))
    (hcontinuous : ContinuousOn
      (ageCouplingExpectedCost (|alpha - 1| / tau) P)
      (Set.Icc (0 : ℝ) T))
    (hDynkin : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt
        (ageCouplingExpectedCost (|alpha - 1| / tau) P)
        (∫ p, nonlinearAgeCouplingDrift (|alpha - 1| / tau)
          (physicalHazardExtension
            (regularizedWeibullHazard
              lambda0 (lambda0 * delta) tau alpha))
          (feedbackPower rho k
            (∫ a, physicalHazardExtension
              (regularizedWeibullHazard
                lambda0 (lambda0 * delta) tau alpha) a ∂mu t))
          (feedbackPower rho k
            (∫ b, physicalHazardExtension
              (regularizedWeibullHazard
                lambda0 (lambda0 * delta) tau alpha) b ∂nu t))
          p.1 p.2 ∂ageCouplingRealTimeMarginal P t)
        (Set.Ici t) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein (|alpha - 1| / tau) (mu t) (nu t) ≤
        Real.exp
          (-regularizedWeibullPDERate k lambda0 delta
            (regularizedWeibullResetTheta alpha) * t) *
          ageCouplingExpectedCost (|alpha - 1| / tau) P 0 := by
  letI : IsProbabilityMeasure P := hP
  let hazard := physicalHazardExtension
    (regularizedWeibullHazard lambda0 (lambda0 * delta) tau alpha)
  have hDelta : 0 ≤ lambda0 * delta :=
    mul_nonneg hlambda0.le hdelta
  rcases regularizedWeibull_physicalHazardExtension_data
      lambda0 (lambda0 * delta) tau alpha hlambda0 hDelta htau halpha
        halphaOne with
    ⟨hhazard, hhazardNonneg, hhazardAbs, hhazardBounds, hmetric, hexcess⟩
  have heta : 0 ≤ |alpha - 1| / tau :=
    div_nonneg (abs_nonneg _) htau.le
  have hgapFactor :
      0 ≤ 1 - regularizedWeibullResetTheta alpha * delta := by
    have hright :
        0 ≤ (k : ℝ) * delta * (1 + delta) ^ (2 * k) := by positivity
    linarith
  have hgap :
      0 ≤ lambda0 -
        regularizedWeibullResetTheta alpha * (lambda0 * delta) := by
    rw [show lambda0 -
        regularizedWeibullResetTheta alpha * (lambda0 * delta) =
      lambda0 *
        (1 - regularizedWeibullResetTheta alpha * delta) by ring]
    positivity
  have hhazardAbs' : ∀ age, |hazard age| ≤ lambda0 * (1 + delta) := by
    intro age
    simpa [hazard, mul_add] using hhazardAbs age
  have hhazardBounds' : ∀ age, 0 ≤ age →
      hazard age ∈ Set.Icc lambda0 (lambda0 * (1 + delta)) := by
    intro age hage
    simpa [hazard, mul_add] using hhazardBounds age hage
  have hexact :=
    boundedAgeWasserstein_decay_of_nonlinearCouplingDynkin_on_nonneg
      (|alpha - 1| / tau) rho lambda0 (lambda0 * (1 + delta))
      (lambda0 * delta)
      (regularizedWeibullResetTheta alpha * (lambda0 * delta))
      (lambda0 * (1 + delta)) T k hazard P mu nu hmuProb hnuProb
      hmuPhysical hnuPhysical hT heta (hlambda0.trans_le hrho.1)
      hlambda0.le (by positivity) hgap hhazard hhazardAbs' hhazardNonneg
      hhazardBounds' hmetric hexcess hcoupling hcontinuous hDynkin
  have hmargin :=
    regularizedWeibullPDERate_le_exactMargin k lambda0 delta
      (regularizedWeibullResetTheta alpha) rho hk hlambda0 hdelta hrho
      hcriterion
  have hmargin' :
      regularizedWeibullPDERate k lambda0 delta
          (regularizedWeibullResetTheta alpha) ≤
        nonlinearPDEContractionMargin (feedbackPower rho k lambda0)
          lambda0
          (regularizedWeibullResetTheta alpha * (lambda0 * delta))
          (lambda0 * (1 + delta))
          (feedbackPowerLipschitzCoefficient
            rho (lambda0 * (1 + delta)) k)
          (lambda0 * delta) := by
    simpa only [mul_assoc] using hmargin
  intro t ht
  have hcost0 :
      0 ≤ ageCouplingExpectedCost (|alpha - 1| / tau) P 0 :=
    ageCouplingExpectedCost_nonneg _ P heta 0
  calc
    boundedAgeWasserstein (|alpha - 1| / tau) (mu t) (nu t) ≤
        Real.exp
          (-nonlinearPDEContractionMargin (feedbackPower rho k lambda0)
            lambda0
            (regularizedWeibullResetTheta alpha * (lambda0 * delta))
            (lambda0 * (1 + delta))
            (feedbackPowerLipschitzCoefficient
              rho (lambda0 * (1 + delta)) k)
            (lambda0 * delta) * t) *
          ageCouplingExpectedCost (|alpha - 1| / tau) P 0 :=
      hexact t ht
    _ ≤ Real.exp
          (-regularizedWeibullPDERate k lambda0 delta
            (regularizedWeibullResetTheta alpha) * t) *
          ageCouplingExpectedCost (|alpha - 1| / tau) P 0 := by
      apply mul_le_mul_of_nonneg_right _ hcost0
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg hmargin') ht.1

/-- Renewal rate of the balanced two-component hyperexponential law. -/
def balancedHyperexponentialRenewalRate (mu Delta : ℝ) : ℝ :=
  (1 / (2 * mu) + 1 / (2 * (mu + Delta)))⁻¹

/-- Exact nonlinear PDE contraction margin for the balanced
hyperexponential family. -/
def balancedHyperexponentialPDERate
    (k : ℕ) (mu Delta : ℝ) : ℝ :=
  let rho := balancedHyperexponentialRenewalRate mu Delta
  nonlinearPDEContractionMargin
    (feedbackPower rho k mu)
    mu (balancedHyperexponentialTheta * Delta)
    (mu + Delta / 2)
    (feedbackPowerLipschitzCoefficient rho (mu + Delta / 2) k)
    (Delta / 2)

theorem balancedHyperexponentialRenewalRate_pos
    (mu Delta : ℝ) (hmu : 0 < mu) (hDelta : 0 ≤ Delta) :
    0 < balancedHyperexponentialRenewalRate mu Delta := by
  unfold balancedHyperexponentialRenewalRate
  apply inv_pos.mpr
  positivity

theorem balancedHyperexponentialRenewalRate_eq
    (mu Delta : ℝ) (hmu : 0 < mu) (hDelta : 0 ≤ Delta) :
    balancedHyperexponentialRenewalRate mu Delta =
      2 * mu * (mu + Delta) / (2 * mu + Delta) := by
  have hmuDelta : 0 < mu + Delta := by linarith
  have hdenom : 0 < 2 * mu + Delta := by linarith
  unfold balancedHyperexponentialRenewalRate
  field_simp [hmu.ne', hmuDelta.ne', hdenom.ne']
  ring

/-- Expanded form of the exact balanced-hyperexponential contraction
margin.  This is the two sides of the manuscript's boxed criterion. -/
theorem balancedHyperexponentialPDERate_eq
    (k : ℕ) (mu Delta : ℝ) :
    balancedHyperexponentialPDERate k mu Delta =
      (mu / balancedHyperexponentialRenewalRate mu Delta) ^ k *
          (mu - balancedHyperexponentialTheta * Delta) -
        (mu + Delta / 2) *
          ((k : ℝ) *
            ((mu + Delta / 2) /
              balancedHyperexponentialRenewalRate mu Delta) ^ (k - 1) /
            balancedHyperexponentialRenewalRate mu Delta) *
          (Delta / 2) := by
  rfl

/-- Literal expanded form printed in the manuscript, with the feedback
derivative denominator collected as `rho ^ k`. -/
theorem balancedHyperexponentialPDERate_eq_manuscript
    (k : ℕ) (mu Delta : ℝ) (hk : 1 ≤ k)
    (hrho : 0 < balancedHyperexponentialRenewalRate mu Delta) :
    balancedHyperexponentialPDERate k mu Delta =
      (mu / balancedHyperexponentialRenewalRate mu Delta) ^ k *
          (mu - balancedHyperexponentialTheta * Delta) -
        (mu + Delta / 2) *
          ((k : ℝ) * (mu + Delta / 2) ^ (k - 1) /
            balancedHyperexponentialRenewalRate mu Delta ^ k) *
          (Delta / 2) := by
  rw [balancedHyperexponentialPDERate_eq]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsub : j.succ - 1 = j := by omega
  simp only [hsub]
  have hcoefficient :
      (j.succ : ℝ) *
            ((mu + Delta / 2) /
              balancedHyperexponentialRenewalRate mu Delta) ^ j /
            balancedHyperexponentialRenewalRate mu Delta =
        (j.succ : ℝ) * (mu + Delta / 2) ^ j /
          balancedHyperexponentialRenewalRate mu Delta ^ j.succ := by
    rw [div_pow, pow_succ]
    field_simp [hrho.ne']
  rw [hcoefficient]

/-- The manuscript's balanced-hyperexponential boxed inequality is exactly
positivity of the nonlinear PDE contraction exponent. -/
theorem balancedHyperexponentialPDERate_pos
    (k : ℕ) (mu Delta : ℝ)
    (hcriterion :
      (mu / balancedHyperexponentialRenewalRate mu Delta) ^ k *
          (mu - balancedHyperexponentialTheta * Delta) >
        (mu + Delta / 2) *
          ((k : ℝ) *
            ((mu + Delta / 2) /
              balancedHyperexponentialRenewalRate mu Delta) ^ (k - 1) /
            balancedHyperexponentialRenewalRate mu Delta) *
          (Delta / 2)) :
    0 < balancedHyperexponentialPDERate k mu Delta := by
  rw [balancedHyperexponentialPDERate_eq]
  linarith

/-- Positivity directly from the boxed form as it appears in the
manuscript. -/
theorem balancedHyperexponentialPDERate_pos_of_manuscript_condition
    (k : ℕ) (mu Delta : ℝ) (hk : 1 ≤ k)
    (hrho : 0 < balancedHyperexponentialRenewalRate mu Delta)
    (hcriterion :
      (mu / balancedHyperexponentialRenewalRate mu Delta) ^ k *
          (mu - balancedHyperexponentialTheta * Delta) >
        (mu + Delta / 2) *
          ((k : ℝ) * (mu + Delta / 2) ^ (k - 1) /
            balancedHyperexponentialRenewalRate mu Delta ^ k) *
          (Delta / 2)) :
    0 < balancedHyperexponentialPDERate k mu Delta := by
  rw [balancedHyperexponentialPDERate_eq_manuscript k mu Delta hk hrho]
  linarith

theorem fourteen_thirds_lt_exp_seventeen_elevenths :
    (14 / 3 : ℝ) < Real.exp (17 / 11) := by
  have hseries := Real.sum_le_exp_of_nonneg
    (x := (17 / 11 : ℝ)) (by norm_num) 7
  norm_num [Finset.sum_range_succ] at hseries
  exact (by norm_num : (14 / 3 : ℝ) <
    5975771521 / 1275523920).trans_le hseries

theorem eleven_seventeenths_lt_tanh_seventeen_twentyseconds :
    (11 / 17 : ℝ) < Real.tanh (17 / 22) := by
  have hexp := fourteen_thirds_lt_exp_seventeen_elevenths
  have hepos : 0 < Real.exp (17 / 22 : ℝ) := Real.exp_pos _
  have henegpos : 0 < Real.exp (-(17 / 22 : ℝ)) := Real.exp_pos _
  have hprod :
      Real.exp (17 / 22 : ℝ) * Real.exp (-(17 / 22 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hsq :
      Real.exp (17 / 22 : ℝ) * Real.exp (17 / 22 : ℝ) =
        Real.exp (17 / 11 : ℝ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.tanh_eq]
  rw [lt_div_iff₀ (add_pos hepos henegpos)]
  nlinarith

theorem balancedHyperexponentialRoot_lt_seventeen_elevenths :
    balancedHyperexponentialRoot < 17 / 11 := by
  have hvalue :
      1 < balancedHyperexponentialRootFunction (17 / 11) := by
    unfold balancedHyperexponentialRootFunction
    have htanh := eleven_seventeenths_lt_tanh_seventeen_twentyseconds
    norm_num at htanh ⊢
    nlinarith
  by_contra hnot
  have hle : (17 / 11 : ℝ) ≤ balancedHyperexponentialRoot :=
    le_of_not_gt hnot
  have hmono :=
    strictMonoOn_balancedHyperexponentialRootFunction.monotoneOn
      (show (17 / 11 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show balancedHyperexponentialRoot ∈ Set.Ici 0 by
        exact balancedHyperexponentialRoot_spec.1.1.le)
      hle
  rw [balancedHyperexponentialRoot_spec.2] at hmono
  exact (not_lt_of_ge hmono) hvalue

theorem one_lt_balancedHyperexponentialRoot :
    1 < balancedHyperexponentialRoot := by
  have hvalue :
      balancedHyperexponentialRootFunction 1 < 1 := by
    unfold balancedHyperexponentialRootFunction
    simpa using Real.tanh_lt_one (1 / 2 : ℝ)
  by_contra hnot
  have hle : balancedHyperexponentialRoot ≤ 1 := le_of_not_gt hnot
  have hmono :=
    strictMonoOn_balancedHyperexponentialRootFunction.monotoneOn
      (show balancedHyperexponentialRoot ∈ Set.Ici 0 by
        exact balancedHyperexponentialRoot_spec.1.1.le)
      (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
      hle
  rw [balancedHyperexponentialRoot_spec.2] at hmono
  exact (not_lt_of_ge hmono) hvalue

theorem balancedHyperexponentialTheta_eq_root_expression :
    balancedHyperexponentialTheta =
      (balancedHyperexponentialRoot ^ 2 - 1) /
        (4 * balancedHyperexponentialRoot) := by
  let x := balancedHyperexponentialRoot
  have hx : 0 < x := balancedHyperexponentialRoot_spec.1.1
  have hcosh : 0 < Real.cosh (x / 2) := Real.cosh_pos _
  have hroot :
      x * Real.tanh (x / 2) = 1 :=
    balancedHyperexponentialRoot_spec.2
  have htanh : Real.tanh (x / 2) = 1 / x := by
    apply (eq_div_iff hx.ne').2
    simpa only [one_mul, mul_comm] using hroot
  have hsech :
      1 / Real.cosh (x / 2) ^ 2 =
        1 - Real.tanh (x / 2) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hidentity := Real.cosh_sq_sub_sinh_sq (x / 2)
    field_simp [hcosh.ne']
    nlinarith
  unfold balancedHyperexponentialTheta
  change x / (4 * Real.cosh (x / 2) ^ 2) = (x ^ 2 - 1) / (4 * x)
  rw [show x / (4 * Real.cosh (x / 2) ^ 2) =
      x / 4 * (1 / Real.cosh (x / 2) ^ 2) by
        field_simp [hcosh.ne']]
  rw [hsech, htanh]
  field_simp [hx.ne']

theorem balancedHyperexponentialTheta_lt_nine_fortieths :
    balancedHyperexponentialTheta < 9 / 40 := by
  rw [balancedHyperexponentialTheta_eq_root_expression]
  let x := balancedHyperexponentialRoot
  have hx : 1 < x := one_lt_balancedHyperexponentialRoot
  have hxupper : x < 17 / 11 :=
    balancedHyperexponentialRoot_lt_seventeen_elevenths
  rw [div_lt_iff₀ (by positivity : 0 < 4 * x)]
  have hproduct :
      0 < ((17 / 11 : ℝ) - x) *
        ((17 / 11 : ℝ) + x - 9 / 10) := by
    apply mul_pos
    · linarith
    · linarith
  nlinarith

/-- The numerical margin in the manuscript's three-body balanced
hyperexponential example. -/
theorem balancedHyperexponentialPDERate_three_body_example :
    (790 / 1000 : ℝ) <
      balancedHyperexponentialPDERate 2 1 (1 / 10) := by
  have hrho :
      balancedHyperexponentialRenewalRate 1 (1 / 10) = 22 / 21 := by
    rw [balancedHyperexponentialRenewalRate_eq 1 (1 / 10)
      (by norm_num) (by norm_num)]
    norm_num
  rw [balancedHyperexponentialPDERate_eq, hrho]
  have htheta := balancedHyperexponentialTheta_lt_nine_fortieths
  norm_num at htheta ⊢
  linarith

/-- Law-level global selection theorem for the balanced
hyperexponential family, with the exact manuscript contraction exponent. -/
theorem balancedHyperexponential_nonlinearCouplingDynkin_decay
    (k : ℕ) (mu Delta T : ℝ)
    (hk : 1 ≤ k) (hmu : 0 < mu) (hDelta : 0 < Delta)
    (hcriterion :
      (mu / balancedHyperexponentialRenewalRate mu Delta) ^ k *
          (mu - balancedHyperexponentialTheta * Delta) >
        (mu + Delta / 2) *
          ((k : ℝ) * (mu + Delta / 2) ^ (k - 1) /
            balancedHyperexponentialRenewalRate mu Delta ^ k) *
          (Delta / 2))
    (P : Measure (ℝ → ℝ × ℝ)) (hP : IsProbabilityMeasure P)
    (muLaw nuLaw : ℝ → Measure ℝ)
    (hmuProb : ∀ t, IsProbabilityMeasure (muLaw t))
    (hnuProb : ∀ t, IsProbabilityMeasure (nuLaw t))
    (hmuPhysical : ∀ t, ∀ᵐ a ∂muLaw t, 0 ≤ a)
    (hnuPhysical : ∀ t, ∀ᵐ b ∂nuLaw t, 0 ≤ b)
    (hT : 0 ≤ T)
    (hcoupling : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsAgeCoupling (muLaw t) (nuLaw t)
        (ageCouplingRealTimeMarginal P t))
    (hcontinuous : ContinuousOn
      (ageCouplingExpectedCost (Delta / 2) P) (Set.Icc (0 : ℝ) T))
    (hDynkin : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (ageCouplingExpectedCost (Delta / 2) P)
        (∫ p, nonlinearAgeCouplingDrift (Delta / 2)
          (physicalHazardExtension
            (balancedHyperexponentialHazard mu Delta))
          (feedbackPower (balancedHyperexponentialRenewalRate mu Delta) k
            (∫ a, physicalHazardExtension
              (balancedHyperexponentialHazard mu Delta) a ∂muLaw t))
          (feedbackPower (balancedHyperexponentialRenewalRate mu Delta) k
            (∫ b, physicalHazardExtension
              (balancedHyperexponentialHazard mu Delta) b ∂nuLaw t))
          p.1 p.2 ∂ageCouplingRealTimeMarginal P t)
        (Set.Ici t) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein (Delta / 2) (muLaw t) (nuLaw t) ≤
        Real.exp (-balancedHyperexponentialPDERate k mu Delta * t) *
          ageCouplingExpectedCost (Delta / 2) P 0 := by
  letI : IsProbabilityMeasure P := hP
  let rho := balancedHyperexponentialRenewalRate mu Delta
  let hazard := physicalHazardExtension
    (balancedHyperexponentialHazard mu Delta)
  have hrho : 0 < rho :=
    balancedHyperexponentialRenewalRate_pos mu Delta hmu hDelta.le
  rcases balancedHyperexponential_physicalHazardExtension_data
      mu Delta hmu hDelta with
    ⟨hhazard, hhazardNonneg, hhazardAbs, hhazardBounds, hmetric, hexcess⟩
  have hright :
      0 ≤ (mu + Delta / 2) *
          ((k : ℝ) * (mu + Delta / 2) ^ (k - 1) / rho ^ k) *
          (Delta / 2) := by
    positivity
  have hlhs :
      0 < (mu / rho) ^ k *
        (mu - balancedHyperexponentialTheta * Delta) := by
    exact hright.trans_lt hcriterion
  have hfactor :
      0 < mu - balancedHyperexponentialTheta * Delta := by
    rcases (mul_pos_iff.mp hlhs) with h | h
    · exact h.2
    · exact False.elim
        (not_lt_of_ge (pow_pos (div_pos hmu hrho) k).le h.1)
  have hexact :=
    boundedAgeWasserstein_decay_of_nonlinearCouplingDynkin_on_nonneg
      (Delta / 2) rho mu (mu + Delta / 2) (Delta / 2)
      (balancedHyperexponentialTheta * Delta) (mu + Delta / 2) T k
      hazard P muLaw nuLaw hmuProb hnuProb hmuPhysical hnuPhysical hT
      (by positivity) hrho hmu.le (by positivity) hfactor.le hhazard
      hhazardAbs hhazardNonneg hhazardBounds hmetric hexcess hcoupling
      hcontinuous hDynkin
  simpa [rho, balancedHyperexponentialPDERate] using hexact

/-- Global characteristic-PDE selection for the bounded
regularized-Weibull family.  This is the all-time restart-atlas
specialization of the physical-support contraction theorem, with the
explicit lower-bound exponent printed in the manuscript. -/
theorem regularizedWeibull_gluedSlabDensities_decay
    {slabLength : ℝ} (hslab : 0 < slabLength)
    (k : ℕ) (lambda0 delta tau alpha rho : ℝ)
    (hk : 1 ≤ k) (hlambda0 : 0 < lambda0) (hdelta : 0 ≤ delta)
    (htau : 0 < tau) (halpha : 0 < alpha) (halphaOne : alpha ≠ 1)
    (hrho : rho ∈ Set.Icc lambda0 (lambda0 * (1 + delta)))
    (hcriterion :
      1 - regularizedWeibullResetTheta alpha * delta >
        (k : ℝ) * delta * (1 + delta) ^ (2 * k))
    (initialμ initialν : ℝ → ℝ)
    (hinitialμ : Integrable initialμ) (hinitialν : Integrable initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (slabsμ slabsν : ℕ → ℝ → ℝ → ℝ)
    (Bμ Bν C : ℝ)
    (hbaseμ : IsIntegrableFiniteHorizonNonlinearMildSolution hslab.le
      initialμ
        (physicalHazardExtension
          (regularizedWeibullHazard
            lambda0 (lambda0 * delta) tau alpha))
        Bμ rho (k + 1) (slabsμ 0))
    (hstepμ : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hslab.le
        (physicalAgeSlice (slabsμ n) slabLength)
        (physicalHazardExtension
          (regularizedWeibullHazard
            lambda0 (lambda0 * delta) tau alpha))
        Bμ rho (k + 1) (slabsμ (n + 1)))
    (hbaseν : IsIntegrableFiniteHorizonNonlinearMildSolution hslab.le
      initialν
        (physicalHazardExtension
          (regularizedWeibullHazard
            lambda0 (lambda0 * delta) tau alpha))
        Bν rho (k + 1) (slabsν 0))
    (hstepν : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hslab.le
        (physicalAgeSlice (slabsν n) slabLength)
        (physicalHazardExtension
          (regularizedWeibullHazard
            lambda0 (lambda0 * delta) tau alpha))
        Bν rho (k + 1) (slabsν (n + 1)))
    (hfeedbackBoundμ : (Bμ / rho) ^ k ≤ C)
    (hfeedbackBoundν : (Bν / rho) ^ k ≤ C)
    (hC : 0 ≤ C) :
    0 < regularizedWeibullPDERate k lambda0 delta
        (regularizedWeibullResetTheta alpha) ∧
      ∀ t, 0 ≤ t →
        boundedAgeWasserstein (|alpha - 1| / tau)
          (ageDensitySliceMeasure
            (gluedSlabDensity slabLength slabsμ) t)
          (ageDensitySliceMeasure
            (gluedSlabDensity slabLength slabsν) t) ≤
        Real.exp
          (-regularizedWeibullPDERate k lambda0 delta
            (regularizedWeibullResetTheta alpha) * t) *
          boundedAgeWasserstein (|alpha - 1| / tau)
            (ageDensitySliceMeasure (fun a _time => initialμ a) 0)
            (ageDensitySliceMeasure (fun a _time => initialν a) 0) := by
  let hazard := physicalHazardExtension
    (regularizedWeibullHazard lambda0 (lambda0 * delta) tau alpha)
  have hDelta : 0 ≤ lambda0 * delta := by positivity
  rcases regularizedWeibull_physicalHazardExtension_data
      lambda0 (lambda0 * delta) tau alpha hlambda0 hDelta htau halpha
        halphaOne with
    ⟨hhazard, hhazardNonneg, hhazardAbs, hhazardBounds, hmetric, hexcess⟩
  have heta : 0 ≤ |alpha - 1| / tau := by positivity
  have hhplus : 0 ≤ lambda0 * (1 + delta) := by positivity
  have hgapFactor :
      0 ≤ 1 - regularizedWeibullResetTheta alpha * delta := by
    have hright :
        0 ≤ (k : ℝ) * delta * (1 + delta) ^ (2 * k) := by positivity
    linarith
  have hgap :
      0 ≤ lambda0 -
        regularizedWeibullResetTheta alpha * (lambda0 * delta) := by
    rw [show lambda0 -
        regularizedWeibullResetTheta alpha * (lambda0 * delta) =
      lambda0 *
        (1 - regularizedWeibullResetTheta alpha * delta) by ring]
    positivity
  have hhazardAbs' : ∀ age, |hazard age| ≤
      lambda0 * (1 + delta) := by
    intro age
    simpa [hazard, mul_add] using hhazardAbs age
  have hhazardBounds' : ∀ age, 0 ≤ age →
      hazard age ∈ Set.Icc lambda0 (lambda0 * (1 + delta)) := by
    intro age hage
    simpa [hazard, mul_add] using hhazardBounds age hage
  have hexact :=
    boundedAgeWasserstein_gluedSlabDensities_decay_on_nonneg
      hslab initialμ initialν hazard hinitialμ hinitialν
      hinitialμNonneg hinitialνNonneg hinitialμNegative hinitialνNegative
      hinitialμMass hinitialνMass hhazard slabsμ slabsν Bμ Bν rho C
      (lambda0 * (1 + delta)) (|alpha - 1| / tau) lambda0
      (lambda0 * (1 + delta)) (lambda0 * delta)
      (regularizedWeibullResetTheta alpha * (lambda0 * delta)) (k + 1)
      (hlambda0.trans_le hrho.1) hbaseμ hstepμ hbaseν hstepν
      (by simpa using hfeedbackBoundμ) (by simpa using hfeedbackBoundν)
      hC hhplus heta hlambda0.le hhplus hgap hhazardAbs'
      hhazardNonneg hhazardBounds' hmetric hexcess
  have hratePos :=
    regularizedWeibullPDERate_pos k lambda0 delta
      (regularizedWeibullResetTheta alpha) hlambda0 hdelta hcriterion
  refine ⟨hratePos, ?_⟩
  have hmargin :=
    regularizedWeibullPDERate_le_exactMargin k lambda0 delta
      (regularizedWeibullResetTheta alpha) rho hk hlambda0 hdelta hrho
      hcriterion
  have hmargin' :
      regularizedWeibullPDERate k lambda0 delta
          (regularizedWeibullResetTheta alpha) ≤
        nonlinearPDEContractionMargin (feedbackPower rho k lambda0)
          lambda0
          (regularizedWeibullResetTheta alpha * (lambda0 * delta))
          (lambda0 * (1 + delta))
          (feedbackPowerLipschitzCoefficient
            rho (lambda0 * (1 + delta)) k)
          (lambda0 * delta) := by
    simpa only [mul_assoc] using hmargin
  let μ0 := ageDensitySliceMeasure (fun a _time => initialμ a) 0
  let ν0 := ageDensitySliceMeasure (fun a _time => initialν a) 0
  letI : IsProbabilityMeasure μ0 :=
    initialAgeDensitySlice_isProbability initialμ hinitialμ
      hinitialμNonneg hinitialμNegative hinitialμMass
  letI : IsProbabilityMeasure ν0 :=
    initialAgeDensitySlice_isProbability initialν hinitialν
      hinitialνNonneg hinitialνNegative hinitialνMass
  have hW0 : 0 ≤ boundedAgeWasserstein (|alpha - 1| / tau) μ0 ν0 :=
    boundedAgeWasserstein_nonneg _ _ _ heta
  intro t ht
  have hExact := hexact t ht
  have hexp :
      Real.exp
          (-nonlinearPDEContractionMargin (feedbackPower rho k lambda0)
            lambda0
            (regularizedWeibullResetTheta alpha * (lambda0 * delta))
            (lambda0 * (1 + delta))
            (feedbackPowerLipschitzCoefficient
              rho (lambda0 * (1 + delta)) k)
            (lambda0 * delta) * t) ≤
        Real.exp
          (-regularizedWeibullPDERate k lambda0 delta
            (regularizedWeibullResetTheta alpha) * t) := by
    apply Real.exp_le_exp.mpr
    have hscaled := mul_le_mul_of_nonneg_right hmargin' ht
    linarith
  calc
    boundedAgeWasserstein (|alpha - 1| / tau)
        (ageDensitySliceMeasure (gluedSlabDensity slabLength slabsμ) t)
        (ageDensitySliceMeasure (gluedSlabDensity slabLength slabsν) t) ≤
      Real.exp
          (-nonlinearPDEContractionMargin (feedbackPower rho k lambda0)
            lambda0
            (regularizedWeibullResetTheta alpha * (lambda0 * delta))
            (lambda0 * (1 + delta))
            (feedbackPowerLipschitzCoefficient
              rho (lambda0 * (1 + delta)) k)
            (lambda0 * delta) * t) *
        boundedAgeWasserstein (|alpha - 1| / tau) μ0 ν0 := by
          simpa [hazard, μ0, ν0] using hExact
    _ ≤ Real.exp
          (-regularizedWeibullPDERate k lambda0 delta
            (regularizedWeibullResetTheta alpha) * t) *
        boundedAgeWasserstein (|alpha - 1| / tau) μ0 ν0 :=
      mul_le_mul_of_nonneg_right hexp hW0
    _ = _ := by rfl

/-- Global characteristic-PDE selection for the balanced two-component
hyperexponential family, with the exact exponent and boxed criterion from
the manuscript. -/
theorem balancedHyperexponential_gluedSlabDensities_decay
    {slabLength : ℝ} (hslab : 0 < slabLength)
    (k : ℕ) (mu Delta : ℝ)
    (hk : 1 ≤ k) (hmu : 0 < mu) (hDelta : 0 < Delta)
    (hcriterion :
      (mu / balancedHyperexponentialRenewalRate mu Delta) ^ k *
          (mu - balancedHyperexponentialTheta * Delta) >
        (mu + Delta / 2) *
          ((k : ℝ) * (mu + Delta / 2) ^ (k - 1) /
            balancedHyperexponentialRenewalRate mu Delta ^ k) *
          (Delta / 2))
    (initialμ initialν : ℝ → ℝ)
    (hinitialμ : Integrable initialμ) (hinitialν : Integrable initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (slabsμ slabsν : ℕ → ℝ → ℝ → ℝ)
    (Bμ Bν C : ℝ)
    (hbaseμ : IsIntegrableFiniteHorizonNonlinearMildSolution hslab.le
      initialμ
        (physicalHazardExtension
          (balancedHyperexponentialHazard mu Delta))
        Bμ (balancedHyperexponentialRenewalRate mu Delta) (k + 1)
        (slabsμ 0))
    (hstepμ : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hslab.le
        (physicalAgeSlice (slabsμ n) slabLength)
        (physicalHazardExtension
          (balancedHyperexponentialHazard mu Delta))
        Bμ (balancedHyperexponentialRenewalRate mu Delta) (k + 1)
        (slabsμ (n + 1)))
    (hbaseν : IsIntegrableFiniteHorizonNonlinearMildSolution hslab.le
      initialν
        (physicalHazardExtension
          (balancedHyperexponentialHazard mu Delta))
        Bν (balancedHyperexponentialRenewalRate mu Delta) (k + 1)
        (slabsν 0))
    (hstepν : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hslab.le
        (physicalAgeSlice (slabsν n) slabLength)
        (physicalHazardExtension
          (balancedHyperexponentialHazard mu Delta))
        Bν (balancedHyperexponentialRenewalRate mu Delta) (k + 1)
        (slabsν (n + 1)))
    (hfeedbackBoundμ :
      (Bμ / balancedHyperexponentialRenewalRate mu Delta) ^ k ≤ C)
    (hfeedbackBoundν :
      (Bν / balancedHyperexponentialRenewalRate mu Delta) ^ k ≤ C)
    (hC : 0 ≤ C) :
    0 < balancedHyperexponentialPDERate k mu Delta ∧
      ∀ t, 0 ≤ t →
        boundedAgeWasserstein (Delta / 2)
          (ageDensitySliceMeasure
            (gluedSlabDensity slabLength slabsμ) t)
          (ageDensitySliceMeasure
            (gluedSlabDensity slabLength slabsν) t) ≤
        Real.exp (-balancedHyperexponentialPDERate k mu Delta * t) *
          boundedAgeWasserstein (Delta / 2)
            (ageDensitySliceMeasure (fun a _time => initialμ a) 0)
            (ageDensitySliceMeasure (fun a _time => initialν a) 0) := by
  let rho := balancedHyperexponentialRenewalRate mu Delta
  let hazard := physicalHazardExtension
    (balancedHyperexponentialHazard mu Delta)
  have hrho : 0 < rho :=
    balancedHyperexponentialRenewalRate_pos mu Delta hmu hDelta.le
  rcases balancedHyperexponential_physicalHazardExtension_data
      mu Delta hmu hDelta with
    ⟨hhazard, hhazardNonneg, hhazardAbs, hhazardBounds, hmetric, hexcess⟩
  have hright :
      0 ≤ (mu + Delta / 2) *
          ((k : ℝ) * (mu + Delta / 2) ^ (k - 1) / rho ^ k) *
          (Delta / 2) := by
    positivity
  have hlhs :
      0 < (mu / rho) ^ k *
        (mu - balancedHyperexponentialTheta * Delta) :=
    hright.trans_lt hcriterion
  have hgap : 0 ≤ mu - balancedHyperexponentialTheta * Delta := by
    have hfactor : 0 < mu - balancedHyperexponentialTheta * Delta := by
      rcases (mul_pos_iff.mp hlhs) with h | h
      · exact h.2
      · exact False.elim
          (not_lt_of_ge (pow_pos (div_pos hmu hrho) k).le h.1)
    exact hfactor.le
  have hexact :=
    boundedAgeWasserstein_gluedSlabDensities_decay_on_nonneg
      hslab initialμ initialν hazard hinitialμ hinitialν
      hinitialμNonneg hinitialνNonneg hinitialμNegative hinitialνNegative
      hinitialμMass hinitialνMass hhazard slabsμ slabsν Bμ Bν rho C
      (mu + Delta / 2) (Delta / 2) mu (mu + Delta / 2) (Delta / 2)
      (balancedHyperexponentialTheta * Delta) (k + 1) hrho
      hbaseμ hstepμ hbaseν hstepν
      (by simpa [rho] using hfeedbackBoundμ)
      (by simpa [rho] using hfeedbackBoundν)
      hC (by positivity) (by positivity) hmu.le (by positivity) hgap
      hhazardAbs hhazardNonneg hhazardBounds hmetric hexcess
  refine
    ⟨balancedHyperexponentialPDERate_pos_of_manuscript_condition
      k mu Delta hk
        (balancedHyperexponentialRenewalRate_pos mu Delta hmu hDelta.le)
        hcriterion, ?_⟩
  intro t ht
  simpa [rho, hazard, balancedHyperexponentialPDERate] using hexact t ht

end

end Renewal.AgePDE
