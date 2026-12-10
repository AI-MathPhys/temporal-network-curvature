import Mathlib
import Renewal.Foundations
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! # Endpoint and arrest algebra
Endpoint-exponent equivalences and elementary positivity steps used in freezing arguments. -/

namespace Renewal

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-- Algebraic equivalence behind the two-endpoint criterion. -/
theorem two_endpoint_criterion_iff
    (m q0 qInf : ℝ) (hm : 0 < m) :
    (m * q0 < 1 ∧ 1 < m * qInf) ↔
      (q0 < 1 / m ∧ 1 / m < qInf) := by
  constructor
  · rintro ⟨h0, hInf⟩
    constructor
    · apply (lt_div_iff₀ hm).2
      simpa [mul_comm] using h0
    · apply (div_lt_iff₀ hm).2
      simpa [mul_comm] using hInf
  · rintro ⟨h0, hInf⟩
    constructor
    · have h := (lt_div_iff₀ hm).1 h0
      simpa [mul_comm] using h
    · have h := (div_lt_iff₀ hm).1 hInf
      simpa [mul_comm] using h

/-- A single exponent cannot lie strictly on both sides of the same threshold. -/
theorem pure_power_cannot_satisfy_both (q threshold : ℝ) :
    ¬ (q < threshold ∧ threshold < q) := by
  rintro ⟨h₁, h₂⟩
  exact lt_asymm h₁ h₂

/-- Endpoint-exponent form of the pure and regularized Weibull freezing
corollary. A pure Weibull has the same exponent at both endpoints and hence
cannot straddle `1 / m`. A hazard bounded near zero has exponent zero there,
and its tail exponent `1 - α` straddles `1 / m` exactly when
`α < 1 - 1 / m`. -/
theorem weibull_freezing_criterion (m : ℕ) (α : ℝ) (hm : 2 ≤ m) :
    (¬ ((1 - α) < (1 / (m : ℝ)) ∧ (1 / (m : ℝ)) < (1 - α))) ∧
    ((0 < (1 / (m : ℝ)) ∧ (1 / (m : ℝ)) < (1 - α)) ↔
      α < 1 - (1 / (m : ℝ))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  constructor
  · exact pure_power_cannot_satisfy_both (1 - α) (1 / (m : ℝ))
  · constructor
    · intro h
      linarith
    · intro h
      constructor
      · positivity
      · linarith

/-- The exact no-event probability is positive precisely when the integrated
no-event rate is finite; this is the algebraic final step after the stochastic
integrated-intensity theorem. -/
theorem exp_neg_pos (I : ℝ) : 0 < Real.exp (-I) := Real.exp_pos _

/-- Reachability plus a positive arrest probability gives a positive product. -/
theorem reachable_arrest_positive
    (pReach pArrest : ℝ) (hReach : 0 < pReach) (hArrest : 0 < pArrest) :
    0 < pReach * pArrest := mul_pos hReach hArrest

/-- Exact power-integrability statement at the reset endpoint. -/
theorem power_integrable_near_zero_iff (q : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (-q : ℝ)) (Set.Ioo 0 1) ↔ q < 1 := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- Exact power-integrability statement at the old-age endpoint. -/
theorem power_integrable_at_infinity_iff (q : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (-q : ℝ)) (Set.Ioi 1) ↔ 1 < q := by
  rw [integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- Analytic content of the heterogeneous two-endpoint criterion for the
power comparison functions.  A general asymptotic-equivalence version also
requires local integrability away from zero and infinity; endpoint asymptotics
alone cannot rule out an interior singularity. -/
theorem two_endpoint_power_integrability_iff (q0 qInf : ℝ) :
    (IntegrableOn (fun t : ℝ => t ^ (-q0 : ℝ)) (Set.Ioo 0 1) ∧
      IntegrableOn (fun t : ℝ => t ^ (-qInf : ℝ)) (Set.Ioi 1)) ↔
    q0 < 1 ∧ 1 < qInf := by
  rw [power_integrable_near_zero_iff, power_integrable_at_infinity_iff]

/-- Deterministic total rate along a no-event trajectory of a finite
hypergraph. -/
noncomputable def totalNoEventRate {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (t : ℝ) : ℝ :=
  ∑ σ ∈ H, C σ * ∏ j ∈ σ, hazard j (age j + t)

/-- Integrated total rate along the deterministic no-event trajectory. -/
noncomputable def integratedTotalNoEventRate {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), totalNoEventRate H C hazard age t

/-- A unit exponential threshold exceeds a nonnegative integrated intensity
with probability `exp (-I)`.  This is the time-change construction of the
no-future-event probability. -/
theorem exponential_clock_no_event_probability (I : ℝ) (hI : 0 ≤ I) :
    (expMeasure 1).real (Set.Ioi I) = Real.exp (-I) := by
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hCDF := cdf_expMeasure_eq (r := (1 : ℝ)) zero_lt_one I
  rw [cdf_eq_real] at hCDF
  simp [hI] at hCDF
  have hCompl := measureReal_compl (μ := expMeasure 1) (measurableSet_Iic :
    MeasurableSet (Set.Iic I))
  rw [Set.compl_Iic] at hCompl
  simp at hCompl
  linarith

/-- Exact whole-system arrest probability in the exponential time-change
construction. -/
theorem whole_system_no_event_probability
    {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ)
    (hI : 0 ≤ integratedTotalNoEventRate H C hazard age) :
    (expMeasure 1).real
        (Set.Ioi (integratedTotalNoEventRate H C hazard age)) =
      Real.exp (-integratedTotalNoEventRate H C hazard age) :=
  exponential_clock_no_event_probability _ hI

theorem whole_system_arrest_probability_pos
    {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ)
    (hI : 0 ≤ integratedTotalNoEventRate H C hazard age) :
    0 < (expMeasure 1).real
      (Set.Ioi (integratedTotalNoEventRate H C hazard age)) := by
  rw [whole_system_no_event_probability H C hazard age hI]
  exact Real.exp_pos _

/-- Extended-real no-event probability.  Unlike a real-valued integral, this
definition includes infinite cumulative intensity, for which the survival
probability is exactly zero. -/
noncomputable def extendedNoEventProbability (I : ℝ≥0∞) : ℝ≥0∞ :=
  EReal.exp (-((I : ℝ≥0∞) : EReal))

@[simp] theorem extendedNoEventProbability_top :
    extendedNoEventProbability ⊤ = 0 := by
  simp [extendedNoEventProbability]

theorem extendedNoEventProbability_coe (I : ℝ≥0) :
    extendedNoEventProbability (I : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-(I : ℝ))) := by
  unfold extendedNoEventProbability
  have hcoe : (((I : ℝ≥0∞) : EReal)) = ((I : ℝ) : EReal) := by
    exact EReal.coe_nnreal_eq_coe_real I
  rw [hcoe, ← EReal.coe_neg, EReal.exp_coe]

theorem extended_no_event_probability_eq_zero_iff (I : ℝ≥0∞) :
    extendedNoEventProbability I = 0 ↔ I = ⊤ := by
  rw [extendedNoEventProbability, EReal.exp_neg]
  simp

/-- Extended-intensity form of the exact whole-system arrest formula.  It
agrees with the exponential-clock probability for every finite cumulative
intensity and assigns probability zero to infinite intensity. -/
theorem whole_system_no_event_probability_extended (I : ℝ≥0∞) :
    (I = ⊤ → extendedNoEventProbability I = 0) ∧
    (∀ r : ℝ≥0, I = r →
      extendedNoEventProbability I = ENNReal.ofReal (Real.exp (-(r : ℝ)))) := by
  constructor
  · intro h
    simp [h]
  · intro r h
    subst I
    exact extendedNoEventProbability_coe r

end Renewal
