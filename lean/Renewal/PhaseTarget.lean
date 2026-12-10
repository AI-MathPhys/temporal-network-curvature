import Renewal.Memory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Phasewise target preservation

The phase calculation is independent of the construction of the phases.
Once every phase has the balancing partner mean, its multiplier is one, its
conditional survival is the target survival, its conditional mean is common,
and the hidden-phase covariance vanishes.
-/

open scoped BigOperators
open MeasureTheory Set

namespace Renewal
namespace PhaseTarget

noncomputable section

variable {Phase : Type*} [MeasurableSpace Phase]

/-- Multiplicative focal-hazard factor selected by a phase. -/
noncomputable def phaseFactor
    (partnerMean : Phase → ℝ) (targetPartnerMean : ℝ) (ξ : Phase) : ℝ :=
  partnerMean ξ / targetPartnerMean

/-- Conditional focal survival selected by a phase. -/
noncomputable def phaseSurvival
    (survival : ℝ → ℝ) (partnerMean : Phase → ℝ)
    (targetPartnerMean : ℝ) (ξ : Phase) (t : ℝ) : ℝ :=
  Real.rpow (survival t) (phaseFactor partnerMean targetPartnerMean ξ)

/-- Conditional interval mean selected by a phase. -/
noncomputable def phaseMean
    (survival : ℝ → ℝ) (partnerMean : Phase → ℝ)
    (targetPartnerMean : ℝ) (ξ : Phase) : ℝ :=
  ∫ t in Ici (0 : ℝ),
    phaseSurvival survival partnerMean targetPartnerMean ξ t

omit [MeasurableSpace Phase] in
theorem phaseFactor_eq_one
    (partnerMean : Phase → ℝ) (targetPartnerMean : ℝ)
    (htarget : targetPartnerMean ≠ 0)
    (hbalanced : ∀ ξ, partnerMean ξ = targetPartnerMean) :
    ∀ ξ, phaseFactor partnerMean targetPartnerMean ξ = 1 := by
  intro ξ
  simp [phaseFactor, hbalanced ξ, htarget]

omit [MeasurableSpace Phase] in
theorem phaseSurvival_eq_target
    (survival : ℝ → ℝ) (partnerMean : Phase → ℝ)
    (targetPartnerMean : ℝ)
    (htarget : targetPartnerMean ≠ 0)
    (hbalanced : ∀ ξ, partnerMean ξ = targetPartnerMean) :
    ∀ ξ t, phaseSurvival survival partnerMean targetPartnerMean ξ t =
      survival t := by
  intro ξ t
  rw [phaseSurvival, phaseFactor_eq_one partnerMean targetPartnerMean
    htarget hbalanced ξ]
  exact Real.rpow_one _

omit [MeasurableSpace Phase] in
theorem phaseMean_eq_targetMean
    (survival : ℝ → ℝ) (partnerMean : Phase → ℝ)
    (targetPartnerMean : ℝ)
    (htarget : targetPartnerMean ≠ 0)
    (hbalanced : ∀ ξ, partnerMean ξ = targetPartnerMean) :
    ∀ ξ, phaseMean survival partnerMean targetPartnerMean ξ =
      ∫ t in Ici (0 : ℝ), survival t := by
  intro ξ
  unfold phaseMean
  congr 1
  funext t
  exact phaseSurvival_eq_target survival partnerMean targetPartnerMean
    htarget hbalanced ξ t

omit [MeasurableSpace Phase] in
theorem hiddenPhaseCovariance_const
    [Fintype Phase] (p : Phase → ℝ) (c : ℝ) (hp : ∑ ξ, p ξ = 1) :
    hiddenPhaseCovariance p (fun _ => c) = 0 := by
  unfold hiddenPhaseCovariance weightedMean
  have hfirst : (∑ x, p x * c) = c := by
    calc
      _ = c * ∑ x, p x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = c := by rw [hp, mul_one]
  have hsecond : (∑ x, p x * c ^ 2) = c ^ 2 := by
    calc
      _ = c ^ 2 * ∑ x, p x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = c ^ 2 := by rw [hp, mul_one]
  rw [hfirst, hsecond, sub_self]

omit [MeasurableSpace Phase] in
/-- Exact target preservation within every finite phase family.  This proves
all algebraic clauses of the manuscript corollary: factor one, conditional
target survival, phase-independent interval mean, and zero collective
hidden-phase covariance. -/
theorem exact_target_preservation_within_every_phase
    [Fintype Phase] (p : Phase → ℝ) (survival : ℝ → ℝ)
    (partnerMean : Phase → ℝ) (targetPartnerMean : ℝ)
    (htarget : targetPartnerMean ≠ 0)
    (hp : ∑ ξ, p ξ = 1)
    (hbalanced : ∀ ξ, partnerMean ξ = targetPartnerMean) :
    (∀ ξ, phaseFactor partnerMean targetPartnerMean ξ = 1) ∧
      (∀ ξ t, phaseSurvival survival partnerMean targetPartnerMean ξ t =
        survival t) ∧
      (∀ ξ, phaseMean survival partnerMean targetPartnerMean ξ =
        ∫ t in Ici (0 : ℝ), survival t) ∧
      hiddenPhaseCovariance p
        (phaseMean survival partnerMean targetPartnerMean) = 0 := by
  refine ⟨phaseFactor_eq_one partnerMean targetPartnerMean htarget hbalanced,
    phaseSurvival_eq_target survival partnerMean targetPartnerMean htarget
      hbalanced,
    phaseMean_eq_targetMean survival partnerMean targetPartnerMean htarget
      hbalanced, ?_⟩
  have hmean := phaseMean_eq_targetMean survival partnerMean targetPartnerMean
    htarget hbalanced
  rw [show phaseMean survival partnerMean targetPartnerMean =
      fun _ => ∫ t in Ici (0 : ℝ), survival t from funext hmean]
  exact hiddenPhaseCovariance_const p
    (∫ t in Ici (0 : ℝ), survival t) hp

/-- Covariance of two conditionally independent observations whose common
conditional mean is indexed by a general measurable phase. -/
noncomputable def measurePhaseCovariance
    (μ : Measure Phase) (mean : Phase → ℝ) : ℝ :=
  (∫ ξ, mean ξ ^ 2 ∂μ) - (∫ ξ, mean ξ ∂μ) ^ 2

theorem measurePhaseCovariance_eq_zero_of_ae_eq_const
    (μ : Measure Phase) [IsProbabilityMeasure μ]
    (mean : Phase → ℝ) (c : ℝ)
    (hmean : mean =ᵐ[μ] fun _ => c) :
    measurePhaseCovariance μ mean = 0 := by
  unfold measurePhaseCovariance
  have hsq : (fun ξ => mean ξ ^ 2) =ᵐ[μ] fun _ => c ^ 2 :=
    hmean.fun_comp fun x => x ^ 2
  rw [integral_congr_ae hmean, integral_congr_ae hsq]
  simp

/-- General measurable-phase form of exact target preservation. -/
theorem exact_target_preservation_within_every_measurable_phase
    (μ : Measure Phase) [IsProbabilityMeasure μ]
    (survival : ℝ → ℝ) (partnerMean : Phase → ℝ)
    (targetPartnerMean : ℝ) (htarget : targetPartnerMean ≠ 0)
    (hbalanced : partnerMean =ᵐ[μ] fun _ => targetPartnerMean) :
    (phaseFactor partnerMean targetPartnerMean =ᵐ[μ] fun _ => 1) ∧
      (∀ t, (fun ξ =>
          phaseSurvival survival partnerMean targetPartnerMean ξ t) =ᵐ[μ]
        fun _ => survival t) ∧
      (phaseMean survival partnerMean targetPartnerMean =ᵐ[μ]
        fun _ => ∫ t in Ici (0 : ℝ), survival t) ∧
      measurePhaseCovariance μ
        (phaseMean survival partnerMean targetPartnerMean) = 0 := by
  have hfactor :
      phaseFactor partnerMean targetPartnerMean =ᵐ[μ] fun _ => 1 := by
    filter_upwards [hbalanced] with ξ hξ
    simp [phaseFactor, hξ, htarget]
  have hsurvival (t : ℝ) :
      (fun ξ => phaseSurvival survival partnerMean targetPartnerMean ξ t) =ᵐ[μ]
        fun _ => survival t := by
    filter_upwards [hfactor] with ξ hξ
    simp [phaseSurvival, hξ]
  have hmean :
      phaseMean survival partnerMean targetPartnerMean =ᵐ[μ]
        fun _ => ∫ t in Ici (0 : ℝ), survival t := by
    filter_upwards [hbalanced] with ξ hξ
    unfold phaseMean
    apply integral_congr_ae
    filter_upwards with t
    simp [phaseSurvival, phaseFactor, hξ, htarget]
  refine ⟨hfactor, hsurvival, hmean, ?_⟩
  exact measurePhaseCovariance_eq_zero_of_ae_eq_const μ
    (phaseMean survival partnerMean targetPartnerMean)
    (∫ t in Ici (0 : ℝ), survival t) hmean

end

end PhaseTarget
end Renewal
