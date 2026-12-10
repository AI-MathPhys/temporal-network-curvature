import Renewal.CavityMean
import Renewal.Fidelity

/-!
# Canonical disjoint-block fidelity

This module joins the exact independent-block cavity specialization to the
uniform survival-fidelity theorem.
-/

namespace Renewal

open MeasureTheory ProbabilityTheory

/-- Canonical locally independent incident blocks: independence gives the
zero nontriggering defect, the relaxation estimate gives the `B₀/d` mean
bound, and the uniform fidelity theorem gives the global `d⁻¹` KS rate. -/
theorem canonical_disjoint_block_fidelity
    {Ω Block Member : Type*} [MeasurableSpace Ω]
    [Fintype Block] [Fintype Member]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (product : ℝ → Block → Ω → ℝ) (trigger : Block) (barR : ℝ)
    (memberValue : ℝ → Member → Ω → ℝ)
    (B₀ M : ℝ) (d : ℕ)
    (H mean effective target : ℝ → ℝ) (Y : ℝ → Ω → ℝ)
    (hd : 0 < d) (hbarR : 0 < barR) (hB₀ : 0 ≤ B₀) (hM : 0 < M)
    (hD : fidelityThreshold B₀ ≤ (d : ℝ))
    (hBlocks : ∀ t, iIndepFun (product t) mu)
    (hStationary : ∀ t s, s ≠ trigger → ∫ ω, product t s ω ∂mu = barR)
    (hTriggerProduct : ∀ t, product t trigger =ᵐ[mu]
      fun ω ↦ ∏ j, memberValue t j ω)
    (hMembers : ∀ t, iIndepFun (memberValue t) mu)
    (hMemberMeas : ∀ t j, AEStronglyMeasurable (memberValue t j) mu)
    (hRelax : ∀ t, 0 ≤ t →
      |(∫ ω, product t trigger ω ∂mu) - barR| ≤ B₀ * barR)
    (hH : ∀ t, 0 ≤ t → 0 ≤ H t)
    (hMeanFormula : ∀ t, 0 ≤ t → mean t =
      (((∫ ω, product t trigger ω ∂mu) - barR) /
        ((d : ℝ) * barR)) * H t)
    (hY : ∀ t, 0 ≤ t → Measurable (Y t))
    (hCentered : ∀ t, 0 ≤ t →
      ∫ ω, Y t ω - mean t ∂mu = 0)
    (hSubgaussian : ∀ t, 0 ≤ t →
      HasSubgaussianMGF (fun ω ↦ Y t ω - mean t)
        ⟨4 * M ^ 2 * (H t) ^ 2 / (d : ℝ), by positivity⟩ mu)
    (hKilling : ∀ t, 0 ≤ t → ∀ᵐ ω ∂mu, 0 ≤ H t + Y t ω)
    (hFeynmanKac : ∀ t, 0 ≤ t → effective t = Real.exp (-H t) *
      ∫ ω, Real.exp (-Y t ω) ∂mu)
    (hKilled : ∀ t, 0 ≤ t → effective t =
      ∫ ω, Real.exp (-(H t + Y t ω)) ∂mu)
    (hTarget : ∀ t, 0 ≤ t → target t = Real.exp (-H t)) :
    (∀ t, SingleDefectCavityControl mu (product t) trigger barR
        (∫ ω, product t trigger ω ∂mu) 0 ∧
      (∫ ω, product t trigger ω ∂mu) =
        ∏ j, ∫ ω, memberValue t j ω ∂mu) ∧
      survivalKSDistance effective target ≤ fidelityConstant B₀ M / d := by
  have hcontrols : ∀ t, SingleDefectCavityControl mu (product t) trigger barR
        (∫ ω, product t trigger ω ∂mu) 0 ∧
      (∫ ω, product t trigger ω ∂mu) =
        ∏ j, ∫ ω, memberValue t j ω ∂mu := by
    intro t
    exact exact_disjoint_block_specialization mu (product t) trigger barR
      (memberValue t) (hBlocks t) (hStationary t) (hTriggerProduct t)
      (hMembers t) (hMemberMeas t)
  refine ⟨hcontrols, ?_⟩
  apply uniform_survival_fidelity mu B₀ M (d : ℝ) H mean effective target Y
    hB₀ hM hD hH hY
  · intro t ht
    rw [hMeanFormula t ht, abs_mul, abs_div]
    have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
    have hden : 0 < (d : ℝ) * barR := mul_pos hdreal hbarR
    rw [abs_of_pos hden, abs_of_nonneg (hH t ht)]
    calc
      |(∫ ω, product t trigger ω ∂mu) - barR| /
            ((d : ℝ) * barR) * H t ≤
          (B₀ * barR) / ((d : ℝ) * barR) * H t := by
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (hRelax t ht) hden.le) (hH t ht)
      _ = (B₀ / (d : ℝ)) * H t := by field_simp
  · exact hCentered
  · exact hSubgaussian
  · exact hKilling
  · exact hFeynmanKac
  · exact hKilled
  · exact hTarget

end Renewal
