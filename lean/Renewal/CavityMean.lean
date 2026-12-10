import Mathlib.Probability.Independence.Integration

/-! # Cavity-mean arithmetic
Algebraic cavity-mean identities and deterministic effective-degree bounds. -/

namespace Renewal

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The mean identities in the manuscript's single-defect cavity assumption,
with a uniform error allowed on every nontriggering block. -/
def SingleDefectCavityControl
    {Ω Block : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) (product : Block → Ω → ℝ) (trigger : Block)
    (barR R0 epsilon : ℝ) : Prop :=
  ∫ ω, product trigger ω ∂mu = R0 ∧
    ∀ s, s ≠ trigger →
      |∫ ω, product s ω ∂mu - barR| ≤ barR * epsilon

/-- Exact disjoint-block specialization. Stationarity makes every
nontriggering block's mean defect exactly zero. Independence of the members of
the triggering block factorizes its partner-product mean. -/
theorem exact_disjoint_block_specialization
    {Ω Block Member : Type*} [MeasurableSpace Ω]
    [Fintype Block] [Fintype Member]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (product : Block → Ω → ℝ) (trigger : Block) (barR : ℝ)
    (memberValue : Member → Ω → ℝ)
    (_hBlocks : iIndepFun product mu)
    (hStationary : ∀ s, s ≠ trigger → ∫ ω, product s ω ∂mu = barR)
    (hTriggerProduct : product trigger =ᵐ[mu]
      fun ω ↦ ∏ j, memberValue j ω)
    (hMembers : iIndepFun memberValue mu)
    (hMemberMeas : ∀ j, AEStronglyMeasurable (memberValue j) mu) :
    SingleDefectCavityControl mu product trigger barR
        (∫ ω, product trigger ω ∂mu) 0 ∧
      (∫ ω, product trigger ω ∂mu) =
        ∏ j, ∫ ω, memberValue j ω ∂mu := by
  constructor
  · refine ⟨rfl, ?_⟩
    intro s hs
    rw [hStationary s hs, sub_self, abs_zero, mul_zero]
  · calc
      (∫ ω, product trigger ω ∂mu) =
          ∫ ω, ∏ j, memberValue j ω ∂mu := integral_congr_ae hTriggerProduct
      _ = ∏ j, ∫ ω, memberValue j ω ∂mu :=
        hMembers.integral_fun_prod_eq_prod_integral hMemberMeas

/-- Algebraic form of the corrected cavity mean. -/
noncomputable def cavityMean (d : ℕ) (barR R0 δ : ℝ) : ℝ :=
  1 + (R0 - barR) / ((d : ℝ) * barR) + δ

@[simp] theorem cavityMean_sub_one (d : ℕ) (barR R0 δ : ℝ) :
    cavityMean d barR R0 δ - 1 =
      (R0 - barR) / ((d : ℝ) * barR) + δ := by
  simp only [cavityMean]
  ring

/-- Corrected cavity-mean formula, separated from its probabilistic input. -/
theorem corrected_cavity_mean_formula
    (d : ℕ) (barR R0 δ meanZ : ℝ)
    (hmean : meanZ = cavityMean d barR R0 δ) :
    meanZ - 1 = (R0 - barR) / ((d : ℝ) * barR) + δ := by
  rw [hmean]
  exact cavityMean_sub_one d barR R0 δ

/-- Quantitative cavity-mean bound. -/
theorem corrected_cavity_mean_bound
    (d : ℕ) (barR R0 δ B0 B1 deff : ℝ)
    (hd : 0 < (d : ℝ)) (hR : 0 < barR) (hdeff : 0 < deff)
    (hB0 : 0 ≤ B0) (_hB1 : 0 ≤ B1)
    (hR0 : |R0 - barR| ≤ B0 * barR)
    (hδ : |δ| ≤ B1 / deff)
    (hD : deff ≤ d) :
    |(R0 - barR) / ((d : ℝ) * barR) + δ| ≤ (B0 + B1) / deff := by
  have hden : 0 < (d : ℝ) * barR := mul_pos hd hR
  calc
    |(R0 - barR) / ((d : ℝ) * barR) + δ|
        ≤ |(R0 - barR) / ((d : ℝ) * barR)| + |δ| := abs_add_le _ _
    _ = |R0 - barR| / ((d : ℝ) * barR) + |δ| := by
          rw [abs_div, abs_of_pos hden]
    _ ≤ (B0 * barR) / ((d : ℝ) * barR) + B1 / deff :=
          add_le_add (div_le_div_of_nonneg_right hR0 (le_of_lt hden)) hδ
    _ = B0 / (d : ℝ) + B1 / deff := by
          have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd
          have hR0' : barR ≠ 0 := ne_of_gt hR
          field_simp [hd0, hR0']
    _ ≤ B0 / deff + B1 / deff := by
          simpa [add_comm] using
            (add_le_add_right (div_le_div_of_nonneg_left hB0 hdeff hD) (B1 / deff))
    _ = (B0 + B1) / deff := by ring

/-- Integrated mean defect from a uniform pointwise mean bound. -/
theorem integrated_cavity_mean_bound
    (A deff H μ : ℝ) (_hdeff : 0 < deff)
    (hμ : |μ| ≤ (A / deff) * H) :
    |μ| ≤ A * H / deff := by
  calc
    |μ| ≤ (A / deff) * H := hμ
    _ = A * H / deff := by ring

end Renewal
