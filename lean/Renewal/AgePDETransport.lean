import Renewal.AgePDEContraction

/-!
# Couplings for the bounded age transportation cost

This module starts the probability-measure layer of the manuscript's global
age-PDE contraction argument.  Couplings are concrete measures on pairs with
prescribed marginals; no transport or PDE interface is used.
-/

open MeasureTheory Set

namespace Renewal.AgePDE

noncomputable section

/-- A measure on pairs with prescribed first and second marginals. -/
def IsAgeCoupling (μ ν : Measure ℝ) (Γ : Measure (ℝ × ℝ)) : Prop :=
  Measure.map Prod.fst Γ = μ ∧ Measure.map Prod.snd Γ = ν

/-- The bounded transportation cost of a concrete coupling. -/
def ageCouplingCost (η : ℝ) (Γ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ p, boundedAgeCost η p.1 p.2 ∂Γ

/-- A coupling which itself has total mass one. -/
def IsProbabilityAgeCoupling
    (μ ν : Measure ℝ) (Γ : Measure (ℝ × ℝ)) : Prop :=
  IsAgeCoupling μ ν Γ ∧ Γ Set.univ = 1

/-- Feasible values of the bounded transportation objective. -/
def ageCouplingCostSet (η : ℝ) (μ ν : Measure ℝ) : Set ℝ :=
  {x | ∃ Γ : Measure (ℝ × ℝ),
    IsProbabilityAgeCoupling μ ν Γ ∧ x = ageCouplingCost η Γ}

/-- Bounded Wasserstein cost as the infimum over probability couplings. -/
def boundedAgeWasserstein (η : ℝ) (μ ν : Measure ℝ) : ℝ :=
  sInf (ageCouplingCostSet η μ ν)

theorem continuous_boundedAgeCost_pair (η : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ boundedAgeCost η p.1 p.2) := by
  unfold boundedAgeCost
  exact continuous_const.min
    (continuous_const.mul ((continuous_fst.sub continuous_snd).abs))

theorem integrable_boundedAgeCost_pair (η : ℝ) (Γ : Measure (ℝ × ℝ))
    [IsFiniteMeasure Γ] (hη : 0 ≤ η) :
    Integrable (fun p : ℝ × ℝ ↦ boundedAgeCost η p.1 p.2) Γ := by
  apply Integrable.of_bound
    (continuous_boundedAgeCost_pair η).aestronglyMeasurable 1
  exact ae_of_all _ fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (boundedAgeCost_nonneg hη)]
    exact boundedAgeCost_le_one η p.1 p.2

theorem ageCouplingCost_nonneg (η : ℝ) (Γ : Measure (ℝ × ℝ))
    (hη : 0 ≤ η) : 0 ≤ ageCouplingCost η Γ := by
  unfold ageCouplingCost
  exact integral_nonneg_of_ae (ae_of_all _ fun p ↦ boundedAgeCost_nonneg hη)

/-- The independent product measure is always a coupling of two probability
measures, so the feasible coupling set is nonempty. -/
theorem product_isAgeCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsAgeCoupling μ ν (μ.prod ν) := by
  constructor <;> simp

theorem product_isProbabilityAgeCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityAgeCoupling μ ν (μ.prod ν) := by
  exact ⟨product_isAgeCoupling μ ν, by simp⟩

/-- Coupling concentrated on the diagonal. -/
def diagonalAgeCoupling (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (fun a : ℝ ↦ (a, a)) μ

theorem diagonal_isProbabilityAgeCoupling (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    IsProbabilityAgeCoupling μ μ (diagonalAgeCoupling μ) := by
  constructor
  · constructor
    · unfold diagonalAgeCoupling
      rw [Measure.map_map]
      · simpa only [Function.comp_apply] using (Measure.map_id (μ := μ))
      · fun_prop
      · fun_prop
    · unfold diagonalAgeCoupling
      rw [Measure.map_map]
      · simpa only [Function.comp_apply] using (Measure.map_id (μ := μ))
      · fun_prop
      · fun_prop
  · unfold diagonalAgeCoupling
    rw [Measure.map_apply_of_aemeasurable]
    · simp
    · fun_prop
    · exact MeasurableSet.univ

theorem diagonalAgeCoupling_cost_zero (η : ℝ) (μ : Measure ℝ) :
    ageCouplingCost η (diagonalAgeCoupling μ) = 0 := by
  unfold ageCouplingCost diagonalAgeCoupling
  rw [integral_map]
  · simp
  · fun_prop
  · exact (continuous_boundedAgeCost_pair η).aestronglyMeasurable

/-- Swap the coordinates of a coupling. -/
def swapAgeCoupling (Γ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  Measure.map Prod.swap Γ

theorem swap_isProbabilityAgeCoupling
    (μ ν : Measure ℝ) (Γ : Measure (ℝ × ℝ))
    (hΓ : IsProbabilityAgeCoupling μ ν Γ) :
    IsProbabilityAgeCoupling ν μ (swapAgeCoupling Γ) := by
  constructor
  · constructor
    · unfold swapAgeCoupling
      rw [Measure.map_map]
      · simpa only [Function.comp_apply] using hΓ.1.2
      · fun_prop
      · fun_prop
    · unfold swapAgeCoupling
      rw [Measure.map_map]
      · simpa only [Function.comp_apply] using hΓ.1.1
      · fun_prop
      · fun_prop
  · unfold swapAgeCoupling
    rw [Measure.map_apply_of_aemeasurable]
    · exact hΓ.2
    · fun_prop
    · exact MeasurableSet.univ

theorem swapAgeCoupling_cost (η : ℝ) (Γ : Measure (ℝ × ℝ)) :
    ageCouplingCost η (swapAgeCoupling Γ) = ageCouplingCost η Γ := by
  unfold ageCouplingCost swapAgeCoupling
  rw [integral_map]
  · apply integral_congr_ae
    exact ae_of_all _ fun p ↦ boundedAgeCost_comm η p.2 p.1
  · fun_prop
  · exact (continuous_boundedAgeCost_pair η).aestronglyMeasurable

theorem ageCouplingCostSet_nonempty (η : ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (ageCouplingCostSet η μ ν).Nonempty := by
  exact ⟨ageCouplingCost η (μ.prod ν), μ.prod ν,
    product_isProbabilityAgeCoupling μ ν, rfl⟩

theorem ageCouplingCostSet_bddBelow (η : ℝ) (μ ν : Measure ℝ)
    (hη : 0 ≤ η) : BddBelow (ageCouplingCostSet η μ ν) := by
  refine ⟨0, ?_⟩
  intro x hx
  obtain ⟨Γ, hΓ, rfl⟩ := hx
  exact ageCouplingCost_nonneg η Γ hη

theorem boundedAgeWasserstein_nonneg (η : ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hη : 0 ≤ η) :
    0 ≤ boundedAgeWasserstein η μ ν := by
  unfold boundedAgeWasserstein
  exact le_csInf (ageCouplingCostSet_nonempty η μ ν)
    (fun _ hx ↦ by
      obtain ⟨Γ, hΓ, rfl⟩ := hx
      exact ageCouplingCost_nonneg η Γ hη)

theorem boundedAgeWasserstein_le_couplingCost
    (η : ℝ) (μ ν : Measure ℝ) (Γ : Measure (ℝ × ℝ))
    (hη : 0 ≤ η) (hΓ : IsProbabilityAgeCoupling μ ν Γ) :
    boundedAgeWasserstein η μ ν ≤ ageCouplingCost η Γ := by
  unfold boundedAgeWasserstein
  apply csInf_le (ageCouplingCostSet_bddBelow η μ ν hη)
  exact ⟨Γ, hΓ, rfl⟩

@[simp] theorem boundedAgeWasserstein_self (η : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hη : 0 ≤ η) :
    boundedAgeWasserstein η μ μ = 0 := by
  apply le_antisymm
  · have hle := boundedAgeWasserstein_le_couplingCost η μ μ
      (diagonalAgeCoupling μ) hη (diagonal_isProbabilityAgeCoupling μ)
    simpa [diagonalAgeCoupling_cost_zero] using hle
  · exact boundedAgeWasserstein_nonneg η μ μ hη

theorem exists_probabilityAgeCoupling_cost_lt
    (η : ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Γ : Measure (ℝ × ℝ), IsProbabilityAgeCoupling μ ν Γ ∧
      ageCouplingCost η Γ < boundedAgeWasserstein η μ ν + ε := by
  have hlt : boundedAgeWasserstein η μ ν <
      boundedAgeWasserstein η μ ν + ε := lt_add_of_pos_right _ hε
  obtain ⟨x, hx, hxb⟩ := exists_lt_of_csInf_lt
    (ageCouplingCostSet_nonempty η μ ν) hlt
  obtain ⟨Γ, hΓ, rfl⟩ := hx
  exact ⟨Γ, hΓ, hxb⟩

theorem boundedAgeWasserstein_comm (η : ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hη : 0 ≤ η) :
    boundedAgeWasserstein η μ ν = boundedAgeWasserstein η ν μ := by
  have hle : ∀ (α β : Measure ℝ), [IsProbabilityMeasure α] →
      [IsProbabilityMeasure β] →
      boundedAgeWasserstein η β α ≤ boundedAgeWasserstein η α β := by
    intro α β _ _
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨Γ, hΓ, hcost⟩ := exists_probabilityAgeCoupling_cost_lt
      η α β ε hε
    have hswap := swap_isProbabilityAgeCoupling α β Γ hΓ
    calc
      boundedAgeWasserstein η β α ≤
          ageCouplingCost η (swapAgeCoupling Γ) :=
        boundedAgeWasserstein_le_couplingCost η β α _ hη hswap
      _ = ageCouplingCost η Γ := swapAgeCoupling_cost η Γ
      _ ≤ boundedAgeWasserstein η α β + ε := hcost.le
  exact le_antisymm (hle ν μ) (hle μ ν)

/-- The metric Lipschitz hazard difference is integrable under every finite
coupling measure. -/
theorem integrable_coupled_hazard_difference
    (η ell : ℝ) (hazard : ℝ → ℝ) (Γ : Measure (ℝ × ℝ))
    [IsFiniteMeasure Γ] (hη : 0 ≤ η)
    (hhazard : Continuous hazard)
    (hmetric : HazardMetricLipschitz η ell hazard) :
    Integrable (fun p : ℝ × ℝ ↦ hazard p.1 - hazard p.2) Γ := by
  have hcost := (integrable_boundedAgeCost_pair η Γ hη).const_mul ell
  apply hcost.mono'
  · exact ((hhazard.comp continuous_fst).sub
      (hhazard.comp continuous_snd)).aestronglyMeasurable
  · exact ae_of_all _ fun p ↦ by
      exact hmetric p.1 p.2

/-- Coupling-level mean-hazard estimate.  Once the marginals are identified,
the left side is exactly the difference of their mean hazards. -/
theorem abs_integral_coupled_hazard_difference_le
    (η ell : ℝ) (hazard : ℝ → ℝ) (Γ : Measure (ℝ × ℝ))
    [IsFiniteMeasure Γ] (hη : 0 ≤ η)
    (hhazard : Continuous hazard)
    (hmetric : HazardMetricLipschitz η ell hazard) :
    |∫ p, (hazard p.1 - hazard p.2) ∂Γ| ≤ ell * ageCouplingCost η Γ := by
  have hdiff := integrable_coupled_hazard_difference η ell hazard Γ hη
    hhazard hmetric
  have hcost := (integrable_boundedAgeCost_pair η Γ hη).const_mul ell
  calc
    |∫ p, (hazard p.1 - hazard p.2) ∂Γ| ≤
        ∫ p, |hazard p.1 - hazard p.2| ∂Γ := abs_integral_le_integral_abs
    _ ≤ ∫ p, ell * boundedAgeCost η p.1 p.2 ∂Γ := by
      apply integral_mono_ae hdiff.abs hcost
      exact ae_of_all _ fun p ↦ hmetric p.1 p.2
    _ = ell * ageCouplingCost η Γ := by
      rw [integral_const_mul]
      rfl

/-- A coupling identifies the integral of the coordinatewise hazard
difference with the difference of the two marginal hazard means. -/
theorem integral_coupled_hazard_difference_eq_marginals
    (hazard : ℝ → ℝ) (μ ν : Measure ℝ) (Γ : Measure (ℝ × ℝ))
    [IsFiniteMeasure Γ] (hhazard : Continuous hazard) (H : ℝ)
    (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hΓ : IsAgeCoupling μ ν Γ) :
    (∫ p, (hazard p.1 - hazard p.2) ∂Γ) =
      (∫ a, hazard a ∂μ) - ∫ b, hazard b ∂ν := by
  have hfst : Integrable (fun p : ℝ × ℝ ↦ hazard p.1) Γ := by
    apply Integrable.of_bound (hhazard.comp continuous_fst).aestronglyMeasurable H
    exact ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hhazardBound p.1
  have hsnd : Integrable (fun p : ℝ × ℝ ↦ hazard p.2) Γ := by
    apply Integrable.of_bound (hhazard.comp continuous_snd).aestronglyMeasurable H
    exact ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hhazardBound p.2
  have hmapfst :
      (∫ a, hazard a ∂Measure.map (fun p : ℝ × ℝ ↦ p.1) Γ) =
        ∫ p, hazard p.1 ∂Γ :=
    integral_map (μ := Γ) (φ := fun p : ℝ × ℝ ↦ p.1)
      measurable_fst.aemeasurable hhazard.aestronglyMeasurable
  have hmapsnd :
      (∫ a, hazard a ∂Measure.map (fun p : ℝ × ℝ ↦ p.2) Γ) =
        ∫ p, hazard p.2 ∂Γ :=
    integral_map (μ := Γ) (φ := fun p : ℝ × ℝ ↦ p.2)
      measurable_snd.aemeasurable hhazard.aestronglyMeasurable
  rw [integral_sub hfst hsnd]
  rw [← hmapfst, ← hmapsnd, hΓ.1, hΓ.2]

/-- Marginal mean-hazard difference controlled by the cost of any concrete
coupling. -/
theorem abs_marginal_hazard_integral_sub_le_couplingCost
    (η ell : ℝ) (hazard : ℝ → ℝ) (μ ν : Measure ℝ)
    (Γ : Measure (ℝ × ℝ)) [IsFiniteMeasure Γ]
    (hη : 0 ≤ η) (hhazard : Continuous hazard)
    (H : ℝ) (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hΓ : IsAgeCoupling μ ν Γ) :
    |(∫ a, hazard a ∂μ) - ∫ b, hazard b ∂ν| ≤
      ell * ageCouplingCost η Γ := by
  rw [← integral_coupled_hazard_difference_eq_marginals hazard μ ν Γ
    hhazard H hhazardBound hΓ]
  exact abs_integral_coupled_hazard_difference_le η ell hazard Γ hη
    hhazard hmetric

/-- The manuscript's Wasserstein control of the nonlinear mean hazard.  This
passes from the concrete-coupling inequality to the infimum without assuming
that an optimal coupling is attained. -/
theorem abs_marginal_hazard_integral_sub_le_boundedAgeWasserstein
    (η ell : ℝ) (hazard : ℝ → ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hη : 0 ≤ η) (hell : 0 ≤ ell) (hhazard : Continuous hazard)
    (H : ℝ) (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hmetric : HazardMetricLipschitz η ell hazard) :
    |(∫ a, hazard a ∂μ) - ∫ b, hazard b ∂ν| ≤
      ell * boundedAgeWasserstein η μ ν := by
  rw [le_iff_forall_pos_lt_add]
  intro ε hε
  by_cases hellzero : ell = 0
  · have hprod := abs_marginal_hazard_integral_sub_le_couplingCost
      η ell hazard μ ν (μ.prod ν) hη hhazard H hhazardBound hmetric
      (product_isProbabilityAgeCoupling μ ν).1
    rw [hellzero, zero_mul] at hprod ⊢
    exact hprod.trans_lt (by simpa using hε)
  · have hellpos : 0 < ell := lt_of_le_of_ne hell (Ne.symm hellzero)
    obtain ⟨Γ, hΓ, hcost⟩ := exists_probabilityAgeCoupling_cost_lt
      η μ ν (ε / ell) (div_pos hε hellpos)
    letI : IsFiniteMeasure Γ := ⟨by rw [hΓ.2]; simp⟩
    have hcoupling := abs_marginal_hazard_integral_sub_le_couplingCost
      η ell hazard μ ν Γ hη hhazard H hhazardBound hmetric hΓ.1
    calc
      |(∫ a, hazard a ∂μ) - ∫ b, hazard b ∂ν| ≤
          ell * ageCouplingCost η Γ := hcoupling
      _ < ell * (boundedAgeWasserstein η μ ν + ε / ell) :=
        mul_lt_mul_of_pos_left hcost hellpos
      _ = ell * boundedAgeWasserstein η μ ν + ε := by
        field_simp

/-- The nonlinear feedback multipliers inherit the Wasserstein estimate for
the two hazard means.  This closes the mean-field mismatch estimate used in
the global coupling generator. -/
theorem abs_feedbackPower_hazardIntegral_sub_le_boundedAgeWasserstein
    (η ell rho hplus : ℝ) (k : ℕ) (hazard : ℝ → ℝ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hη : 0 ≤ η) (hell : 0 ≤ ell) (hrho : 0 < rho)
    (hhazard : Continuous hazard) (H : ℝ)
    (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hμmean : (∫ a, hazard a ∂μ) ∈ Set.Icc (0 : ℝ) hplus)
    (hνmean : (∫ a, hazard a ∂ν) ∈ Set.Icc (0 : ℝ) hplus) :
    |feedbackPower rho k (∫ a, hazard a ∂μ) -
        feedbackPower rho k (∫ a, hazard a ∂ν)| ≤
      feedbackPowerLipschitzCoefficient rho hplus k * ell *
        boundedAgeWasserstein η μ ν := by
  have hpower := feedbackPower_lipschitz rho hplus
    (∫ a, hazard a ∂μ) (∫ a, hazard a ∂ν) k hrho hμmean hνmean
  have hmean := abs_marginal_hazard_integral_sub_le_boundedAgeWasserstein
    η ell hazard μ ν hη hell hhazard H hhazardBound hmetric
  have hhplus : 0 ≤ hplus := hμmean.1.trans hμmean.2
  have hcoef : 0 ≤ feedbackPowerLipschitzCoefficient rho hplus k := by
    unfold feedbackPowerLipschitzCoefficient
    positivity
  calc
    |feedbackPower rho k (∫ a, hazard a ∂μ) -
        feedbackPower rho k (∫ a, hazard a ∂ν)| ≤
      feedbackPowerLipschitzCoefficient rho hplus k *
        |(∫ a, hazard a ∂μ) - ∫ a, hazard a ∂ν| := hpower
    _ ≤ feedbackPowerLipschitzCoefficient rho hplus k *
        (ell * boundedAgeWasserstein η μ ν) :=
      mul_le_mul_of_nonneg_left hmean hcoef
    _ = feedbackPowerLipschitzCoefficient rho hplus k * ell *
        boundedAgeWasserstein η μ ν := by ring

/-- Uniform lower and upper bounds for both nonlinear multipliers, obtained
directly from common bounds on their hazard means. -/
theorem feedbackPower_pair_bounds
    (rho hminus hplus : ℝ) (k : ℕ) (hrho : 0 < rho)
    (hhminus : 0 ≤ hminus) (M N : ℝ)
    (hM : M ∈ Set.Icc hminus hplus) (hN : N ∈ Set.Icc hminus hplus) :
    feedbackPower rho k hminus ≤
        min (feedbackPower rho k M) (feedbackPower rho k N) ∧
      max (feedbackPower rho k M) (feedbackPower rho k N) ≤
        feedbackPower rho k hplus := by
  have hMb := feedbackPower_bounds rho hminus hplus M k hrho hhminus hM
  have hNb := feedbackPower_bounds rho hminus hplus N k hrho hhminus hN
  exact ⟨le_min hMb.1 hNb.1, max_le hMb.2 hNb.2⟩

end

end Renewal.AgePDE
