import Renewal.AgePDEGlobalContraction

/-!
# Contraction estimates on the physical age half-line

Age densities and their common/excess couplings are concentrated on
nonnegative ages.  The original law-level contraction lemma used convenient
global hypotheses on all of `ℝ`.  This file proves the expectation-level
estimate with the model assumptions required only on the physical support.
-/

open Set MeasureTheory

namespace Renewal.AgePDE

noncomputable section

/-- A bounded hazard has its expectation in the same interval when the
interval bounds hold almost everywhere for the law in question. -/
theorem hazardIntegral_mem_bounds_ae
    (hazard : ℝ → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hminus hplus H : ℝ) (hhazard : Continuous hazard)
    (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hhazardBounds : ∀ᵐ a ∂μ, hazard a ∈ Set.Icc hminus hplus) :
    (∫ a, hazard a ∂μ) ∈ Set.Icc hminus hplus := by
  have hint : Integrable hazard μ := by
    apply Integrable.of_bound hhazard.aestronglyMeasurable H
    exact ae_of_all _ fun a => by
      simpa [Real.norm_eq_abs] using hhazardBound a
  constructor
  · calc
      hminus = ∫ _ : ℝ, hminus ∂μ := by simp
      _ ≤ ∫ a, hazard a ∂μ := by
        apply integral_mono_ae (integrable_const _) hint
        exact hhazardBounds.mono fun _ ha => ha.1
  · calc
      (∫ a, hazard a ∂μ) ≤ ∫ _ : ℝ, hplus ∂μ := by
        apply integral_mono_ae hint (integrable_const _)
        exact hhazardBounds.mono fun _ ha => ha.2
      _ = hplus := by simp

/-- Coupled hazard differences are integrable when the metric modulus holds
almost everywhere for the coupling. -/
theorem integrable_coupled_hazard_difference_of_ae_metric
    (η ell : ℝ) (hazard : ℝ → ℝ) (Γ : Measure (ℝ × ℝ))
    [IsFiniteMeasure Γ] (hη : 0 ≤ η) (hhazard : Continuous hazard)
    (hmetric : ∀ᵐ p ∂Γ,
      |hazard p.1 - hazard p.2| ≤ ell * boundedAgeCost η p.1 p.2) :
    Integrable (fun p : ℝ × ℝ => hazard p.1 - hazard p.2) Γ := by
  have hcost := (integrable_boundedAgeCost_pair η Γ hη).const_mul ell
  apply hcost.mono'
  · exact ((hhazard.comp continuous_fst).sub
      (hhazard.comp continuous_snd)).aestronglyMeasurable
  · exact hmetric

/-- Coupling-level mean-hazard control from an almost-everywhere physical
metric modulus. -/
theorem abs_integral_coupled_hazard_difference_le_of_ae_metric
    (η ell : ℝ) (hazard : ℝ → ℝ) (Γ : Measure (ℝ × ℝ))
    [IsFiniteMeasure Γ] (hη : 0 ≤ η) (hhazard : Continuous hazard)
    (hmetric : ∀ᵐ p ∂Γ,
      |hazard p.1 - hazard p.2| ≤ ell * boundedAgeCost η p.1 p.2) :
    |∫ p, (hazard p.1 - hazard p.2) ∂Γ| ≤
      ell * ageCouplingCost η Γ := by
  have hdiff := integrable_coupled_hazard_difference_of_ae_metric
    η ell hazard Γ hη hhazard hmetric
  have hcost := (integrable_boundedAgeCost_pair η Γ hη).const_mul ell
  calc
    |∫ p, (hazard p.1 - hazard p.2) ∂Γ| ≤
        ∫ p, |hazard p.1 - hazard p.2| ∂Γ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ p, ell * boundedAgeCost η p.1 p.2 ∂Γ := by
      apply integral_mono_ae hdiff.abs hcost
      exact hmetric
    _ = ell * ageCouplingCost η Γ := by
      rw [integral_const_mul]
      rfl

/-- Marginal mean-hazard control for a coupling concentrated on the region
where the physical metric modulus holds. -/
theorem abs_marginal_hazard_integral_sub_le_couplingCost_of_ae_metric
    (η ell : ℝ) (hazard : ℝ → ℝ) (μ ν : Measure ℝ)
    (Γ : Measure (ℝ × ℝ)) [IsFiniteMeasure Γ]
    (hη : 0 ≤ η) (hhazard : Continuous hazard)
    (H : ℝ) (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hmetric : ∀ᵐ p ∂Γ,
      |hazard p.1 - hazard p.2| ≤ ell * boundedAgeCost η p.1 p.2)
    (hΓ : IsAgeCoupling μ ν Γ) :
    |(∫ a, hazard a ∂μ) - ∫ b, hazard b ∂ν| ≤
      ell * ageCouplingCost η Γ := by
  rw [← integral_coupled_hazard_difference_eq_marginals
    hazard μ ν Γ hhazard H hhazardBound hΓ]
  exact abs_integral_coupled_hazard_difference_le_of_ae_metric
    η ell hazard Γ hη hhazard hmetric

/-- A coupling of two laws carried by nonnegative ages is itself carried by
the nonnegative quadrant. -/
theorem ae_pair_nonneg_of_isAgeCoupling
    (μ ν : Measure ℝ) (Γ : Measure (ℝ × ℝ))
    (hμ : ∀ᵐ a ∂μ, 0 ≤ a) (hν : ∀ᵐ b ∂ν, 0 ≤ b)
    (hΓ : IsAgeCoupling μ ν Γ) :
    ∀ᵐ p ∂Γ, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have hfstMap : ∀ᵐ a ∂Measure.map Prod.fst Γ, 0 ≤ a := by
    rw [hΓ.1]
    exact hμ
  have hsndMap : ∀ᵐ b ∂Measure.map Prod.snd Γ, 0 ≤ b := by
    rw [hΓ.2]
    exact hν
  exact (ae_of_ae_map measurable_fst.aemeasurable hfstMap).and
    (ae_of_ae_map measurable_snd.aemeasurable hsndMap)

/-- Expected nonlinear common/excess drift bound with every model-specific
hazard estimate required only on nonnegative ages. -/
theorem integral_nonlinearAgeCouplingDrift_le_margin_on_nonneg
    (η rho hminus hplus ell chi H : ℝ) (k : ℕ) (hazard : ℝ → ℝ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hη : 0 ≤ η) (hrho : 0 < rho) (hhminus : 0 ≤ hminus)
    (hhplus : 0 ≤ hplus) (hgap : 0 ≤ hminus - chi)
    (hhazard : Continuous hazard) (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hhazardNonneg : ∀ a, 0 ≤ hazard a)
    (hhazardBounds : ∀ a, 0 ≤ a →
      hazard a ∈ Set.Icc hminus hplus)
    (hmetric : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      |hazard a - hazard b| ≤ ell * boundedAgeCost η a b)
    (hexcess : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess η hazard a b ≤
        chi * boundedAgeCost η a b)
    (hμPhysical : ∀ᵐ a ∂μ, 0 ≤ a)
    (hνPhysical : ∀ᵐ b ∂ν, 0 ≤ b)
    (hΓPhysical : ∀ᵐ p ∂Γ, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hΓ : IsAgeCoupling μ ν Γ) :
    (∫ p, nonlinearAgeCouplingDrift η hazard
        (feedbackPower rho k (∫ a, hazard a ∂μ))
        (feedbackPower rho k (∫ b, hazard b ∂ν)) p.1 p.2 ∂Γ) ≤
      -nonlinearPDEContractionMargin (feedbackPower rho k hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus k) ell *
        ageCouplingCost η Γ := by
  let M := ∫ a, hazard a ∂μ
  let N := ∫ b, hazard b ∂ν
  let W := ageCouplingCost η Γ
  have hM : M ∈ Set.Icc hminus hplus :=
    hazardIntegral_mem_bounds_ae hazard μ hminus hplus H hhazard
      hhazardBound (hμPhysical.mono fun a ha => hhazardBounds a ha)
  have hN : N ∈ Set.Icc hminus hplus :=
    hazardIntegral_mem_bounds_ae hazard ν hminus hplus H hhazard
      hhazardBound (hνPhysical.mono fun b hb => hhazardBounds b hb)
  have hmetricAe : ∀ᵐ p ∂Γ,
      |hazard p.1 - hazard p.2| ≤ ell * boundedAgeCost η p.1 p.2 :=
    hΓPhysical.mono fun p hp => hmetric p.1 hp.1 p.2 hp.2
  have hmeanMismatch : |M - N| ≤ ell * W := by
    exact abs_marginal_hazard_integral_sub_le_couplingCost_of_ae_metric
      η ell hazard μ ν Γ hη hhazard H hhazardBound hmetricAe hΓ
  have hcM := feedbackPower_bounds rho hminus hplus M k hrho hhminus hM
  have hcN := feedbackPower_bounds rho hminus hplus N k hrho hhminus hN
  have hcminus : 0 ≤ feedbackPower rho k hminus := by
    unfold feedbackPower
    positivity
  have hcM0 : 0 ≤ feedbackPower rho k M := hcminus.trans hcM.1
  have hcN0 : 0 ≤ feedbackPower rho k N := hcminus.trans hcN.1
  have hcplus : 0 ≤ feedbackPower rho k hplus := hcM0.trans hcM.2
  have hdriftContinuous : Continuous (fun p : ℝ × ℝ =>
      nonlinearAgeCouplingDrift η hazard (feedbackPower rho k M)
        (feedbackPower rho k N) p.1 p.2) :=
    continuous_nonlinearAgeCouplingDrift_pair η (feedbackPower rho k M)
      (feedbackPower rho k N) hazard hhazard
  have hdriftInt : Integrable (fun p : ℝ × ℝ =>
      nonlinearAgeCouplingDrift η hazard (feedbackPower rho k M)
        (feedbackPower rho k N) p.1 p.2) Γ := by
    apply Integrable.of_bound hdriftContinuous.aestronglyMeasurable
      (2 * feedbackPower rho k hplus * hplus)
    filter_upwards [hΓPhysical] with p hp
    have hp1 := hhazardBounds p.1 hp.1
    have hp2 := hhazardBounds p.2 hp.2
    have habs := abs_nonlinearAgeCouplingDrift_le_totalRate η
      (fun _ => feedbackPower rho k M) (fun _ => feedbackPower rho k N)
      hazard (p, 0) hη (fun _ => hcM0) (fun _ => hcN0)
      hhazardNonneg
    have hrate := totalAgeCouplingRate_le_marginals
      (fun _ => feedbackPower rho k M) (fun _ => feedbackPower rho k N)
      hazard (fun _ => hcM0) (fun _ => hcN0)
      hhazardNonneg (p, 0)
    have hfirst : feedbackPower rho k M * hazard p.1 ≤
        feedbackPower rho k hplus * hplus :=
      mul_le_mul hcM.2 hp1.2 (hhminus.trans hp1.1) hcplus
    have hsecond : feedbackPower rho k N * hazard p.2 ≤
        feedbackPower rho k hplus * hplus :=
      mul_le_mul hcN.2 hp2.2 (hhminus.trans hp2.1) hcplus
    rw [Real.norm_eq_abs]
    exact habs.trans (hrate.trans (by linarith))
  have hcostInt := integrable_boundedAgeCost_pair η Γ hη
  have hrhsInt : Integrable (fun p : ℝ × ℝ =>
      -feedbackPower rho k hminus * (hminus - chi) *
          boundedAgeCost η p.1 p.2 +
        hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W) Γ :=
    (hcostInt.const_mul
      (-feedbackPower rho k hminus * (hminus - chi))).add
        (integrable_const _)
  have hpoint : ∀ᵐ p ∂Γ,
      nonlinearAgeCouplingDrift η hazard (feedbackPower rho k M)
          (feedbackPower rho k N) p.1 p.2 ≤
        -feedbackPower rho k hminus * (hminus - chi) *
            boundedAgeCost η p.1 p.2 +
          hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W := by
    filter_upwards [hΓPhysical] with p hp
    exact nonlinearAgeCouplingDrift_le_margin_explicit η rho hminus hplus
      ell chi W M N k hazard p.1 p.2 hη hrho hhminus hhplus hgap hM hN
      (hhminus.trans (hhazardBounds p.1 hp.1).1)
      (hhminus.trans (hhazardBounds p.2 hp.2).1)
      (hhazardBounds p.1 hp.1).1 (hhazardBounds p.2 hp.2).1
      (hhazardBounds p.1 hp.1).2 (hhazardBounds p.2 hp.2).2
      (hexcess p.1 hp.1 p.2 hp.2) hmeanMismatch
  change (∫ p, nonlinearAgeCouplingDrift η hazard (feedbackPower rho k M)
      (feedbackPower rho k N) p.1 p.2 ∂Γ) ≤ _
  calc
    (∫ p, nonlinearAgeCouplingDrift η hazard (feedbackPower rho k M)
        (feedbackPower rho k N) p.1 p.2 ∂Γ) ≤
      ∫ p, (-feedbackPower rho k hminus * (hminus - chi)) *
            boundedAgeCost η p.1 p.2 +
          hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W ∂Γ := by
      apply integral_mono_ae hdriftInt hrhsInt
      exact hpoint
    _ = -nonlinearPDEContractionMargin (feedbackPower rho k hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus k) ell * W := by
      rw [integral_add (hcostInt.const_mul
        (-feedbackPower rho k hminus * (hminus - chi)))
        (integrable_const _), integral_const_mul]
      simp only [integral_const]
      rw [probReal_univ]
      simp only [one_smul]
      unfold W ageCouplingCost
      exact expectedCouplingDrift_le_margin (feedbackPower rho k hminus)
        hminus chi hplus
        (feedbackPowerLipschitzCoefficient rho hplus k) ell _

/-- Marginal-support form of the physical contraction theorem.  The
quadrant support needed in the pointwise drift proof is derived from the
coupling identities. -/
theorem integral_nonlinearAgeCouplingDrift_le_margin_on_nonneg_of_marginals
    (η rho hminus hplus ell chi H : ℝ) (k : ℕ) (hazard : ℝ → ℝ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hη : 0 ≤ η) (hrho : 0 < rho) (hhminus : 0 ≤ hminus)
    (hhplus : 0 ≤ hplus) (hgap : 0 ≤ hminus - chi)
    (hhazard : Continuous hazard) (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hhazardNonneg : ∀ a, 0 ≤ hazard a)
    (hhazardBounds : ∀ a, 0 ≤ a →
      hazard a ∈ Set.Icc hminus hplus)
    (hmetric : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      |hazard a - hazard b| ≤ ell * boundedAgeCost η a b)
    (hexcess : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess η hazard a b ≤
        chi * boundedAgeCost η a b)
    (hμPhysical : ∀ᵐ a ∂μ, 0 ≤ a)
    (hνPhysical : ∀ᵐ b ∂ν, 0 ≤ b)
    (hΓ : IsAgeCoupling μ ν Γ) :
    (∫ p, nonlinearAgeCouplingDrift η hazard
        (feedbackPower rho k (∫ a, hazard a ∂μ))
        (feedbackPower rho k (∫ b, hazard b ∂ν)) p.1 p.2 ∂Γ) ≤
      -nonlinearPDEContractionMargin (feedbackPower rho k hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus k) ell *
        ageCouplingCost η Γ := by
  exact integral_nonlinearAgeCouplingDrift_le_margin_on_nonneg
    η rho hminus hplus ell chi H k hazard μ ν Γ hη hrho hhminus
    hhplus hgap hhazard hhazardBound hhazardNonneg hhazardBounds hmetric
    hexcess hμPhysical hνPhysical
    (ae_pair_nonneg_of_isAgeCoupling μ ν Γ hμPhysical hνPhysical hΓ) hΓ

/-- Physical-half-line version of the law-level nonlinear Dynkin
contraction theorem. -/
theorem boundedAgeWasserstein_decay_of_nonlinearCouplingDynkin_on_nonneg
    (η rho hminus hplus ell chi H T : ℝ) (k : ℕ) (hazard : ℝ → ℝ)
    (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (μ ν : ℝ → Measure ℝ)
    (hμprob : ∀ t, IsProbabilityMeasure (μ t))
    (hνprob : ∀ t, IsProbabilityMeasure (ν t))
    (hμPhysical : ∀ t, ∀ᵐ a ∂μ t, 0 ≤ a)
    (hνPhysical : ∀ t, ∀ᵐ b ∂ν t, 0 ≤ b)
    (hT : 0 ≤ T) (hη : 0 ≤ η) (hrho : 0 < rho)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hhazard : Continuous hazard) (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hhazardNonneg : ∀ a, 0 ≤ hazard a)
    (hhazardBounds : ∀ a, 0 ≤ a →
      hazard a ∈ Set.Icc hminus hplus)
    (hmetric : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      |hazard a - hazard b| ≤ ell * boundedAgeCost η a b)
    (hexcess : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess η hazard a b ≤
        chi * boundedAgeCost η a b)
    (hcoupling : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsAgeCoupling (μ t) (ν t) (ageCouplingRealTimeMarginal P t))
    (hcontinuous : ContinuousOn (ageCouplingExpectedCost η P)
      (Set.Icc (0 : ℝ) T))
    (hDynkin : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (ageCouplingExpectedCost η P)
        (∫ p, nonlinearAgeCouplingDrift η hazard
          (feedbackPower rho k (∫ a, hazard a ∂μ t))
          (feedbackPower rho k (∫ b, hazard b ∂ν t)) p.1 p.2
            ∂ageCouplingRealTimeMarginal P t)
        (Set.Ici t) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η (μ t) (ν t) ≤
        Real.exp
          (-nonlinearPDEContractionMargin (feedbackPower rho k hminus)
            hminus chi hplus
            (feedbackPowerLipschitzCoefficient rho hplus k) ell * t) *
          ageCouplingExpectedCost η P 0 := by
  let Delta := nonlinearPDEContractionMargin
    (feedbackPower rho k hminus) hminus chi hplus
    (feedbackPowerLipschitzCoefficient rho hplus k) ell
  let D' : ℝ → ℝ := fun t =>
    ∫ p, nonlinearAgeCouplingDrift η hazard
      (feedbackPower rho k (∫ a, hazard a ∂μ t))
      (feedbackPower rho k (∫ b, hazard b ∂ν t)) p.1 p.2
        ∂ageCouplingRealTimeMarginal P t
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) T,
      D' t ≤ -Delta * ageCouplingExpectedCost η P t := by
    intro t ht
    letI : IsProbabilityMeasure (μ t) := hμprob t
    letI : IsProbabilityMeasure (ν t) := hνprob t
    letI : IsProbabilityMeasure (ageCouplingRealTimeMarginal P t) :=
      ageCouplingRealTimeMarginal_isProbability P t
    exact integral_nonlinearAgeCouplingDrift_le_margin_on_nonneg_of_marginals
      η rho hminus hplus ell chi H k hazard (μ t) (ν t)
      (ageCouplingRealTimeMarginal P t) hη hrho hhminus hhplus hgap
      hhazard hhazardBound hhazardNonneg hhazardBounds hmetric hexcess
      (hμPhysical t) (hνPhysical t) (hcoupling t ⟨ht.1, ht.2.le⟩)
  exact boundedAgeWasserstein_decay_of_couplingDynkin η Delta T P μ ν D'
    hT hη hcoupling hcontinuous hDynkin hbound

end

end Renewal.AgePDE
