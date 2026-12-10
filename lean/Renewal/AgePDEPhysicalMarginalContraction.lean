import Renewal.AgePDECouplingMarginal
import Renewal.AgePDEPhysicalContraction
import Renewal.AgePDEGlobalAttraction

/-!
# Physical-support contraction for constructed characteristic solutions

This file connects the common/excess coupling constructed for two
characteristic age-PDE solutions to the contraction theorem whose
model-specific estimates are required only on the physical half-line.
-/

open Set MeasureTheory

namespace Renewal.AgePDE

noncomputable section

/-- Probability normalization of an initial density supported on physical
ages.  This small wrapper is useful when comparing two contraction
exponents after the characteristic theorem has been applied. -/
theorem initialAgeDensitySlice_isProbability
    (initial : ℝ → ℝ) (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1) :
    IsProbabilityMeasure
      (ageDensitySliceMeasure (fun a _time => initial a) 0) := by
  apply ageDensitySliceMeasure_isProbability
  refine ⟨hinitial.integrableOn, ?_, ?_⟩
  · intro age _hage
    exact hinitialNonneg age
  · calc
      (∫ age in Set.Ici (0 : ℝ), initial age) =
          ∫ age : ℝ, initial age := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro age hage
        exact hinitialNegative age
          (lt_of_not_ge fun hage0 => hage hage0)
      _ = 1 := hinitialMass

/-- The bounded common/excess process contracts when the hazard estimates
hold only on nonnegative ages, provided its two coordinate laws are carried
by the physical half-line. -/
theorem boundedAgeWasserstein_decay_of_constructed_nonlinearCoupling_on_nonneg
    (η rho hminus hplus ell chi H C T : ℝ) (k : ℕ)
    (hazard cμ cν : ℝ → ℝ) (Γ₀ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ₀]
    (hη : 0 ≤ η) (hrho : 0 < rho) (hhminus : 0 ≤ hminus)
    (hhplus : 0 ≤ hplus) (hgap : 0 ≤ hminus - chi)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hhazard : Continuous hazard) (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hhazardNonneg : ∀ a, 0 ≤ hazard a)
    (hhazardBounds : ∀ a, 0 ≤ a →
      hazard a ∈ Set.Icc hminus hplus)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hmetric : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      |hazard a - hazard b| ≤ ell * boundedAgeCost η a b)
    (hexcess : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess η hazard a b ≤
        chi * boundedAgeCost η a b)
    (hfirstPhysical : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ a ∂ageCouplingFirstMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
          hcμBounds hcνBounds
            (fun a => ⟨hhazardNonneg a,
              (le_abs_self (hazard a)).trans (hhazardBound a)⟩)
          hcμ hcν hhazard Γ₀) t, 0 ≤ a)
    (hsecondPhysical : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ b ∂ageCouplingSecondMarginal
        (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
          hcμBounds hcνBounds
            (fun a => ⟨hhazardNonneg a,
              (le_abs_self (hazard a)).trans (hhazardBound a)⟩)
          hcμ hcν hhazard Γ₀) t, 0 ≤ b)
    (hcμSelf : ∀ t ∈ Set.Icc (0 : ℝ) T,
      cμ t = feedbackPower rho k
        (∫ a, hazard a
          ∂ageCouplingFirstMarginal
            (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
              hcμBounds hcνBounds
                (fun a => ⟨hhazardNonneg a,
                  (le_abs_self (hazard a)).trans (hhazardBound a)⟩)
              hcμ hcν hhazard Γ₀) t))
    (hcνSelf : ∀ t ∈ Set.Icc (0 : ℝ) T,
      cν t = feedbackPower rho k
        (∫ a, hazard a
          ∂ageCouplingSecondMarginal
            (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
              hcμBounds hcνBounds
                (fun a => ⟨hhazardNonneg a,
                  (le_abs_self (hazard a)).trans (hhazardBound a)⟩)
              hcμ hcν hhazard Γ₀) t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η
          (ageCouplingFirstMarginal
            (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
              hcμBounds hcνBounds
                (fun a => ⟨hhazardNonneg a,
                  (le_abs_self (hazard a)).trans (hhazardBound a)⟩)
              hcμ hcν hhazard Γ₀) t)
          (ageCouplingSecondMarginal
            (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
              hcμBounds hcνBounds
                (fun a => ⟨hhazardNonneg a,
                  (le_abs_self (hazard a)).trans (hhazardBound a)⟩)
              hcμ hcν hhazard Γ₀) t) ≤
        Real.exp
          (-nonlinearPDEContractionMargin (feedbackPower rho k hminus)
            hminus chi hplus
              (feedbackPowerLipschitzCoefficient rho hplus k) ell * t) *
          ageCouplingCost η Γ₀ := by
  have hhazardBounds' : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H := fun a =>
    ⟨hhazardNonneg a,
      (le_abs_self (hazard a)).trans (hhazardBound a)⟩
  let Q := ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds' hcμ hcν hhazard Γ₀
  let Δ := nonlinearPDEContractionMargin (feedbackPower rho k hminus)
    hminus chi hplus (feedbackPowerLipschitzCoefficient rho hplus k) ell
  letI : IsProbabilityMeasure Q :=
    ageCouplingRealTimeTrajectoryMeasureFrom_isProbability cμ cν hazard C H
      hC hH hcμBounds hcνBounds hhazardBounds' hcμ hcν hhazard Γ₀
  have hDrift : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ ages, nonlinearAgeCouplingDrift η hazard (cμ t) (cν t)
          ages.1 ages.2 ∂ageCouplingRealTimeMarginal Q t) ≤
        -Δ * ageCouplingExpectedCost η Q t := by
    intro t ht
    letI : IsProbabilityMeasure (ageCouplingFirstMarginal Q t) :=
      ageCouplingFirstMarginal_isProbability Q t
    letI : IsProbabilityMeasure (ageCouplingSecondMarginal Q t) :=
      ageCouplingSecondMarginal_isProbability Q t
    letI : IsProbabilityMeasure (ageCouplingRealTimeMarginal Q t) :=
      ageCouplingRealTimeMarginal_isProbability Q t
    rw [hcμSelf t ht, hcνSelf t ht]
    exact
      integral_nonlinearAgeCouplingDrift_le_margin_on_nonneg_of_marginals
        η rho hminus hplus ell chi H k hazard
        (ageCouplingFirstMarginal Q t) (ageCouplingSecondMarginal Q t)
        (ageCouplingRealTimeMarginal Q t) hη hrho hhminus hhplus hgap
        hhazard hhazardBound hhazardNonneg hhazardBounds hmetric hexcess
        (hfirstPhysical t ht) (hsecondPhysical t ht)
        (ageCouplingRealTimeMarginal_isAgeCoupling Q t)
  have hcost : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ageCouplingExpectedCost η Q t ≤
        Real.exp (-Δ * t) * ageCouplingCost η Γ₀ := by
    simpa [Q, Δ] using ageCouplingExpectedCost_decay_of_integralDynkin η Δ
      cμ cν hazard C H T hη hC hH hcμBounds hcνBounds hhazardBounds'
      hcμ hcν hhazard Γ₀ hDrift
  intro t ht
  have hW : boundedAgeWasserstein η (ageCouplingFirstMarginal Q t)
      (ageCouplingSecondMarginal Q t) ≤ ageCouplingExpectedCost η Q t :=
    boundedAgeWasserstein_le_ageCouplingExpectedCost η Q _ _ t hη
      (ageCouplingRealTimeMarginal_isAgeCoupling Q t)
  simpa [Q, Δ] using hW.trans (hcost t ht)

/-- Concrete-coupling contraction for two characteristic solutions when
the family estimates are available only on physical ages. -/
theorem boundedAgeWasserstein_density_decay_of_integrable_initialCoupling_on_nonneg
    {T : ℝ} (hT : 0 ≤ T)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Integrable initialμ)
    (hinitialν : Integrable initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (Mμ Mν : FiniteHorizonMeanPath T)
    (Bμ Bν rho C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hMμ : IsBoundedNonnegativeMeanPath Mμ Bμ)
    (hMν : IsBoundedNonnegativeMeanPath Mν Bν)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hcμBounds : ∀ t,
      meanPathFeedback hT Mμ rho m t ∈ Set.Icc (0 : ℝ) C)
    (hcνBounds : ∀ t,
      meanPathFeedback hT Mν rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardNonneg : ∀ age, 0 ≤ hazard age)
    (hhazardBounds : ∀ age, 0 ≤ age →
      hazard age ∈ Set.Icc hminus hplus)
    (hmetric : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      |hazard a - hazard b| ≤ ell * boundedAgeCost η a b)
    (hexcess : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess η hazard a b ≤
        chi * boundedAgeCost η a b)
    (hfixedμ : IsMeanCharacteristicEquation hT initialμ hazard rho m Mμ)
    (hfixedν : IsMeanCharacteristicEquation hT initialν hazard rho m Mν)
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hΓfirst :
      Γ.map Prod.fst =
        ageDensitySliceMeasure (fun a _time => initialμ a) 0)
    (hΓsecond :
      Γ.map Prod.snd =
        ageDensitySliceMeasure (fun a _time => initialν a) 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialμ hazard Mμ rho m) t)
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialν hazard Mν rho m) t) ≤
      Real.exp
        (-nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
        ageCouplingCost η Γ := by
  let cμ := meanPathFeedback hT Mμ rho m
  let cν := meanPathFeedback hT Mν rho m
  have hhazardBounds' : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H := by
    intro age
    exact ⟨hhazardNonneg age,
      (le_abs_self (hazard age)).trans (hhazardAbs age)⟩
  let P :=
    ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds'
      (continuous_meanPathFeedback hT Mμ rho m)
      (continuous_meanPathFeedback hT Mν rho m) hhazard Γ
  have hcoordinate :
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        IsAgeCoupling
          (ageDensitySliceMeasure
            (densityFromMeanPath hT initialμ hazard Mμ rho m) t)
          (ageDensitySliceMeasure
            (densityFromMeanPath hT initialν hazard Mν rho m) t)
          (ageCouplingRealTimeMarginal P t) := by
    simpa [P, cμ, cν] using
      (ageCouplingRealTimeMarginal_isDensityCoupling_of_integrable
        hT initialμ initialν hazard hinitialμ hinitialν
        hinitialμNonneg hinitialνNonneg hinitialμNegative hinitialνNegative
        hinitialμMass hinitialνMass hhazard Mμ Mν Bμ Bν rho C H m hrho
        hMμ hMν hC hH hcμBounds hcνBounds hhazardBounds' hfixedμ hfixedν Γ
        hΓfirst hΓsecond)
  have hcμSelf : ∀ t ∈ Set.Icc (0 : ℝ) T,
      cμ t = feedbackPower rho (m - 1)
        (∫ age, hazard age ∂ageCouplingFirstMarginal P t) := by
    intro t ht
    have hfirst : ageCouplingFirstMarginal P t =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initialμ hazard Mμ rho m) t :=
      (hcoordinate t ht).1
    rw [hfirst,
      integral_hazard_ageDensitySliceMeasure_eq_equation_of_integrable
        hT initialμ hazard hinitialμ hinitialμNonneg hinitialμNegative
        hinitialμMass hhazard Mμ Bμ rho H m hrho hMμ hhazardBounds'
        hfixedμ t ht]
    rfl
  have hcνSelf : ∀ t ∈ Set.Icc (0 : ℝ) T,
      cν t = feedbackPower rho (m - 1)
        (∫ age, hazard age ∂ageCouplingSecondMarginal P t) := by
    intro t ht
    have hsecond : ageCouplingSecondMarginal P t =
        ageDensitySliceMeasure
          (densityFromMeanPath hT initialν hazard Mν rho m) t :=
      (hcoordinate t ht).2
    rw [hsecond,
      integral_hazard_ageDensitySliceMeasure_eq_equation_of_integrable
        hT initialν hazard hinitialν hinitialνNonneg hinitialνNegative
        hinitialνMass hhazard Mν Bν rho H m hrho hMν hhazardBounds'
        hfixedν t ht]
    rfl
  have hfirstPhysical : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ a ∂ageCouplingFirstMarginal P t, 0 ≤ a := by
    intro t ht
    unfold ageCouplingFirstMarginal
    rw [(hcoordinate t ht).1]
    exact ae_ageDensitySliceMeasure_nonneg _ t
  have hsecondPhysical : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ b ∂ageCouplingSecondMarginal P t, 0 ≤ b := by
    intro t ht
    unfold ageCouplingSecondMarginal
    rw [(hcoordinate t ht).2]
    exact ae_ageDensitySliceMeasure_nonneg _ t
  have hdecay :=
    boundedAgeWasserstein_decay_of_constructed_nonlinearCoupling_on_nonneg
      η rho hminus hplus ell chi H C T (m - 1)
      hazard cμ cν Γ hη hrho hhminus hhplus hgap hC hH
      hhazard (continuous_meanPathFeedback hT Mμ rho m)
      (continuous_meanPathFeedback hT Mν rho m)
      hhazardAbs hhazardNonneg hhazardBounds hcμBounds hcνBounds
      hmetric hexcess hfirstPhysical hsecondPhysical hcμSelf hcνSelf
  intro t ht
  have hfirst := (hcoordinate t ht).1
  have hsecond := (hcoordinate t ht).2
  have htDecay := hdecay t ht
  change boundedAgeWasserstein η
      (ageCouplingFirstMarginal P t)
      (ageCouplingSecondMarginal P t) ≤ _ at htDecay
  unfold ageCouplingFirstMarginal ageCouplingSecondMarginal at htDecay
  rw [hfirst, hsecond] at htDecay
  exact htDecay

/-- Exact characteristic-density contraction with the initial Wasserstein
distance, under physical-half-line family estimates. -/
theorem boundedAgeWasserstein_density_decay_of_integrable_on_nonneg
    {T : ℝ} (hT : 0 ≤ T)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Integrable initialμ)
    (hinitialν : Integrable initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (Mμ Mν : FiniteHorizonMeanPath T)
    (Bμ Bν rho C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hMμ : IsBoundedNonnegativeMeanPath Mμ Bμ)
    (hMν : IsBoundedNonnegativeMeanPath Mν Bν)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hcμBounds : ∀ t,
      meanPathFeedback hT Mμ rho m t ∈ Set.Icc (0 : ℝ) C)
    (hcνBounds : ∀ t,
      meanPathFeedback hT Mν rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardNonneg : ∀ age, 0 ≤ hazard age)
    (hhazardBounds : ∀ age, 0 ≤ age →
      hazard age ∈ Set.Icc hminus hplus)
    (hmetric : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      |hazard a - hazard b| ≤ ell * boundedAgeCost η a b)
    (hexcess : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess η hazard a b ≤
        chi * boundedAgeCost η a b)
    (hfixedμ : IsMeanCharacteristicEquation hT initialμ hazard rho m Mμ)
    (hfixedν : IsMeanCharacteristicEquation hT initialν hazard rho m Mν) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialμ hazard Mμ rho m) t)
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initialν hazard Mν rho m) t) ≤
      Real.exp
        (-nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => initialμ a) 0)
          (ageDensitySliceMeasure (fun a _time => initialν a) 0) := by
  have hinitialμSlice :
      IsProbabilityDensitySlice (fun a _time => initialμ a) 0 := by
    refine ⟨hinitialμ.integrableOn, ?_, ?_⟩
    · intro age _hage
      exact hinitialμNonneg age
    · calc
        (∫ age in Set.Ici (0 : ℝ), initialμ age) =
            ∫ age : ℝ, initialμ age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          exact hinitialμNegative age
            (lt_of_not_ge fun hage0 => hage hage0)
        _ = 1 := hinitialμMass
  have hinitialνSlice :
      IsProbabilityDensitySlice (fun a _time => initialν a) 0 := by
    refine ⟨hinitialν.integrableOn, ?_, ?_⟩
    · intro age _hage
      exact hinitialνNonneg age
    · calc
        (∫ age in Set.Ici (0 : ℝ), initialν age) =
            ∫ age : ℝ, initialν age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          exact hinitialνNegative age
            (lt_of_not_ge fun hage0 => hage hage0)
        _ = 1 := hinitialνMass
  letI : IsProbabilityMeasure
      (ageDensitySliceMeasure (fun a _time => initialμ a) 0) :=
    ageDensitySliceMeasure_isProbability _ _ hinitialμSlice
  letI : IsProbabilityMeasure
      (ageDensitySliceMeasure (fun a _time => initialν a) 0) :=
    ageDensitySliceMeasure_isProbability _ _ hinitialνSlice
  intro t ht
  apply boundedAgeWasserstein_bound_of_all_initial_couplings
  intro Γ hΓ
  letI : IsProbabilityMeasure Γ := ⟨hΓ.2⟩
  exact
    boundedAgeWasserstein_density_decay_of_integrable_initialCoupling_on_nonneg
      hT initialμ initialν hazard hinitialμ hinitialν
      hinitialμNonneg hinitialνNonneg hinitialμNegative hinitialνNegative
      hinitialμMass hinitialνMass hhazard Mμ Mν Bμ Bν rho C H η hminus
      hplus ell chi m hrho hMμ hMν hC hH hη hhminus hhplus hgap
      hcμBounds hcνBounds hhazardAbs hhazardNonneg hhazardBounds hmetric
      hexcess hfixedμ hfixedν Γ hΓ.1.1 hΓ.1.2 t ht

/-- Local contraction between two packaged restart-compatible mild
solutions, with the hazard estimates restricted to physical ages. -/
theorem boundedAgeWasserstein_integrableMildSolutions_decay_on_nonneg
    {T : ℝ} (hT : 0 ≤ T)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Integrable initialμ) (hinitialν : Integrable initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (densityμ densityν : ℝ → ℝ → ℝ)
    (Bμ Bν rho C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hsolutionμ : IsIntegrableFiniteHorizonNonlinearMildSolution hT
      initialμ hazard Bμ rho m densityμ)
    (hsolutionν : IsIntegrableFiniteHorizonNonlinearMildSolution hT
      initialν hazard Bν rho m densityν)
    (hfeedbackBoundμ : (Bμ / rho) ^ (m - 1) ≤ C)
    (hfeedbackBoundν : (Bν / rho) ^ (m - 1) ≤ C)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardNonneg : ∀ age, 0 ≤ hazard age)
    (hhazardBounds : ∀ age, 0 ≤ age →
      hazard age ∈ Set.Icc hminus hplus)
    (hmetric : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      |hazard a - hazard b| ≤ ell * boundedAgeCost η a b)
    (hexcess : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess η hazard a b ≤
        chi * boundedAgeCost η a b) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η
        (ageDensitySliceMeasure densityμ t)
        (ageDensitySliceMeasure densityν t) ≤
      Real.exp
        (-nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => initialμ a) 0)
          (ageDensitySliceMeasure (fun a _time => initialν a) 0) := by
  obtain ⟨Mμ, hMμ, hfixedμ, hdensityμ, _hclosureμ, _hslicesμ⟩ := hsolutionμ
  obtain ⟨Mν, hMν, hfixedν, hdensityν, _hclosureν, _hslicesν⟩ := hsolutionν
  subst densityμ
  subst densityν
  apply boundedAgeWasserstein_density_decay_of_integrable_on_nonneg
    hT initialμ initialν hazard hinitialμ hinitialν
    hinitialμNonneg hinitialνNonneg hinitialμNegative hinitialνNegative
    hinitialμMass hinitialνMass hhazard Mμ Mν Bμ Bν rho C H η hminus
    hplus ell chi m hrho hMμ hMν hC hH hη hhminus hhplus hgap
  · intro t
    exact ⟨meanPathFeedback_nonneg hT m hrho hMμ t,
      (meanPathFeedback_le hT m hrho hMμ t).trans hfeedbackBoundμ⟩
  · intro t
    exact ⟨meanPathFeedback_nonneg hT m hrho hMν t,
      (meanPathFeedback_le hT m hrho hMν t).trans hfeedbackBoundν⟩
  · exact hhazardAbs
  · exact hhazardNonneg
  · exact hhazardBounds
  · exact hmetric
  · exact hexcess
  · exact hfixedμ
  · exact hfixedν

/-- Exact all-time contraction between two restart-compatible
characteristic solutions under physical-half-line family estimates. -/
theorem boundedAgeWasserstein_gluedSlabDensities_decay_on_nonneg
    {δ : ℝ} (hδ : 0 < δ)
    (initialμ initialν hazard : ℝ → ℝ)
    (hinitialμ : Integrable initialμ) (hinitialν : Integrable initialν)
    (hinitialμNonneg : ∀ x, 0 ≤ initialμ x)
    (hinitialνNonneg : ∀ x, 0 ≤ initialν x)
    (hinitialμNegative : ∀ x, x < 0 → initialμ x = 0)
    (hinitialνNegative : ∀ x, x < 0 → initialν x = 0)
    (hinitialμMass : (∫ x : ℝ, initialμ x) = 1)
    (hinitialνMass : (∫ x : ℝ, initialν x) = 1)
    (hhazard : Continuous hazard)
    (slabsμ slabsν : ℕ → ℝ → ℝ → ℝ)
    (Bμ Bν rho C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hbaseμ : IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
      initialμ hazard Bμ rho m (slabsμ 0))
    (hstepμ : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
        (physicalAgeSlice (slabsμ n) δ) hazard Bμ rho m (slabsμ (n + 1)))
    (hbaseν : IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
      initialν hazard Bν rho m (slabsν 0))
    (hstepν : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
        (physicalAgeSlice (slabsν n) δ) hazard Bν rho m (slabsν (n + 1)))
    (hfeedbackBoundμ : (Bμ / rho) ^ (m - 1) ≤ C)
    (hfeedbackBoundν : (Bν / rho) ^ (m - 1) ≤ C)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardNonneg : ∀ age, 0 ≤ hazard age)
    (hhazardBounds : ∀ age, 0 ≤ age →
      hazard age ∈ Set.Icc hminus hplus)
    (hmetric : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      |hazard a - hazard b| ≤ ell * boundedAgeCost η a b)
    (hexcess : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess η hazard a b ≤
        chi * boundedAgeCost η a b) :
    ∀ t, 0 ≤ t →
      boundedAgeWasserstein η
        (ageDensitySliceMeasure (gluedSlabDensity δ slabsμ) t)
        (ageDensitySliceMeasure (gluedSlabDensity δ slabsν) t) ≤
      Real.exp
        (-nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => initialμ a) 0)
          (ageDensitySliceMeasure (fun a _time => initialν a) 0) := by
  let Δ := nonlinearPDEContractionMargin
    (feedbackPower rho (m - 1) hminus) hminus chi hplus
    (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell
  let startμ := slabStartDensity initialμ δ slabsμ
  let startν := slabStartDensity initialν δ slabsν
  have hsolutionμ := slabStartDensity_solution hδ.le initialμ hazard Bμ rho m
    slabsμ hbaseμ hstepμ
  have hsolutionν := slabStartDensity_solution hδ.le initialν hazard Bν rho m
    slabsν hbaseν hstepν
  have hdataμ := slabStartDensity_probabilityData hδ.le initialμ hazard
    hinitialμ hinitialμNonneg hinitialμNegative hinitialμMass Bμ rho m slabsμ
    hbaseμ hstepμ
  have hdataν := slabStartDensity_probabilityData hδ.le initialν hazard
    hinitialν hinitialνNonneg hinitialνNegative hinitialνMass Bν rho m slabsν
    hbaseν hstepν
  have hlocal : ∀ n t, t ∈ Set.Icc (0 : ℝ) δ →
      boundedAgeWasserstein η
        (ageDensitySliceMeasure (slabsμ n) t)
        (ageDensitySliceMeasure (slabsν n) t) ≤
      Real.exp (-Δ * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => startμ n a) 0)
          (ageDensitySliceMeasure (fun a _time => startν n a) 0) := by
    intro n t ht
    simpa [Δ, startμ, startν] using
      boundedAgeWasserstein_integrableMildSolutions_decay_on_nonneg hδ.le
        (startμ n) (startν n) hazard (hdataμ n).1 (hdataν n).1
        (hdataμ n).2.1 (hdataν n).2.1 (hdataμ n).2.2.1
        (hdataν n).2.2.1 (hdataμ n).2.2.2 (hdataν n).2.2.2 hhazard
        (slabsμ n) (slabsν n) Bμ Bν rho C H η hminus hplus ell chi m
        hrho (hsolutionμ n) (hsolutionν n) hfeedbackBoundμ hfeedbackBoundν
        hC hH hη hhminus hhplus hgap hhazardAbs hhazardNonneg
        hhazardBounds hmetric hexcess t ht
  let D : ℕ → ℝ := fun n =>
    boundedAgeWasserstein η
      (ageDensitySliceMeasure (fun a _time => startμ n a) 0)
      (ageDensitySliceMeasure (fun a _time => startν n a) 0)
  have hstepD : ∀ n, D (n + 1) ≤ Real.exp (-Δ * δ) * D n := by
    intro n
    have hμ :
        ageDensitySliceMeasure (fun a _time => startμ (n + 1) a) 0 =
          ageDensitySliceMeasure (slabsμ n) δ := by
      simpa [startμ, slabStartDensity] using
        ageDensitySliceMeasure_physicalAgeSlice (slabsμ n) δ 0
    have hν :
        ageDensitySliceMeasure (fun a _time => startν (n + 1) a) 0 =
          ageDensitySliceMeasure (slabsν n) δ := by
      simpa [startν, slabStartDensity] using
        ageDensitySliceMeasure_physicalAgeSlice (slabsν n) δ 0
    simpa [D, hμ, hν] using hlocal n δ ⟨hδ.le, le_rfl⟩
  have hprefix := iterated_exp_decay D Δ δ hstepD
  intro t ht
  let n := slabIndex δ t
  let r := slabRemainder δ t
  have hr : r ∈ Set.Icc (0 : ℝ) δ :=
    ⟨(slabRemainder_mem_Ico hδ ht).1,
      (slabRemainder_mem_Ico hδ ht).2.le⟩
  have hcurrent := hlocal n r hr
  have hmeasureμ :
      ageDensitySliceMeasure (gluedSlabDensity δ slabsμ) t =
        ageDensitySliceMeasure (slabsμ n) r := by
    apply ageDensitySliceMeasure_congr_of_eqOn_Ici
    intro age _hage
    rfl
  have hmeasureν :
      ageDensitySliceMeasure (gluedSlabDensity δ slabsν) t =
        ageDensitySliceMeasure (slabsν n) r := by
    apply ageDensitySliceMeasure_congr_of_eqOn_Ici
    intro age _hage
    rfl
  rw [hmeasureμ, hmeasureν]
  calc
    boundedAgeWasserstein η
        (ageDensitySliceMeasure (slabsμ n) r)
        (ageDensitySliceMeasure (slabsν n) r) ≤
      Real.exp (-Δ * r) * D n := by
        simpa [D] using hcurrent
    _ ≤ Real.exp (-Δ * r) *
        (Real.exp (-Δ * ((n : ℝ) * δ)) * D 0) :=
      mul_le_mul_of_nonneg_left (hprefix n) (Real.exp_pos _).le
    _ = Real.exp (-Δ * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => initialμ a) 0)
          (ageDensitySliceMeasure (fun a _time => initialν a) 0) := by
      rw [← mul_assoc, ← Real.exp_add]
      have htDecomp := slabIndex_decomposition δ t
      change t = (n : ℝ) * δ + r at htDecomp
      rw [htDecomp]
      simp only [D, startμ, startν, slabStartDensity]
      congr 1
      ring_nf

end

end Renewal.AgePDE
