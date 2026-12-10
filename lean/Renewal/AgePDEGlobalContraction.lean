import Renewal.AgePDECouplingDynkin
import Renewal.IntegralGronwall

/-!
# Law-level transfer for global nonlinear age contraction

This file closes the deterministic part of the manuscript's global
contraction argument at the level of the constructed real-time coupling law.
The only remaining stochastic input is the continuous-time Dynkin derivative
bound for that law.
-/

open Set MeasureTheory

namespace Renewal.AgePDE

noncomputable section

/-- A globally bounded hazard has its expectation in the same closed
interval under every probability law. -/
theorem hazardIntegral_mem_bounds
    (hazard : ℝ → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hminus hplus H : ℝ) (hhazard : Continuous hazard)
    (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hhazardBounds : ∀ a, hazard a ∈ Set.Icc hminus hplus) :
    (∫ a, hazard a ∂μ) ∈ Set.Icc hminus hplus := by
  have hint : Integrable hazard μ := by
    apply Integrable.of_bound hhazard.aestronglyMeasurable H
    exact ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hhazardBound a
  constructor
  · calc
      hminus = ∫ _ : ℝ, hminus ∂μ := by simp
      _ ≤ ∫ a, hazard a ∂μ := by
        apply integral_mono_ae (integrable_const _) hint
        exact ae_of_all _ fun a => (hhazardBounds a).1
  · calc
      (∫ a, hazard a ∂μ) ≤ ∫ _ : ℝ, hplus ∂μ := by
        apply integral_mono_ae hint (integrable_const _)
        exact ae_of_all _ fun a => (hhazardBounds a).2
      _ = hplus := by simp

/-- The expected nonlinear common/excess coupling generator obeys the exact
manuscript contraction margin.  In particular, the expectation-level drift
bound is derived here rather than supplied as a hypothesis. -/
theorem integral_nonlinearAgeCouplingDrift_le_margin
    (η rho hminus hplus ell chi H : ℝ) (k : ℕ) (hazard : ℝ → ℝ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure Γ]
    (hη : 0 ≤ η) (hrho : 0 < rho) (hhminus : 0 ≤ hminus)
    (hhplus : 0 ≤ hplus) (hgap : 0 ≤ hminus - chi)
    (hhazard : Continuous hazard) (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hhazardBounds : ∀ a, hazard a ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hΓ : IsAgeCoupling μ ν Γ) :
    (∫ p, nonlinearAgeCouplingDrift η hazard
        (feedbackPower rho k (∫ a, hazard a ∂μ))
        (feedbackPower rho k (∫ b, hazard b ∂ν)) p.1 p.2 ∂Γ) ≤
      -nonlinearPDEContractionMargin (feedbackPower rho k hminus)
          hminus chi hplus (feedbackPowerLipschitzCoefficient rho hplus k) ell *
        ageCouplingCost η Γ := by
  let M := ∫ a, hazard a ∂μ
  let N := ∫ b, hazard b ∂ν
  let W := ageCouplingCost η Γ
  have hM : M ∈ Set.Icc hminus hplus :=
    hazardIntegral_mem_bounds hazard μ hminus hplus H hhazard hhazardBound hhazardBounds
  have hN : N ∈ Set.Icc hminus hplus :=
    hazardIntegral_mem_bounds hazard ν hminus hplus H hhazard hhazardBound hhazardBounds
  have hmeanMismatch : |M - N| ≤ ell * W := by
    exact abs_marginal_hazard_integral_sub_le_couplingCost η ell hazard μ ν Γ
      hη hhazard H hhazardBound hmetric hΓ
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
    exact ae_of_all _ fun p => by
      have habs := abs_nonlinearAgeCouplingDrift_le_totalRate η
        (fun _ => feedbackPower rho k M) (fun _ => feedbackPower rho k N)
        hazard (p, 0) hη (fun _ => hcM0) (fun _ => hcN0)
        (fun a => hhminus.trans (hhazardBounds a).1)
      have hrate := totalAgeCouplingRate_le_marginals
        (fun _ => feedbackPower rho k M) (fun _ => feedbackPower rho k N)
        hazard (fun _ => hcM0) (fun _ => hcN0)
        (fun a => hhminus.trans (hhazardBounds a).1) (p, 0)
      have hfirst : feedbackPower rho k M * hazard p.1 ≤
          feedbackPower rho k hplus * hplus :=
        mul_le_mul hcM.2 (hhazardBounds p.1).2
          (hhminus.trans (hhazardBounds p.1).1) hcplus
      have hsecond : feedbackPower rho k N * hazard p.2 ≤
          feedbackPower rho k hplus * hplus :=
        mul_le_mul hcN.2 (hhazardBounds p.2).2
          (hhminus.trans (hhazardBounds p.2).1) hcplus
      rw [Real.norm_eq_abs]
      exact habs.trans (hrate.trans (by linarith))
  have hcostInt := integrable_boundedAgeCost_pair η Γ hη
  have hrhsInt : Integrable (fun p : ℝ × ℝ =>
      -feedbackPower rho k hminus * (hminus - chi) *
          boundedAgeCost η p.1 p.2 +
        hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W) Γ :=
    (hcostInt.const_mul
      (-feedbackPower rho k hminus * (hminus - chi))).add (integrable_const _)
  have hpoint : ∀ p : ℝ × ℝ,
      nonlinearAgeCouplingDrift η hazard (feedbackPower rho k M)
          (feedbackPower rho k N) p.1 p.2 ≤
        -feedbackPower rho k hminus * (hminus - chi) *
            boundedAgeCost η p.1 p.2 +
          hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W := by
    intro p
    exact nonlinearAgeCouplingDrift_le_margin_explicit η rho hminus hplus ell
      chi W M N k hazard p.1 p.2 hη hrho hhminus hhplus hgap hM hN
      (hhminus.trans (hhazardBounds p.1).1)
      (hhminus.trans (hhazardBounds p.2).1)
      (hhazardBounds p.1).1 (hhazardBounds p.2).1
      (hhazardBounds p.1).2 (hhazardBounds p.2).2 (hexcess p.1 p.2)
      hmeanMismatch
  change (∫ p, nonlinearAgeCouplingDrift η hazard (feedbackPower rho k M)
      (feedbackPower rho k N) p.1 p.2 ∂Γ) ≤ _
  calc
    (∫ p, nonlinearAgeCouplingDrift η hazard (feedbackPower rho k M)
        (feedbackPower rho k N) p.1 p.2 ∂Γ) ≤
      ∫ p, (-feedbackPower rho k hminus * (hminus - chi)) *
            boundedAgeCost η p.1 p.2 +
          hplus * feedbackPowerLipschitzCoefficient rho hplus k * ell * W ∂Γ := by
      apply integral_mono_ae hdriftInt hrhsInt
      exact ae_of_all _ hpoint
    _ = -nonlinearPDEContractionMargin (feedbackPower rho k hminus)
          hminus chi hplus (feedbackPowerLipschitzCoefficient rho hplus k) ell * W := by
      rw [integral_add (hcostInt.const_mul
        (-feedbackPower rho k hminus * (hminus - chi))) (integrable_const _),
        integral_const_mul]
      simp only [integral_const]
      rw [probReal_univ]
      simp only [one_smul]
      unfold W ageCouplingCost
      exact expectedCouplingDrift_le_margin (feedbackPower rho k hminus)
        hminus chi hplus (feedbackPowerLipschitzCoefficient rho hplus k) ell _

/-- The constructed bounded common/excess coupling satisfies physical-time
exponential decay as soon as its (now proved) marginal generator obeys a
linear drift bound.  This version uses the integral Dynkin identity directly,
so it requires neither an assumed Dynkin derivative nor continuity of the
expected cost. -/
theorem ageCouplingExpectedCost_decay_of_integralDynkin
    (η Δ : ℝ) (cμ cν hazard : ℝ → ℝ) (C H T : ℝ)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ₀ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ₀]
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ ages, nonlinearAgeCouplingDrift η hazard (cμ t) (cν t)
          ages.1 ages.2
        ∂ageCouplingRealTimeMarginal
          (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
            hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ₀) t) ≤
        -Δ * ageCouplingExpectedCost η
          (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
            hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ₀) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ageCouplingExpectedCost η
          (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
            hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ₀) t ≤
        Real.exp (-Δ * t) * ageCouplingCost η Γ₀ := by
  let Q := ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ₀
  let G : ℝ → ℝ := fun s =>
    ∫ ages, nonlinearAgeCouplingDrift η hazard (cμ s) (cν s)
      ages.1 ages.2 ∂ageCouplingRealTimeMarginal Q s
  have hG : IntervalIntegrable G volume 0 T := by
    simpa [G, Q] using intervalIntegrable_ageCouplingMarginalDrift η cμ cν
      hazard C H T hη hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν
      hhazard Γ₀
  have hDynkin (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      ageCouplingExpectedCost η Q t =
        ageCouplingCost η Γ₀ + ∫ s in (0 : ℝ)..t, G s := by
    simpa [G, Q] using ageCouplingExpectedCost_integral_dynkin η cμ cν hazard
      C H t hη hC hH ht.1 hcμBounds hcνBounds hhazardBounds hcμ hcν
      hhazard Γ₀
  have hbound' : ∀ t ∈ Set.Icc (0 : ℝ) T,
      G t ≤ -Δ * (ageCouplingCost η Γ₀ + ∫ s in (0 : ℝ)..t, G s) := by
    intro t ht
    rw [← hDynkin t ht]
    simpa [G, Q] using hbound t ht
  have hdecay := Renewal.exponential_decay_of_intervalIntegral G
    (ageCouplingCost η Γ₀) Δ T hG hbound'
  intro t ht
  rw [hDynkin t ht]
  exact hdecay t ht

/-- Physical-time global contraction for the actually constructed bounded
common/excess coupling, under the nonlinear self-consistency equations for
its two coordinate marginals.  All stochastic Dynkin/Fubini inputs are
discharged by the construction; the remaining assumptions are precisely the
model's hazard and contraction hypotheses. -/
theorem boundedAgeWasserstein_decay_of_constructed_nonlinearCoupling
    (η rho hminus hplus ell chi H C T : ℝ) (k : ℕ)
    (hazard cμ cν : ℝ → ℝ) (Γ₀ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ₀]
    (hη : 0 ≤ η) (hrho : 0 < rho) (hhminus : 0 ≤ hminus)
    (hhplus : 0 ≤ hplus) (hgap : 0 ≤ hminus - chi)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hhazard : Continuous hazard) (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hhazardBounds : ∀ a, hazard a ∈ Set.Icc hminus hplus)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hcμSelf : ∀ t ∈ Set.Icc (0 : ℝ) T,
      cμ t = feedbackPower rho k
        (∫ a, hazard a
          ∂ageCouplingFirstMarginal
            (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
              hcμBounds hcνBounds
                (fun a => ⟨hhminus.trans (hhazardBounds a).1,
                  (le_abs_self (hazard a)).trans (hhazardBound a)⟩)
              hcμ hcν hhazard Γ₀) t))
    (hcνSelf : ∀ t ∈ Set.Icc (0 : ℝ) T,
      cν t = feedbackPower rho k
        (∫ a, hazard a
          ∂ageCouplingSecondMarginal
            (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
              hcμBounds hcνBounds
                (fun a => ⟨hhminus.trans (hhazardBounds a).1,
                  (le_abs_self (hazard a)).trans (hhazardBound a)⟩)
              hcμ hcν hhazard Γ₀) t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η
          (ageCouplingFirstMarginal
            (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
              hcμBounds hcνBounds
                (fun a => ⟨hhminus.trans (hhazardBounds a).1,
                  (le_abs_self (hazard a)).trans (hhazardBound a)⟩)
              hcμ hcν hhazard Γ₀) t)
          (ageCouplingSecondMarginal
            (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
              hcμBounds hcνBounds
                (fun a => ⟨hhminus.trans (hhazardBounds a).1,
                  (le_abs_self (hazard a)).trans (hhazardBound a)⟩)
              hcμ hcν hhazard Γ₀) t) ≤
        Real.exp
          (-nonlinearPDEContractionMargin (feedbackPower rho k hminus)
            hminus chi hplus (feedbackPowerLipschitzCoefficient rho hplus k) ell * t) *
          ageCouplingCost η Γ₀ := by
  have hhazardBounds' : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H := fun a =>
    ⟨hhminus.trans (hhazardBounds a).1,
      (le_abs_self (hazard a)).trans (hhazardBound a)⟩
  let Q := ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds' hcμ hcν hhazard Γ₀
  let Δ := nonlinearPDEContractionMargin (feedbackPower rho k hminus)
    hminus chi hplus (feedbackPowerLipschitzCoefficient rho hplus k) ell
  letI : IsProbabilityMeasure Q :=
    ageCouplingRealTimeTrajectoryMeasureFrom_isProbability cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds' hcμ hcν hhazard Γ₀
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
    exact integral_nonlinearAgeCouplingDrift_le_margin η rho hminus hplus ell
      chi H k hazard (ageCouplingFirstMarginal Q t)
      (ageCouplingSecondMarginal Q t) (ageCouplingRealTimeMarginal Q t) hη
      hrho hhminus hhplus hgap hhazard hhazardBound hhazardBounds hmetric hexcess
      (ageCouplingRealTimeMarginal_isAgeCoupling Q t)
  have hcost : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ageCouplingExpectedCost η Q t ≤ Real.exp (-Δ * t) * ageCouplingCost η Γ₀ := by
    simpa [Q, Δ] using ageCouplingExpectedCost_decay_of_integralDynkin η Δ
      cμ cν hazard C H T hη hC hH hcμBounds hcνBounds hhazardBounds'
      hcμ hcν hhazard Γ₀ hDrift
  intro t ht
  have hW : boundedAgeWasserstein η (ageCouplingFirstMarginal Q t)
      (ageCouplingSecondMarginal Q t) ≤ ageCouplingExpectedCost η Q t :=
    boundedAgeWasserstein_le_ageCouplingExpectedCost η Q _ _ t hη
      (ageCouplingRealTimeMarginal_isAgeCoupling Q t)
  simpa [Q, Δ] using hW.trans (hcost t ht)

/-- A real-time coupling cost satisfying the generator differential
inequality yields exponential Wasserstein contraction of its two marginals. -/
theorem boundedAgeWasserstein_decay_of_couplingDynkin
    (η Γ T : ℝ) (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (μ ν : ℝ → Measure ℝ) (D' : ℝ → ℝ)
    (hT : 0 ≤ T) (hη : 0 ≤ η)
    (hcoupling : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsAgeCoupling (μ t) (ν t) (ageCouplingRealTimeMarginal P t))
    (hcontinuous : ContinuousOn (ageCouplingExpectedCost η P)
      (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (ageCouplingExpectedCost η P) (D' t) (Set.Ici t) t)
    (hbound : ∀ t ∈ Set.Ico (0 : ℝ) T,
      D' t ≤ -Γ * ageCouplingExpectedCost η P t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η (μ t) (ν t) ≤
        Real.exp (-Γ * t) * ageCouplingExpectedCost η P 0 := by
  have hdecay := exponential_decay_of_right_derivative
    (ageCouplingExpectedCost η P) D' Γ T hT hcontinuous hderiv hbound
  intro t ht
  letI : IsProbabilityMeasure (ageCouplingRealTimeMarginal P t) :=
    ageCouplingRealTimeMarginal_isProbability P t
  exact (boundedAgeWasserstein_le_ageCouplingExpectedCost η P (μ t) (ν t)
    t hη (hcoupling t ht)).trans (hdecay t ht)

/-- Passing from decay of every concrete initial coupling to decay of the
Wasserstein infimum does not require existence of an optimal coupling. -/
theorem boundedAgeWasserstein_decay_of_all_couplings
    (η Δ t : ℝ) (μ₀ ν₀ μt νt : Measure ℝ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μt] [IsProbabilityMeasure νt]
    (hη : 0 ≤ η)
    (hpropagate : ∀ Γ₀ : Measure (ℝ × ℝ),
      IsProbabilityAgeCoupling μ₀ ν₀ Γ₀ →
      ∃ Γt : Measure (ℝ × ℝ), IsProbabilityAgeCoupling μt νt Γt ∧
        ageCouplingCost η Γt ≤ Real.exp (-Δ * t) * ageCouplingCost η Γ₀) :
    boundedAgeWasserstein η μt νt ≤
      Real.exp (-Δ * t) * boundedAgeWasserstein η μ₀ ν₀ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hexp : 0 < Real.exp (-Δ * t) := Real.exp_pos _
  obtain ⟨Γ₀, hΓ₀, hΓ₀cost⟩ := exists_probabilityAgeCoupling_cost_lt
    η μ₀ ν₀ (ε / Real.exp (-Δ * t)) (div_pos hε hexp)
  obtain ⟨Γt, hΓt, hdecay⟩ := hpropagate Γ₀ hΓ₀
  calc
    boundedAgeWasserstein η μt νt ≤ ageCouplingCost η Γt :=
      boundedAgeWasserstein_le_couplingCost η μt νt Γt hη hΓt
    _ ≤ Real.exp (-Δ * t) * ageCouplingCost η Γ₀ := hdecay
    _ ≤ Real.exp (-Δ * t) *
        (boundedAgeWasserstein η μ₀ ν₀ + ε / Real.exp (-Δ * t)) :=
      mul_le_mul_of_nonneg_left hΓ₀cost.le hexp.le
    _ = Real.exp (-Δ * t) * boundedAgeWasserstein η μ₀ ν₀ + ε := by
      field_simp [hexp.ne']

/-- If the same terminal estimate holds for every concrete initial
probability coupling, it also holds with the exact initial Wasserstein
infimum.  No existence of an optimal coupling is required. -/
theorem boundedAgeWasserstein_bound_of_all_initial_couplings
    (η exponent target : ℝ) (μ₀ ν₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    (hbound : ∀ Γ₀ : Measure (ℝ × ℝ),
      IsProbabilityAgeCoupling μ₀ ν₀ Γ₀ →
        target ≤ Real.exp exponent * ageCouplingCost η Γ₀) :
    target ≤ Real.exp exponent * boundedAgeWasserstein η μ₀ ν₀ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hexp : 0 < Real.exp exponent := Real.exp_pos _
  obtain ⟨Γ₀, hΓ₀, hΓ₀cost⟩ := exists_probabilityAgeCoupling_cost_lt
    η μ₀ ν₀ (ε / Real.exp exponent) (div_pos hε hexp)
  calc
    target ≤ Real.exp exponent * ageCouplingCost η Γ₀ := hbound Γ₀ hΓ₀
    _ ≤ Real.exp exponent *
        (boundedAgeWasserstein η μ₀ ν₀ + ε / Real.exp exponent) :=
      mul_le_mul_of_nonneg_left hΓ₀cost.le hexp.le
    _ = Real.exp exponent * boundedAgeWasserstein η μ₀ ν₀ + ε := by
      field_simp [hexp.ne']

/-- Model-specific global contraction transfer.  The drift inequality is no
longer a premise: it follows from the exact common/excess generator theorem.
The sole stochastic premise is now Dynkin's derivative identity for that
generator together with the coupling-marginal identification. -/
theorem boundedAgeWasserstein_decay_of_nonlinearCouplingDynkin
    (η rho hminus hplus ell chi H T : ℝ) (k : ℕ) (hazard : ℝ → ℝ)
    (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (μ ν : ℝ → Measure ℝ)
    (hμprob : ∀ t, IsProbabilityMeasure (μ t))
    (hνprob : ∀ t, IsProbabilityMeasure (ν t))
    (hT : 0 ≤ T) (hη : 0 ≤ η) (hrho : 0 < rho)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi)
    (hhazard : Continuous hazard) (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hhazardBounds : ∀ a, hazard a ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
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
            hminus chi hplus (feedbackPowerLipschitzCoefficient rho hplus k) ell * t) *
          ageCouplingExpectedCost η P 0 := by
  let Δ := nonlinearPDEContractionMargin (feedbackPower rho k hminus)
    hminus chi hplus (feedbackPowerLipschitzCoefficient rho hplus k) ell
  let D' : ℝ → ℝ := fun t =>
    ∫ p, nonlinearAgeCouplingDrift η hazard
      (feedbackPower rho k (∫ a, hazard a ∂μ t))
      (feedbackPower rho k (∫ b, hazard b ∂ν t)) p.1 p.2
        ∂ageCouplingRealTimeMarginal P t
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) T,
      D' t ≤ -Δ * ageCouplingExpectedCost η P t := by
    intro t ht
    letI : IsProbabilityMeasure (μ t) := hμprob t
    letI : IsProbabilityMeasure (ν t) := hνprob t
    letI : IsProbabilityMeasure (ageCouplingRealTimeMarginal P t) :=
      ageCouplingRealTimeMarginal_isProbability P t
    exact integral_nonlinearAgeCouplingDrift_le_margin η rho hminus hplus ell
      chi H k hazard (μ t) (ν t) (ageCouplingRealTimeMarginal P t) hη hrho
      hhminus hhplus hgap hhazard hhazardBound hhazardBounds hmetric hexcess
      (hcoupling t ⟨ht.1, ht.2.le⟩)
  exact boundedAgeWasserstein_decay_of_couplingDynkin η Δ T P μ ν D' hT hη
    hcoupling hcontinuous hDynkin hbound

/-- Exponential coupling decay transfers to the manuscript's bare hazard
means through the metric-Lipschitz modulus of the hazard. -/
theorem hazardMean_decay_of_couplingDynkin
    (η ell Γ T : ℝ) (hazard : ℝ → ℝ)
    (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (μ ν : ℝ → Measure ℝ) (D' : ℝ → ℝ)
    (hμprob : ∀ t, IsProbabilityMeasure (μ t))
    (hνprob : ∀ t, IsProbabilityMeasure (ν t))
    (hT : 0 ≤ T) (hη : 0 ≤ η) (hell : 0 ≤ ell)
    (hhazard : Continuous hazard) (H : ℝ)
    (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hcoupling : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsAgeCoupling (μ t) (ν t) (ageCouplingRealTimeMarginal P t))
    (hcontinuous : ContinuousOn (ageCouplingExpectedCost η P)
      (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (ageCouplingExpectedCost η P) (D' t) (Set.Ici t) t)
    (hbound : ∀ t ∈ Set.Ico (0 : ℝ) T,
      D' t ≤ -Γ * ageCouplingExpectedCost η P t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      |(∫ a, hazard a ∂μ t) - ∫ a, hazard a ∂ν t| ≤
        ell * Real.exp (-Γ * t) * ageCouplingExpectedCost η P 0 := by
  have hW := boundedAgeWasserstein_decay_of_couplingDynkin η Γ T P μ ν D'
    hT hη hcoupling hcontinuous hderiv hbound
  intro t ht
  letI : IsProbabilityMeasure (μ t) := hμprob t
  letI : IsProbabilityMeasure (ν t) := hνprob t
  have hmean := abs_marginal_hazard_integral_sub_le_boundedAgeWasserstein
    η ell hazard (μ t) (ν t) hη hell hhazard H hhazardBound hmetric
  calc
    |(∫ a, hazard a ∂μ t) - ∫ a, hazard a ∂ν t| ≤
        ell * boundedAgeWasserstein η (μ t) (ν t) := hmean
    _ ≤ ell * (Real.exp (-Γ * t) * ageCouplingExpectedCost η P 0) :=
      mul_le_mul_of_nonneg_left (hW t ht) hell
    _ = ell * Real.exp (-Γ * t) * ageCouplingExpectedCost η P 0 := by ring

/-- The feedback powers converge with the exact manuscript coefficient once
the two hazard means remain in their common bounded interval. -/
theorem feedbackPower_decay_of_couplingDynkin
    (η ell Γ T rho hplus : ℝ) (k : ℕ) (hazard : ℝ → ℝ)
    (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (μ ν : ℝ → Measure ℝ) (D' : ℝ → ℝ)
    (hμprob : ∀ t, IsProbabilityMeasure (μ t))
    (hνprob : ∀ t, IsProbabilityMeasure (ν t))
    (hT : 0 ≤ T) (hη : 0 ≤ η) (hell : 0 ≤ ell) (hrho : 0 < rho)
    (hhazard : Continuous hazard) (H : ℝ)
    (hhazardBound : ∀ a, |hazard a| ≤ H)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hμmean : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ a, hazard a ∂μ t) ∈ Set.Icc (0 : ℝ) hplus)
    (hνmean : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ a, hazard a ∂ν t) ∈ Set.Icc (0 : ℝ) hplus)
    (hcoupling : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsAgeCoupling (μ t) (ν t) (ageCouplingRealTimeMarginal P t))
    (hcontinuous : ContinuousOn (ageCouplingExpectedCost η P)
      (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (ageCouplingExpectedCost η P) (D' t) (Set.Ici t) t)
    (hbound : ∀ t ∈ Set.Ico (0 : ℝ) T,
      D' t ≤ -Γ * ageCouplingExpectedCost η P t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      |feedbackPower rho k (∫ a, hazard a ∂μ t) -
          feedbackPower rho k (∫ a, hazard a ∂ν t)| ≤
        feedbackPowerLipschitzCoefficient rho hplus k * ell *
          Real.exp (-Γ * t) * ageCouplingExpectedCost η P 0 := by
  have hW := boundedAgeWasserstein_decay_of_couplingDynkin η Γ T P μ ν D'
    hT hη hcoupling hcontinuous hderiv hbound
  intro t ht
  letI : IsProbabilityMeasure (μ t) := hμprob t
  letI : IsProbabilityMeasure (ν t) := hνprob t
  have hfeedback :=
    abs_feedbackPower_hazardIntegral_sub_le_boundedAgeWasserstein
      η ell rho hplus k hazard (μ t) (ν t) hη hell hrho hhazard H
      hhazardBound hmetric (hμmean t ht) (hνmean t ht)
  have hcoef : 0 ≤ feedbackPowerLipschitzCoefficient rho hplus k * ell := by
    have hhplus : 0 ≤ hplus := (hμmean t ht).1.trans (hμmean t ht).2
    unfold feedbackPowerLipschitzCoefficient
    positivity
  calc
    |feedbackPower rho k (∫ a, hazard a ∂μ t) -
        feedbackPower rho k (∫ a, hazard a ∂ν t)| ≤
      feedbackPowerLipschitzCoefficient rho hplus k * ell *
        boundedAgeWasserstein η (μ t) (ν t) := hfeedback
    _ ≤ (feedbackPowerLipschitzCoefficient rho hplus k * ell) *
        (Real.exp (-Γ * t) * ageCouplingExpectedCost η P 0) :=
      mul_le_mul_of_nonneg_left (hW t ht) hcoef
    _ = feedbackPowerLipschitzCoefficient rho hplus k * ell *
        Real.exp (-Γ * t) * ageCouplingExpectedCost η P 0 := by ring

end

end Renewal.AgePDE
