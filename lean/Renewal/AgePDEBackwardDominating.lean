import Renewal.AgePDEBackwardGlobal

/-!
# Scalar PDMP--PDE identification with an arbitrary dominating bound

The uniformization bound is an implementation parameter, not part of the
renewal equation.  This module isolates that fact at the level needed by
the common/excess coupling: any nonnegative bound `C` on the feedback
multiplier gives the same characteristic-density marginal.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.AgePDE

noncomputable section

/-- The integrated killing is local to its physical-time interval. -/
theorem backwardAgeKilling_congr_of_eqOn_Icc
    (multiplier₁ multiplier₂ hazard : ℝ → ℝ)
    (age start finish : ℝ) (hstart : start ≤ finish)
    (heq : Set.EqOn multiplier₁ multiplier₂ (Set.Icc start finish)) :
    backwardAgeKilling multiplier₁ hazard age start finish =
      backwardAgeKilling multiplier₂ hazard age start finish := by
  unfold backwardAgeKilling
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hstart] at hr
  dsimp only
  rw [heq hr]

/-- The full backward characteristic observable only uses multiplier values
between its current time and terminal horizon. -/
theorem backwardAgeObservable_congr_of_eqOn_Icc
    (terminal boundary multiplier₁ multiplier₂ hazard : ℝ → ℝ)
    (horizon age time : ℝ) (htime : time ≤ horizon)
    (heq : Set.EqOn multiplier₁ multiplier₂ (Set.Icc time horizon)) :
    backwardAgeObservable terminal boundary multiplier₁ hazard
        horizon age time =
      backwardAgeObservable terminal boundary multiplier₂ hazard
        horizon age time := by
  unfold backwardAgeObservable
  have hkilling :
      backwardAgeKilling multiplier₁ hazard age time horizon =
        backwardAgeKilling multiplier₂ hazard age time horizon :=
    backwardAgeKilling_congr_of_eqOn_Icc multiplier₁ multiplier₂ hazard
      age time horizon htime heq
  rw [hkilling]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le htime] at hr
  have heqr : multiplier₁ r = multiplier₂ r := heq hr
  have hkilling_r :
      backwardAgeKilling multiplier₁ hazard age time r =
        backwardAgeKilling multiplier₂ hazard age time r := by
    apply backwardAgeKilling_congr_of_eqOn_Icc
      multiplier₁ multiplier₂ hazard age time r hr.1
    intro s hs
    exact heq ⟨hs.1, hs.2.trans hr.2⟩
  dsimp only
  rw [heqr, hkilling_r]

/-- Fixed-time scalar real-time marginals are independent of multiplier
values after the observation horizon. -/
theorem scalarAgeRealTimeMarginal_congr_of_multiplier_eqOn
    {T : ℝ} (hT : 0 ≤ T)
    (multiplier₁ multiplier₂ hazard : ℝ → ℝ)
    (hmultiplier₁ : Continuous multiplier₁)
    (hmultiplier₂ : Continuous multiplier₂)
    (hhazard : Continuous hazard)
    (C H : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier₁Bounds : ∀ t,
      multiplier₁ t ∈ Set.Icc (0 : ℝ) C)
    (hmultiplier₂Bounds : ∀ t,
      multiplier₂ t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBounds : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (heq : Set.EqOn multiplier₁ multiplier₂ (Set.Icc (0 : ℝ) T))
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom multiplier₁ hazard C H
          hC hH hmultiplier₁Bounds hhazardBounds
          hmultiplier₁.measurable hhazard.measurable Γ) T =
      scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom multiplier₂ hazard C H
          hC hH hmultiplier₂Bounds hhazardBounds
          hmultiplier₂.measurable hhazard.measurable Γ) T := by
  let Q₁ :=
    scalarAgeRealTimeMarginal
      (scalarAgeRealTimeTrajectoryMeasureFrom multiplier₁ hazard C H
        hC hH hmultiplier₁Bounds hhazardBounds
        hmultiplier₁.measurable hhazard.measurable Γ) T
  let Q₂ :=
    scalarAgeRealTimeMarginal
      (scalarAgeRealTimeTrajectoryMeasureFrom multiplier₂ hazard C H
        hC hH hmultiplier₂Bounds hhazardBounds
        hmultiplier₂.measurable hhazard.measurable Γ) T
  letI : IsProbabilityMeasure
      (scalarAgeRealTimeTrajectoryMeasureFrom multiplier₁ hazard C H
        hC hH hmultiplier₁Bounds hhazardBounds
        hmultiplier₁.measurable hhazard.measurable Γ) :=
    scalarAgeRealTimeTrajectoryMeasureFrom_isProbability
      multiplier₁ hazard C H hC hH hmultiplier₁Bounds hhazardBounds
      hmultiplier₁.measurable hhazard.measurable Γ
  letI : IsProbabilityMeasure
      (scalarAgeRealTimeTrajectoryMeasureFrom multiplier₂ hazard C H
        hC hH hmultiplier₂Bounds hhazardBounds
        hmultiplier₂.measurable hhazard.measurable Γ) :=
    scalarAgeRealTimeTrajectoryMeasureFrom_isProbability
      multiplier₂ hazard C H hC hH hmultiplier₂Bounds hhazardBounds
      hmultiplier₂.measurable hhazard.measurable Γ
  letI : IsProbabilityMeasure Q₁ :=
    scalarAgeRealTimeMarginal_isProbability _ T
  letI : IsProbabilityMeasure Q₂ :=
    scalarAgeRealTimeMarginal_isProbability _ T
  change Q₁ = Q₂
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro terminal
  obtain ⟨R₀, hterminalBound⟩ :=
    terminal.continuous.bounded_above_of_compact_support
      terminal.hasCompactSupport
  obtain ⟨boundary, hboundary₂, _hboundaryUnique⟩ :=
    exists_unique_backwardBoundaryEquation_on_Icc_global hT
      (terminal : ℝ → ℝ) multiplier₂ hazard terminal.continuous
      hmultiplier₂ hhazard C H
      (fun t _ht => hmultiplier₂Bounds t)
      (fun age _hage => hhazardBounds age)
  have hboundary₁ :
      ∀ t : Set.Icc (0 : ℝ) T,
        boundary t =
          backwardAgeObservable terminal (extendMeanPath hT boundary)
            multiplier₁ hazard T 0 t.1 := by
    intro t
    rw [hboundary₂ t]
    symm
    apply backwardAgeObservable_congr_of_eqOn_Icc
      terminal (extendMeanPath hT boundary) multiplier₁ multiplier₂ hazard
      T 0 t.1 t.2.2
    intro r hr
    exact heq ⟨t.2.1.trans hr.1, hr.2⟩
  have hduality₁ :=
    integral_terminal_marginal_eq_initial_backwardObservable hT
      (terminal : ℝ → ℝ) multiplier₁ hazard terminal.continuous
      hmultiplier₁ hhazard boundary C H R₀ hmultiplier₁Bounds
      hhazardBounds hterminalBound hboundary₁ Γ
  have hduality₂ :=
    integral_terminal_marginal_eq_initial_backwardObservable hT
      (terminal : ℝ → ℝ) multiplier₂ hazard terminal.continuous
      hmultiplier₂ hhazard boundary C H R₀ hmultiplier₂Bounds
      hhazardBounds hterminalBound hboundary₂ Γ
  calc
    (∫ age, terminal age ∂Q₁) =
        ∫ age,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) multiplier₁ hazard T age 0 ∂Γ := by
      simpa [Q₁] using hduality₁
    _ = ∫ age,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) multiplier₂ hazard T age 0 ∂Γ := by
      apply integral_congr_ae
      filter_upwards with age
      apply backwardAgeObservable_congr_of_eqOn_Icc
        terminal (extendMeanPath hT boundary) multiplier₁ multiplier₂ hazard
        T age 0 hT
      exact heq
    _ = (∫ age, terminal age ∂Q₂) := by
      simpa [Q₂] using hduality₂.symm

/-- Arbitrary-horizon scalar PDMP--PDE identification when the caller
supplies any valid dominating bound for the feedback multiplier. -/
theorem scalarAgeRealTimeMarginal_eq_densityFromMeanPath_of_dominatingBound
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho C H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hC : 0 ≤ C)
    (hmultiplierBound : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M) :
    scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) hazard C H hC
          ((hhazardBound 0).1.trans (hhazardBound 0).2)
          hmultiplierBound hhazardBound
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable
          (ageDensitySliceMeasure (fun a _time => initial a) 0)) T =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) T := by
  have hH : 0 ≤ H := (hhazardBound 0).1.trans (hhazardBound 0).2
  let Γ : Measure ℝ := ageDensitySliceMeasure (fun a _time => initial a) 0
  have hinitialIntegrable : Integrable initial :=
    hinitial.integrable_of_hasCompactSupport hinitialCompact
  have hinitialSlice :
      IsProbabilityDensitySlice (fun a _time => initial a) 0 := by
    refine ⟨hinitialIntegrable.integrableOn, ?_, ?_⟩
    · intro age _hage
      exact hinitialNonneg age
    · calc
        (∫ age in Set.Ici (0 : ℝ), initial age) = ∫ age : ℝ, initial age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          exact hinitialNegative age
            (lt_of_not_ge fun hage0 => hage hage0)
        _ = 1 := hinitialMass
  letI : IsProbabilityMeasure Γ :=
    ageDensitySliceMeasure_isProbability _ _ hinitialSlice
  let density := densityFromMeanPath hT initial hazard M rho m
  have hdensitySlice : IsProbabilityDensitySlice density T :=
    densityFromMeanPath_isProbabilityDensitySlice hT initial hazard hinitial
      hinitialCompact hinitialNonneg hinitialNegative hinitialMass hhazard M
      B rho H m hrho hM
      (fun age _hage => hhazardBound age) hfixed ⟨hT, le_rfl⟩
  letI : IsProbabilityMeasure (ageDensitySliceMeasure density T) :=
    ageDensitySliceMeasure_isProbability density T hdensitySlice
  let Q : Measure ℝ :=
    scalarAgeRealTimeMarginal
      (scalarAgeRealTimeTrajectoryMeasureFrom
        (meanPathFeedback hT M rho m) hazard C H hC hH
        hmultiplierBound hhazardBound
        (continuous_meanPathFeedback hT M rho m).measurable
        hhazard.measurable Γ) T
  letI : IsProbabilityMeasure
      (scalarAgeRealTimeTrajectoryMeasureFrom
        (meanPathFeedback hT M rho m) hazard C H hC hH
        hmultiplierBound hhazardBound
        (continuous_meanPathFeedback hT M rho m).measurable
        hhazard.measurable Γ) :=
    scalarAgeRealTimeTrajectoryMeasureFrom_isProbability
      (meanPathFeedback hT M rho m) hazard C H hC hH
      hmultiplierBound hhazardBound
      (continuous_meanPathFeedback hT M rho m).measurable
      hhazard.measurable Γ
  letI : IsProbabilityMeasure Q :=
    scalarAgeRealTimeMarginal_isProbability _ T
  change Q = ageDensitySliceMeasure density T
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro terminal
  obtain ⟨R₀, hterminalBound⟩ :=
    terminal.continuous.bounded_above_of_compact_support
      terminal.hasCompactSupport
  obtain ⟨boundary, hboundaryEq, _hboundaryUnique⟩ :=
    exists_unique_backwardBoundaryEquation_on_Icc_global hT
      (terminal : ℝ → ℝ) (meanPathFeedback hT M rho m) hazard
      terminal.continuous (continuous_meanPathFeedback hT M rho m)
      hhazard C H
      (fun t _ht => hmultiplierBound t)
      (fun age _hage => hhazardBound age)
  have hpdmp :=
    integral_terminal_marginal_eq_initial_backwardObservable hT
      (terminal : ℝ → ℝ) (meanPathFeedback hT M rho m) hazard
      terminal.continuous (continuous_meanPathFeedback hT M rho m) hhazard
      boundary C H R₀ hmultiplierBound hhazardBound
      hterminalBound hboundaryEq Γ
  have hdensity :=
    densityFromMeanPath_backward_duality hT initial (terminal : ℝ → ℝ)
      hazard hinitial hinitialCompact hinitialNegative terminal.continuous
      terminal.hasCompactSupport hhazard M rho m hfixed boundary hboundaryEq
  have hinitialMeasure :
      (∫ age,
        backwardAgeObservable (terminal : ℝ → ℝ)
          (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
          hazard T age 0 ∂Γ) =
        ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := by
    exact integral_ageDensitySliceMeasure (fun a _time => initial a) 0
      hinitial.measurable.aemeasurable
      (ae_of_all _ fun age => hinitialNonneg age) _
  have hinitialRestricted :
      (∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age) =
        ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := by
    calc
      (∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age) =
        ∫ age : ℝ,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          have hneg : age < 0 :=
            lt_of_not_ge fun hage0 => hage hage0
          simp [hinitialNegative age hneg]
      _ = ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := by
          apply integral_congr_ae
          filter_upwards with age
          ring
  have hdensityMeasure :
      (∫ age, terminal age ∂ageDensitySliceMeasure density T) =
        ∫ age in Set.Ici (0 : ℝ), terminal age * density age T := by
    exact integral_ageDensitySliceMeasure density T
      hdensitySlice.1.aemeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
        exact hdensitySlice.2.1 age hage) terminal
  calc
    (∫ age, terminal age ∂Q) =
        ∫ age,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 ∂Γ := by
      simpa [Q] using hpdmp
    _ = ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := hinitialMeasure
    _ = ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := hinitialRestricted
    _ = ∫ age in Set.Ici (0 : ℝ), terminal age * density age T :=
      hdensity.symm
    _ = ∫ age, terminal age ∂ageDensitySliceMeasure density T :=
      hdensityMeasure.symm

/-- Integrable-data version with an arbitrary supplied dominating multiplier
bound. -/
theorem
    scalarAgeRealTimeMarginal_eq_densityFromMeanPath_of_integrable_dominatingBound
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho C H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hC : 0 ≤ C)
    (hmultiplierBound : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M) :
    scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) hazard C H hC
          ((hhazardBound 0).1.trans (hhazardBound 0).2)
          hmultiplierBound hhazardBound
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable
          (ageDensitySliceMeasure (fun a _time => initial a) 0)) T =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) T := by
  have hH : 0 ≤ H := (hhazardBound 0).1.trans (hhazardBound 0).2
  let Γ : Measure ℝ := ageDensitySliceMeasure (fun a _time => initial a) 0
  have hinitialSlice :
      IsProbabilityDensitySlice (fun a _time => initial a) 0 := by
    refine ⟨hinitial.integrableOn, ?_, ?_⟩
    · intro age _hage
      exact hinitialNonneg age
    · calc
        (∫ age in Set.Ici (0 : ℝ), initial age) = ∫ age : ℝ, initial age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          exact hinitialNegative age
            (lt_of_not_ge fun hage0 => hage hage0)
        _ = 1 := hinitialMass
  letI : IsProbabilityMeasure Γ :=
    ageDensitySliceMeasure_isProbability _ _ hinitialSlice
  let density := densityFromMeanPath hT initial hazard M rho m
  have hdensitySlice : IsProbabilityDensitySlice density T :=
    densityFromMeanPath_isProbabilityDensitySlice_of_integrable hT initial
      hazard hinitial hinitialNonneg hinitialNegative hinitialMass hhazard M
      B rho H m hrho hM (fun age _hage => hhazardBound age) hfixed
      ⟨hT, le_rfl⟩
  letI : IsProbabilityMeasure (ageDensitySliceMeasure density T) :=
    ageDensitySliceMeasure_isProbability density T hdensitySlice
  let Q : Measure ℝ :=
    scalarAgeRealTimeMarginal
      (scalarAgeRealTimeTrajectoryMeasureFrom
        (meanPathFeedback hT M rho m) hazard C H hC hH
        hmultiplierBound hhazardBound
        (continuous_meanPathFeedback hT M rho m).measurable
        hhazard.measurable Γ) T
  letI : IsProbabilityMeasure
      (scalarAgeRealTimeTrajectoryMeasureFrom
        (meanPathFeedback hT M rho m) hazard C H hC hH
        hmultiplierBound hhazardBound
        (continuous_meanPathFeedback hT M rho m).measurable
        hhazard.measurable Γ) :=
    scalarAgeRealTimeTrajectoryMeasureFrom_isProbability
      (meanPathFeedback hT M rho m) hazard C H hC hH
      hmultiplierBound hhazardBound
      (continuous_meanPathFeedback hT M rho m).measurable
      hhazard.measurable Γ
  letI : IsProbabilityMeasure Q :=
    scalarAgeRealTimeMarginal_isProbability _ T
  change Q = ageDensitySliceMeasure density T
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro terminal
  obtain ⟨R₀, hterminalBound⟩ :=
    terminal.continuous.bounded_above_of_compact_support
      terminal.hasCompactSupport
  obtain ⟨boundary, hboundaryEq, _hboundaryUnique⟩ :=
    exists_unique_backwardBoundaryEquation_on_Icc_global hT
      (terminal : ℝ → ℝ) (meanPathFeedback hT M rho m) hazard
      terminal.continuous (continuous_meanPathFeedback hT M rho m)
      hhazard C H
      (fun t _ht => hmultiplierBound t)
      (fun age _hage => hhazardBound age)
  have hpdmp :=
    integral_terminal_marginal_eq_initial_backwardObservable hT
      (terminal : ℝ → ℝ) (meanPathFeedback hT M rho m) hazard
      terminal.continuous (continuous_meanPathFeedback hT M rho m) hhazard
      boundary C H R₀ hmultiplierBound hhazardBound
      hterminalBound hboundaryEq Γ
  have hdensity :=
    densityFromMeanPath_backward_duality_of_integrable hT initial
      (terminal : ℝ → ℝ) hazard hinitial hinitialNegative
      terminal.continuous terminal.hasCompactSupport hhazard M B rho H m
      hrho hM (fun age _hage => hhazardBound age) hfixed boundary hboundaryEq
  have hinitialMeasure :
      (∫ age,
        backwardAgeObservable (terminal : ℝ → ℝ)
          (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
          hazard T age 0 ∂Γ) =
        ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := by
    exact integral_ageDensitySliceMeasure (fun a _time => initial a) 0
      hinitial.aemeasurable.restrict
      (ae_of_all _ fun age => hinitialNonneg age) _
  have hinitialRestricted :
      (∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age) =
        ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := by
    calc
      (∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age) =
        ∫ age : ℝ,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          have hneg : age < 0 :=
            lt_of_not_ge fun hage0 => hage hage0
          simp [hinitialNegative age hneg]
      _ = ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := by
          apply integral_congr_ae
          filter_upwards with age
          ring
  have hdensityMeasure :
      (∫ age, terminal age ∂ageDensitySliceMeasure density T) =
        ∫ age in Set.Ici (0 : ℝ), terminal age * density age T := by
    exact integral_ageDensitySliceMeasure density T
      hdensitySlice.1.aemeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
        exact hdensitySlice.2.1 age hage) terminal
  calc
    (∫ age, terminal age ∂Q) =
        ∫ age,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 ∂Γ := by
      simpa [Q] using hpdmp
    _ = ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := hinitialMeasure
    _ = ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := hinitialRestricted
    _ = ∫ age in Set.Ici (0 : ℝ), terminal age * density age T :=
      hdensity.symm
    _ = ∫ age, terminal age ∂ageDensitySliceMeasure density T :=
      hdensityMeasure.symm

end

end Renewal.AgePDE
