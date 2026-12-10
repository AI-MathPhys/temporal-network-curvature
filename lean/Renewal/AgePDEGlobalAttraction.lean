import Renewal.AgePDEGlobalContraction
import Renewal.AgePDECouplingMarginal
import Renewal.AgePDEContinuation
import Renewal.AgePDEStationary
import Renewal.AgePDETransportDefinite

/-!
# Global attraction to the stationary renewal law

This module converts the finite-interval Dynkin contraction estimate into a
genuine limit at infinite time.  It also packages the stationary renewal
density as a probability measure, so the limit theorem can be applied with
the explicit stationary nonlinear solution as its second marginal.
-/

open Set MeasureTheory Filter

namespace Renewal.AgePDE

noncomputable section

/-- Probability measure associated with the balanced stationary nonlinear
age density. -/
noncomputable def stationaryRenewalMeasure
    (cumulativeHazard : ℝ → ℝ) (rho : ℝ) : Measure ℝ :=
  StationaryAge.stationaryAgeMeasure
    (StationaryAge.scaledSurvival cumulativeHazard 1) (1 / rho)

theorem stationaryRenewalMeasure_isProbability
    (cumulativeHazard : ℝ → ℝ) (rho : ℝ) (hrho : 0 < rho)
    (hintegrable : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1) :
    IsProbabilityMeasure (stationaryRenewalMeasure cumulativeHazard rho) := by
  unfold stationaryRenewalMeasure
  apply StationaryAge.stationaryAgeMeasure_isProbability
  · exact one_div_pos.mpr hrho
  · intro a _ha
    exact (Real.exp_pos _).le
  · exact hintegrable
  · apply (eq_div_iff hrho.ne').2
    simpa [mul_comm] using hnormalize

/-- The renewal-law measure is exactly the density-slice measure of the
balanced stationary nonlinear density at every physical time. -/
theorem ageDensitySliceMeasure_stationaryRenewalDensity
    (cumulativeHazard : ℝ → ℝ) (rho t : ℝ) (hrho : 0 < rho) :
    ageDensitySliceMeasure (stationaryRenewalDensity cumulativeHazard rho) t =
      stationaryRenewalMeasure cumulativeHazard rho := by
  unfold ageDensitySliceMeasure stationaryRenewalMeasure
  unfold StationaryAge.stationaryAgeMeasure
  apply withDensity_congr_ae
  filter_upwards with age
  congr 1
  unfold stationaryRenewalDensity StationaryAge.stationaryAgeDensity
  field_simp [hrho.ne']

/-- The balanced stationary renewal law, bundled as a probability measure. -/
noncomputable def stationaryRenewalProbabilityMeasure
    (cumulativeHazard : ℝ → ℝ) (rho : ℝ) (hrho : 0 < rho)
    (hintegrable : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1) :
    ProbabilityMeasure ℝ :=
  ⟨stationaryRenewalMeasure cumulativeHazard rho,
    stationaryRenewalMeasure_isProbability cumulativeHazard rho hrho
      hintegrable hnormalize⟩

/-- Exact finite-horizon contraction of an integrable nonlinear
characteristic solution toward the balanced stationary renewal law.  Since
the horizon is arbitrary, this is the physical global-in-time estimate used
in the manuscript. -/
theorem boundedAgeWasserstein_density_to_stationaryRenewal
    {T : ℝ} (hT : 0 ≤ T)
    (initial cumulativeHazard hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a, HasDerivAt cumulativeHazard (hazard a) a)
    (hhazardPositive : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop)
    (hintegrableStationary : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (rho : ℝ) (hrho : 0 < rho)
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1)
    (M : FiniteHorizonMeanPath T)
    (B C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi) (honeC : 1 ≤ C)
    (hcBounds : ∀ t,
      meanPathFeedback hT M rho m t ∈ Set.Icc (0 : ℝ) C)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardBounds : ∀ age, hazard age ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η
        (ageDensitySliceMeasure
          (densityFromMeanPath hT initial hazard M rho m) t)
        (stationaryRenewalMeasure cumulativeHazard rho) ≤
      Real.exp
        (-nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => initial a) 0)
          (stationaryRenewalMeasure cumulativeHazard rho) := by
  let stationaryInitial := stationaryRenewalInitial cumulativeHazard rho
  let stationaryM := stationaryMeanPath T rho
  have hstationaryIntegrable : Integrable stationaryInitial := by
    simpa [stationaryInitial] using
      stationaryRenewalInitial_integrable cumulativeHazard rho
        hintegrableStationary
  have hstationaryNonneg : ∀ x, 0 ≤ stationaryInitial x := by
    intro x
    exact stationaryRenewalInitial_nonneg cumulativeHazard rho hrho.le x
  have hstationaryNegative : ∀ x, x < 0 → stationaryInitial x = 0 := by
    intro x hx
    exact stationaryRenewalInitial_negative cumulativeHazard rho x hx
  have hstationaryMass : (∫ x : ℝ, stationaryInitial x) = 1 := by
    simpa [stationaryInitial] using
      integral_stationaryRenewalInitial cumulativeHazard rho hnormalize
  have hstationaryM :
      IsBoundedNonnegativeMeanPath stationaryM rho := by
    simpa [stationaryM] using stationaryMeanPath_bounded (T := T) hrho.le
  have hhazardBoundZero : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H := by
    intro age
    exact ⟨hhminus.trans (hhazardBounds age).1,
      (le_abs_self (hazard age)).trans (hhazardAbs age)⟩
  have hstationaryFixed :
      IsMeanCharacteristicEquation hT stationaryInitial hazard rho m
        stationaryM := by
    simpa [stationaryInitial, stationaryM] using
      (stationaryMeanPath_meanCharacteristicEquation hT cumulativeHazard
        hazard rho H m hrho hzero hderiv hhazard hhazardPositive htop
        hintegrableStationary hnormalize
        (fun age _hage => hhazardBoundZero age))
  have hstationaryBounds : ∀ t,
      meanPathFeedback hT stationaryM rho m t ∈ Set.Icc (0 : ℝ) C := by
    intro t
    simpa [stationaryM, stationaryMeanPath_feedback hT rho hrho.ne' m t]
      using (show (1 : ℝ) ∈ Set.Icc 0 C from ⟨zero_le_one, honeC⟩)
  have hdecay :=
    boundedAgeWasserstein_density_decay_of_integrable hT initial
      stationaryInitial hazard hinitial hstationaryIntegrable hinitialNonneg
      hstationaryNonneg hinitialNegative hstationaryNegative hinitialMass
      hstationaryMass hhazard M stationaryM B rho rho C H η hminus hplus
      ell chi m hrho hM hstationaryM hC hH hη hhminus hhplus hgap
      hcBounds hstationaryBounds hhazardAbs hhazardBounds hmetric hexcess
      hfixed hstationaryFixed
  have hstationarySlice (t : ℝ) (ht : 0 ≤ t) :
      ageDensitySliceMeasure
          (densityFromMeanPath hT stationaryInitial hazard stationaryM rho m) t =
        stationaryRenewalMeasure cumulativeHazard rho := by
    calc
      ageDensitySliceMeasure
          (densityFromMeanPath hT stationaryInitial hazard stationaryM rho m) t =
        ageDensitySliceMeasure
          (stationaryRenewalDensity cumulativeHazard rho) t := by
            apply ageDensitySliceMeasure_congr_of_eqOn_Ici
            intro age hage
            symm
            simpa [stationaryInitial, stationaryM] using
              (stationaryRenewalDensity_eq_densityFromMeanPath hT
                cumulativeHazard hazard rho m hrho hzero hderiv hhazard
                hhazardPositive htop age t hage ht)
      _ = stationaryRenewalMeasure cumulativeHazard rho :=
        ageDensitySliceMeasure_stationaryRenewalDensity cumulativeHazard rho t
          hrho
  have hstationaryInitialMeasure :
      ageDensitySliceMeasure (fun a _time => stationaryInitial a) 0 =
        stationaryRenewalMeasure cumulativeHazard rho := by
    calc
      ageDensitySliceMeasure (fun a _time => stationaryInitial a) 0 =
        ageDensitySliceMeasure
          (stationaryRenewalDensity cumulativeHazard rho) 0 := by
            apply ageDensitySliceMeasure_congr_of_eqOn_Ici
            intro age hage
            exact stationaryRenewalInitial_eq cumulativeHazard rho age hage
      _ = stationaryRenewalMeasure cumulativeHazard rho :=
        ageDensitySliceMeasure_stationaryRenewalDensity cumulativeHazard rho 0
          hrho
  intro t ht
  have htDecay := hdecay t ht
  rw [hstationarySlice t ht.1, hstationaryInitialMeasure] at htDecay
  exact htDecay

/-- Replacing a density by its physical zero-extension does not change the
associated age measure.  This is the endpoint identity needed when a global
solution is restarted from one characteristic slab to the next. -/
theorem ageDensitySliceMeasure_physicalAgeSlice
    (density : ℝ → ℝ → ℝ) (t s : ℝ) :
    ageDensitySliceMeasure (fun age _time => physicalAgeSlice density t age) s =
      ageDensitySliceMeasure density t := by
  apply ageDensitySliceMeasure_congr_of_eqOn_Ici
  intro age hage
  simp [physicalAgeSlice, hage]

/-- The finite-horizon stationary contraction specialized to a packaged
restart-compatible mild solution.  The feedback bound is obtained directly
from the bound recorded by the solution package. -/
theorem boundedAgeWasserstein_integrableMildSolution_to_stationaryRenewal
    {T : ℝ} (hT : 0 ≤ T)
    (initial cumulativeHazard hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a, HasDerivAt cumulativeHazard (hazard a) a)
    (hhazardPositive : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop)
    (hintegrableStationary : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (rho : ℝ) (hrho : 0 < rho)
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1)
    (density : ℝ → ℝ → ℝ)
    (B C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hsolution : IsIntegrableFiniteHorizonNonlinearMildSolution hT
      initial hazard B rho m density)
    (hfeedbackBound : (B / rho) ^ (m - 1) ≤ C)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi) (honeC : 1 ≤ C)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardBounds : ∀ age, hazard age ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      boundedAgeWasserstein η
        (ageDensitySliceMeasure density t)
        (stationaryRenewalMeasure cumulativeHazard rho) ≤
      Real.exp
        (-nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => initial a) 0)
          (stationaryRenewalMeasure cumulativeHazard rho) := by
  obtain ⟨M, hM, hfixed, hdensity, _hclosure, _hslices⟩ := hsolution
  subst density
  apply boundedAgeWasserstein_density_to_stationaryRenewal hT initial
    cumulativeHazard hazard hinitial hinitialNonneg hinitialNegative hinitialMass
    hhazard hzero hderiv hhazardPositive htop hintegrableStationary rho hrho
    hnormalize M B C H η hminus hplus ell chi m hM hC hH hη hhminus hhplus
    hgap honeC
  · intro t
    exact ⟨meanPathFeedback_nonneg hT m hrho hM t,
      (meanPathFeedback_le hT m hrho hM t).trans hfeedbackBound⟩
  · exact hhazardAbs
  · exact hhazardBounds
  · exact hmetric
  · exact hexcess
  · exact hfixed

/-- Exact local contraction between two packaged restart-compatible mild
solutions. -/
theorem boundedAgeWasserstein_integrableMildSolutions_decay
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
    (hhazardBounds : ∀ age, hazard age ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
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
  apply boundedAgeWasserstein_density_decay_of_integrable hT initialμ initialν
    hazard hinitialμ hinitialν hinitialμNonneg hinitialνNonneg
    hinitialμNegative hinitialνNegative hinitialμMass hinitialνMass hhazard
    Mμ Mν Bμ Bν rho C H η hminus hplus ell chi m hrho hMμ hMν hC hH hη
    hhminus hhplus hgap
  · intro t
    exact ⟨meanPathFeedback_nonneg hT m hrho hMμ t,
      (meanPathFeedback_le hT m hrho hMμ t).trans hfeedbackBoundμ⟩
  · intro t
    exact ⟨meanPathFeedback_nonneg hT m hrho hMν t,
      (meanPathFeedback_le hT m hrho hMν t).trans hfeedbackBoundν⟩
  · exact hhazardAbs
  · exact hhazardBounds
  · exact hmetric
  · exact hexcess
  · exact hfixedμ
  · exact hfixedν

/-- Initial datum read by the `n`th member of a restart atlas. -/
noncomputable def slabStartDensity (initial : ℝ → ℝ) (δ : ℝ)
    (slabs : ℕ → ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => initial
  | n + 1 => physicalAgeSlice (slabs n) δ

theorem slabStartDensity_solution
    {δ : ℝ} (hδ : 0 ≤ δ) (initial hazard : ℝ → ℝ)
    (B rho : ℝ) (m : ℕ) (slabs : ℕ → ℝ → ℝ → ℝ)
    (hbase : IsIntegrableFiniteHorizonNonlinearMildSolution hδ
      initial hazard B rho m (slabs 0))
    (hstep : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ
        (physicalAgeSlice (slabs n) δ) hazard B rho m (slabs (n + 1))) :
    ∀ n,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ
        (slabStartDensity initial δ slabs n) hazard B rho m (slabs n) := by
  intro n
  cases n with
  | zero => simpa [slabStartDensity] using hbase
  | succ n => simpa [slabStartDensity] using hstep n

theorem slabStartDensity_probabilityData
    {δ : ℝ} (hδ : 0 ≤ δ) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (B rho : ℝ) (m : ℕ) (slabs : ℕ → ℝ → ℝ → ℝ)
    (hbase : IsIntegrableFiniteHorizonNonlinearMildSolution hδ
      initial hazard B rho m (slabs 0))
    (hstep : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ
        (physicalAgeSlice (slabs n) δ) hazard B rho m (slabs (n + 1))) :
    ∀ n,
      Integrable (slabStartDensity initial δ slabs n) ∧
      (∀ x, 0 ≤ slabStartDensity initial δ slabs n x) ∧
      (∀ x, x < 0 → slabStartDensity initial δ slabs n x = 0) ∧
      (∫ x : ℝ, slabStartDensity initial δ slabs n x) = 1 := by
  let start := slabStartDensity initial δ slabs
  have hsolution := slabStartDensity_solution hδ initial hazard B rho m slabs
    hbase hstep
  intro n
  cases n with
  | zero =>
      exact ⟨by simpa [start, slabStartDensity] using hinitial,
        by simpa [start, slabStartDensity] using hinitialNonneg,
        by simpa [start, slabStartDensity] using hinitialNegative,
        by simpa [start, slabStartDensity] using hinitialMass⟩
  | succ n =>
      have hslice : IsProbabilityDensitySlice (slabs n) δ :=
        (hsolution n).choose_spec.2.2.2.2 δ ⟨hδ, le_rfl⟩
      exact ⟨by
          simpa [start, slabStartDensity] using
            physicalAgeSlice_integrable hslice,
        by
          intro x
          simpa [start, slabStartDensity] using
            physicalAgeSlice_nonneg (age := x) hslice,
        by
          intro x hx
          simpa [start, slabStartDensity] using
            physicalAgeSlice_eq_zero_of_neg (age := x) hslice hx,
        by
          simpa [start, slabStartDensity] using
            integral_physicalAgeSlice_eq_one hslice⟩

/-- Iteration of a one-slab exponential estimate. -/
theorem iterated_exp_decay
    (D : ℕ → ℝ) (Delta δ : ℝ)
    (hstep : ∀ n, D (n + 1) ≤ Real.exp (-Delta * δ) * D n) :
    ∀ n, D n ≤ Real.exp (-Delta * ((n : ℝ) * δ)) * D 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        D (n + 1) ≤ Real.exp (-Delta * δ) * D n := hstep n
        _ ≤ Real.exp (-Delta * δ) *
              (Real.exp (-Delta * ((n : ℝ) * δ)) * D 0) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (-Delta * (((n + 1 : ℕ) : ℝ) * δ)) * D 0 := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 1
          push_cast
          ring_nf

/-- Exact all-time Wasserstein contraction between any two global
restart-compatible characteristic solutions.  This is the pairwise form of
the manuscript's nonlinear age-PDE contraction theorem. -/
theorem boundedAgeWasserstein_gluedSlabDensities_decay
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
    (hhazardBounds : ∀ age, hazard age ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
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
  let Delta := nonlinearPDEContractionMargin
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
      Real.exp (-Delta * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => startμ n a) 0)
          (ageDensitySliceMeasure (fun a _time => startν n a) 0) := by
    intro n t ht
    simpa [Delta, startμ, startν] using
      boundedAgeWasserstein_integrableMildSolutions_decay hδ.le
        (startμ n) (startν n) hazard (hdataμ n).1 (hdataν n).1
        (hdataμ n).2.1 (hdataν n).2.1 (hdataμ n).2.2.1
        (hdataν n).2.2.1 (hdataμ n).2.2.2 (hdataν n).2.2.2 hhazard
        (slabsμ n) (slabsν n) Bμ Bν rho C H η hminus hplus ell chi m hrho
        (hsolutionμ n) (hsolutionν n) hfeedbackBoundμ hfeedbackBoundν hC hH
        hη hhminus hhplus hgap hhazardAbs hhazardBounds hmetric hexcess t ht
  let D : ℕ → ℝ := fun n =>
    boundedAgeWasserstein η
      (ageDensitySliceMeasure (fun a _time => startμ n a) 0)
      (ageDensitySliceMeasure (fun a _time => startν n a) 0)
  have hstepD : ∀ n, D (n + 1) ≤ Real.exp (-Delta * δ) * D n := by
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
  have hprefix := iterated_exp_decay D Delta δ hstepD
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
      Real.exp (-Delta * r) * D n := by
        simpa [D] using hcurrent
    _ ≤ Real.exp (-Delta * r) *
        (Real.exp (-Delta * ((n : ℝ) * δ)) * D 0) :=
      mul_le_mul_of_nonneg_left (hprefix n) (Real.exp_pos _).le
    _ = Real.exp (-Delta * t) *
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

/-- The Wasserstein estimate immediately entails the manuscript's hazard
mean and feedback-multiplier estimates.  This measure-level formulation
applies in particular to every pair of glued density slices above. -/
theorem wasserstein_decay_mean_feedback_package
    (mu nu mu0 nu0 : Measure ℝ)
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    [IsProbabilityMeasure mu0] [IsProbabilityMeasure nu0]
    (hazard : ℝ → ℝ)
    (eta ell rho hplus H Delta t : ℝ) (k : ℕ)
    (heta : 0 ≤ eta) (hell : 0 ≤ ell) (hrho : 0 < rho)
    (hhazard : Continuous hazard)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hmetric : HazardMetricLipschitz eta ell hazard)
    (hmuMean : (∫ age, hazard age ∂mu) ∈ Set.Icc (0 : ℝ) hplus)
    (hnuMean : (∫ age, hazard age ∂nu) ∈ Set.Icc (0 : ℝ) hplus)
    (hdecay : boundedAgeWasserstein eta mu nu ≤
      Real.exp (-Delta * t) * boundedAgeWasserstein eta mu0 nu0) :
    |(∫ age, hazard age ∂mu) - ∫ age, hazard age ∂nu| ≤
        ell * Real.exp (-Delta * t) *
          boundedAgeWasserstein eta mu0 nu0 ∧
      |feedbackPower rho k (∫ age, hazard age ∂mu) -
          feedbackPower rho k (∫ age, hazard age ∂nu)| ≤
        feedbackPowerLipschitzCoefficient rho hplus k * ell *
          Real.exp (-Delta * t) *
          boundedAgeWasserstein eta mu0 nu0 := by
  have hmean :=
    abs_marginal_hazard_integral_sub_le_boundedAgeWasserstein
      eta ell hazard mu nu heta hell hhazard H hhazardAbs hmetric
  have hfeedback :=
    abs_feedbackPower_hazardIntegral_sub_le_boundedAgeWasserstein
      eta ell rho hplus k hazard mu nu heta hell hrho hhazard H hhazardAbs
      hmetric hmuMean hnuMean
  constructor
  · exact hmean.trans (by
      have := mul_le_mul_of_nonneg_left hdecay hell
      simpa [mul_assoc] using this)
  · have hcoef :
        0 ≤ feedbackPowerLipschitzCoefficient rho hplus k * ell := by
      have hhplus : 0 ≤ hplus := hmuMean.1.trans hmuMean.2
      unfold feedbackPowerLipschitzCoefficient
      positivity
    exact hfeedback.trans (by
      have := mul_le_mul_of_nonneg_left hdecay hcoef
      simpa [mul_assoc] using this)

/-- Exponential attraction for the actual all-time density obtained by
gluing the unique restart atlas.  The proof iterates the exact local
Wasserstein estimate across completed slabs and applies it once more on the
current partial slab. -/
theorem boundedAgeWasserstein_gluedSlabDensity_to_stationaryRenewal
    {δ : ℝ} (hδ : 0 < δ)
    (initial cumulativeHazard hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a, HasDerivAt cumulativeHazard (hazard a) a)
    (hhazardPositive : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop)
    (hintegrableStationary : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (rho : ℝ) (hrho : 0 < rho)
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1)
    (slabs : ℕ → ℝ → ℝ → ℝ)
    (B C H η hminus hplus ell chi : ℝ) (m : ℕ)
    (hbase : IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
      initial hazard B rho m (slabs 0))
    (hstep : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
        (physicalAgeSlice (slabs n) δ) hazard B rho m (slabs (n + 1)))
    (hfeedbackBound : (B / rho) ^ (m - 1) ≤ C)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hhminus : 0 ≤ hminus) (hhplus : 0 ≤ hplus)
    (hgap : 0 ≤ hminus - chi) (honeC : 1 ≤ C)
    (hhazardAbs : ∀ age, |hazard age| ≤ H)
    (hhazardBounds : ∀ age, hazard age ∈ Set.Icc hminus hplus)
    (hmetric : HazardMetricLipschitz η ell hazard)
    (hexcess : ∀ a b, positiveResetExcess η hazard a b ≤
      chi * boundedAgeCost η a b) :
    ∀ t, 0 ≤ t →
      boundedAgeWasserstein η
        (ageDensitySliceMeasure (gluedSlabDensity δ slabs) t)
        (stationaryRenewalMeasure cumulativeHazard rho) ≤
      Real.exp
        (-nonlinearPDEContractionMargin (feedbackPower rho (m - 1) hminus)
          hminus chi hplus
          (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => initial a) 0)
          (stationaryRenewalMeasure cumulativeHazard rho) := by
  let Δ := nonlinearPDEContractionMargin
    (feedbackPower rho (m - 1) hminus) hminus chi hplus
    (feedbackPowerLipschitzCoefficient rho hplus (m - 1)) ell
  let stationary := stationaryRenewalMeasure cumulativeHazard rho
  let start := slabStartDensity initial δ slabs
  have hsolution : ∀ n,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
        (start n) hazard B rho m (slabs n) := by
    intro n
    cases n with
    | zero => simpa [start, slabStartDensity] using hbase
    | succ n => simpa [start, slabStartDensity] using hstep n
  have hstartData : ∀ n,
      Integrable (start n) ∧
      (∀ x, 0 ≤ start n x) ∧
      (∀ x, x < 0 → start n x = 0) ∧
      (∫ x : ℝ, start n x) = 1 := by
    intro n
    cases n with
    | zero =>
        exact ⟨by simpa [start, slabStartDensity] using hinitial,
          by simpa [start, slabStartDensity] using hinitialNonneg,
          by simpa [start, slabStartDensity] using hinitialNegative,
          by simpa [start, slabStartDensity] using hinitialMass⟩
    | succ n =>
        have hslice : IsProbabilityDensitySlice (slabs n) δ :=
          (hsolution n).choose_spec.2.2.2.2 δ ⟨hδ.le, le_rfl⟩
        exact ⟨by
            simpa [start, slabStartDensity] using
              physicalAgeSlice_integrable hslice,
          by
            intro x
            simpa [start, slabStartDensity] using
              physicalAgeSlice_nonneg (age := x) hslice,
          by
            intro x hx
            simpa [start, slabStartDensity] using
              physicalAgeSlice_eq_zero_of_neg (age := x) hslice hx,
          by
            simpa [start, slabStartDensity] using
              integral_physicalAgeSlice_eq_one hslice⟩
  have hlocal : ∀ n t, t ∈ Set.Icc (0 : ℝ) δ →
      boundedAgeWasserstein η
        (ageDensitySliceMeasure (slabs n) t) stationary ≤
      Real.exp (-Δ * t) *
        boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => start n a) 0) stationary := by
    intro n t ht
    simpa [Δ, stationary] using
      boundedAgeWasserstein_integrableMildSolution_to_stationaryRenewal hδ.le
        (start n) cumulativeHazard hazard (hstartData n).1
        (hstartData n).2.1 (hstartData n).2.2.1 (hstartData n).2.2.2
        hhazard hzero hderiv hhazardPositive htop hintegrableStationary rho hrho
        hnormalize (slabs n) B C H η hminus hplus ell chi m (hsolution n)
        hfeedbackBound hC hH hη hhminus hhplus hgap honeC hhazardAbs
        hhazardBounds hmetric hexcess t ht
  have hstartMeasureSucc (n : ℕ) :
      ageDensitySliceMeasure (fun a _time => start (n + 1) a) 0 =
        ageDensitySliceMeasure (slabs n) δ := by
    simpa [start, slabStartDensity] using
      ageDensitySliceMeasure_physicalAgeSlice (slabs n) δ 0
  have hstartDecay : ∀ n,
      boundedAgeWasserstein η
          (ageDensitySliceMeasure (fun a _time => start n a) 0) stationary ≤
        Real.exp (-Δ * ((n : ℝ) * δ)) *
          boundedAgeWasserstein η
            (ageDensitySliceMeasure (fun a _time => initial a) 0) stationary := by
    intro n
    induction n with
    | zero =>
        simp [start, slabStartDensity]
    | succ n ih =>
        rw [hstartMeasureSucc n]
        calc
          boundedAgeWasserstein η (ageDensitySliceMeasure (slabs n) δ)
              stationary ≤
              Real.exp (-Δ * δ) *
                boundedAgeWasserstein η
                  (ageDensitySliceMeasure (fun a _time => start n a) 0)
                  stationary :=
            hlocal n δ ⟨hδ.le, le_rfl⟩
          _ ≤ Real.exp (-Δ * δ) *
                (Real.exp (-Δ * ((n : ℝ) * δ)) *
                  boundedAgeWasserstein η
                    (ageDensitySliceMeasure (fun a _time => initial a) 0)
                    stationary) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
          _ = Real.exp (-Δ * (((n + 1 : ℕ) : ℝ) * δ)) *
                boundedAgeWasserstein η
                  (ageDensitySliceMeasure (fun a _time => initial a) 0)
                  stationary := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 1
            push_cast
            ring_nf
  intro t ht
  let n := slabIndex δ t
  let r := slabRemainder δ t
  have hr : r ∈ Set.Icc (0 : ℝ) δ :=
    ⟨(slabRemainder_mem_Ico hδ ht).1,
      (slabRemainder_mem_Ico hδ ht).2.le⟩
  have hcurrent := hlocal n r hr
  have hprefix := hstartDecay n
  have hmeasure :
      ageDensitySliceMeasure (gluedSlabDensity δ slabs) t =
        ageDensitySliceMeasure (slabs n) r := by
    apply ageDensitySliceMeasure_congr_of_eqOn_Ici
    intro age _hage
    rfl
  rw [hmeasure]
  calc
    boundedAgeWasserstein η (ageDensitySliceMeasure (slabs n) r) stationary ≤
        Real.exp (-Δ * r) *
          boundedAgeWasserstein η
            (ageDensitySliceMeasure (fun a _time => start n a) 0) stationary :=
      hcurrent
    _ ≤ Real.exp (-Δ * r) *
          (Real.exp (-Δ * ((n : ℝ) * δ)) *
            boundedAgeWasserstein η
              (ageDensitySliceMeasure (fun a _time => initial a) 0)
              stationary) :=
      mul_le_mul_of_nonneg_left hprefix (Real.exp_pos _).le
    _ = Real.exp (-Δ * t) *
          boundedAgeWasserstein η
            (ageDensitySliceMeasure (fun a _time => initial a) 0)
            stationary := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 1
      have htDecomp := slabIndex_decomposition δ t
      change t = (n : ℝ) * δ + r at htDecomp
      rw [htDecomp]
      ring_nf

/-- Any nonnegative quantity bounded by a positive-rate exponential tends to
zero.  This is the analytic final step of the coupling argument. -/
theorem tendsto_zero_of_nonneg_of_le_exp_decay
    (quantity : ℝ → ℝ) (Delta C : ℝ)
    (hDelta : 0 < Delta)
    (hnonneg : ∀ t, 0 ≤ quantity t)
    (hbound : ∀ t, 0 ≤ t → quantity t ≤ Real.exp (-Delta * t) * C) :
    Tendsto quantity atTop (nhds 0) := by
  have hupper : Tendsto (fun t : ℝ => Real.exp (-Delta * t) * C)
      atTop (nhds 0) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (-Delta * t))
        atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hDelta))
    simpa using hexp.mul_const C
  apply squeeze_zero' (Eventually.of_forall hnonneg)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hbound t ht
  · exact hupper

/-- An exponential estimate known on physical times is enough for an
infinite-time limit; no behavior at negative times is needed. -/
theorem tendsto_zero_of_eventually_nonneg_of_physical_exp_decay
    (quantity : ℝ → ℝ) (Delta C : ℝ)
    (hDelta : 0 < Delta)
    (hnonneg : ∀ t, 0 ≤ t → 0 ≤ quantity t)
    (hbound : ∀ t, 0 ≤ t →
      quantity t ≤ Real.exp (-Delta * t) * C) :
    Tendsto quantity atTop (nhds 0) := by
  have hupper : Tendsto (fun t : ℝ => Real.exp (-Delta * t) * C)
      atTop (nhds 0) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (-Delta * t))
        atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hDelta))
    simpa using hexp.mul_const C
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hnonneg t ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hbound t ht
  · exact hupper

/-- Global attraction follows immediately from the all-time slab estimate.
This formulation isolates the two facts supplied by the construction:
probability normalization of every physical slice and the exact exponential
bound proved above. -/
theorem gluedSlabDensity_boundedAgeWasserstein_tendsto_stationaryRenewal
    {δ : ℝ}
    (initial cumulativeHazard : ℝ → ℝ) (rho η Delta : ℝ)
    (slabs : ℕ → ℝ → ℝ → ℝ)
    (hstationaryProbability :
      IsProbabilityMeasure (stationaryRenewalMeasure cumulativeHazard rho))
    (hslices : ∀ t, 0 ≤ t →
      IsProbabilityDensitySlice (gluedSlabDensity δ slabs) t)
    (hη : 0 ≤ η) (hDelta : 0 < Delta)
    (hdecay : ∀ t, 0 ≤ t →
      boundedAgeWasserstein η
          (ageDensitySliceMeasure (gluedSlabDensity δ slabs) t)
          (stationaryRenewalMeasure cumulativeHazard rho) ≤
        Real.exp (-Delta * t) *
          boundedAgeWasserstein η
            (ageDensitySliceMeasure (fun a _time => initial a) 0)
            (stationaryRenewalMeasure cumulativeHazard rho)) :
    Tendsto
      (fun t => boundedAgeWasserstein η
        (ageDensitySliceMeasure (gluedSlabDensity δ slabs) t)
        (stationaryRenewalMeasure cumulativeHazard rho))
      atTop (nhds 0) := by
  letI : IsProbabilityMeasure (stationaryRenewalMeasure cumulativeHazard rho) :=
    hstationaryProbability
  apply tendsto_zero_of_eventually_nonneg_of_physical_exp_decay
    (fun t => boundedAgeWasserstein η
      (ageDensitySliceMeasure (gluedSlabDensity δ slabs) t)
      (stationaryRenewalMeasure cumulativeHazard rho))
    Delta
    (boundedAgeWasserstein η
      (ageDensitySliceMeasure (fun a _time => initial a) 0)
      (stationaryRenewalMeasure cumulativeHazard rho))
    hDelta
  · intro t ht
    letI : IsProbabilityMeasure
        (ageDensitySliceMeasure (gluedSlabDensity δ slabs) t) :=
      ageDensitySliceMeasure_isProbability _ _ (hslices t ht)
    exact boundedAgeWasserstein_nonneg η _ _ hη
  · exact hdecay

/-- The integral Dynkin theorem for the constructed common/excess process
gives infinite-time synchronization directly.  This is the physical-time
counterpart of `coordinateMarginals_boundedAgeWasserstein_tendsto_zero`, but
does not assume continuity or a pointwise Dynkin derivative. -/
theorem coordinateMarginals_boundedAgeWasserstein_tendsto_zero_of_integralDynkin
    (η Δ : ℝ) (cμ cν hazard : ℝ → ℝ) (C H : ℝ)
    (hη : 0 ≤ η) (hΔ : 0 < Δ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcμBounds : ∀ t, 0 ≤ cμ t ∧ cμ t ≤ C)
    (hcνBounds : ∀ t, 0 ≤ cν t ∧ cν t ≤ C)
    (hhazardBounds : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hcμ : Continuous cμ) (hcν : Continuous cν)
    (hhazard : Continuous hazard) (Γ₀ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure Γ₀]
    (hbound : ∀ t, 0 ≤ t →
      (∫ ages, nonlinearAgeCouplingDrift η hazard (cμ t) (cν t)
          ages.1 ages.2
        ∂ageCouplingRealTimeMarginal
          (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
            hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ₀) t) ≤
        -Δ * ageCouplingExpectedCost η
          (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
            hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ₀) t) :
    Tendsto
      (fun t => boundedAgeWasserstein η
        (ageCouplingFirstMarginal
          (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
            hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ₀) t)
        (ageCouplingSecondMarginal
          (ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
            hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ₀) t))
      atTop (nhds 0) := by
  let Q := ageCouplingRealTimeTrajectoryMeasureFrom cμ cν hazard C H hC hH
    hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ₀
  letI : IsProbabilityMeasure Q :=
    ageCouplingRealTimeTrajectoryMeasureFrom_isProbability cμ cν hazard C H hC hH
      hcμBounds hcνBounds hhazardBounds hcμ hcν hhazard Γ₀
  have hdecay : ∀ t, 0 ≤ t →
      boundedAgeWasserstein η (ageCouplingFirstMarginal Q t)
          (ageCouplingSecondMarginal Q t) ≤
        Real.exp (-Δ * t) * ageCouplingCost η Γ₀ := by
    intro t ht
    have hcost := ageCouplingExpectedCost_decay_of_integralDynkin η Δ cμ cν
      hazard C H t hη hC hH hcμBounds hcνBounds hhazardBounds hcμ hcν
      hhazard Γ₀ (fun s hs => hbound s hs.1)
    exact (boundedAgeWasserstein_le_ageCouplingExpectedCost η Q _ _ t hη
      (ageCouplingRealTimeMarginal_isAgeCoupling Q t)).trans (by
        simpa [Q] using hcost t ⟨ht, le_rfl⟩)
  apply tendsto_zero_of_nonneg_of_le_exp_decay
    (fun t => boundedAgeWasserstein η (ageCouplingFirstMarginal Q t)
      (ageCouplingSecondMarginal Q t)) Δ (ageCouplingCost η Γ₀) hΔ
  · intro t
    letI : IsProbabilityMeasure (ageCouplingFirstMarginal Q t) :=
      ageCouplingFirstMarginal_isProbability Q t
    letI : IsProbabilityMeasure (ageCouplingSecondMarginal Q t) :=
      ageCouplingSecondMarginal_isProbability Q t
    exact boundedAgeWasserstein_nonneg η _ _ hη
  · exact hdecay

/-- A global real-time coupling satisfying the Dynkin drift inequality gives
actual convergence of its two marginals in the bounded age transportation
cost.  No optimal coupling or compactness argument is required. -/
theorem boundedAgeWasserstein_tendsto_zero_of_globalCouplingDynkin
    (eta Gamma : ℝ)
    (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (mu nu : ℝ → Measure ℝ) (D' : ℝ → ℝ)
    (hmuProb : ∀ t, IsProbabilityMeasure (mu t))
    (hnuProb : ∀ t, IsProbabilityMeasure (nu t))
    (heta : 0 ≤ eta) (hGamma : 0 < Gamma)
    (hcoupling : ∀ t, 0 ≤ t →
      IsAgeCoupling (mu t) (nu t) (ageCouplingRealTimeMarginal P t))
    (hcontinuous : Continuous (ageCouplingExpectedCost eta P))
    (hderiv : ∀ t, 0 ≤ t →
      HasDerivWithinAt (ageCouplingExpectedCost eta P) (D' t) (Set.Ici t) t)
    (hbound : ∀ t, 0 ≤ t →
      D' t ≤ -Gamma * ageCouplingExpectedCost eta P t) :
    Tendsto (fun t => boundedAgeWasserstein eta (mu t) (nu t))
      atTop (nhds 0) := by
  have hdecay : ∀ t, 0 ≤ t →
      boundedAgeWasserstein eta (mu t) (nu t) ≤
        Real.exp (-Gamma * t) * ageCouplingExpectedCost eta P 0 := by
    intro t ht
    have hfinite := boundedAgeWasserstein_decay_of_couplingDynkin
      eta Gamma t P mu nu D' ht heta
      (fun s hs => hcoupling s hs.1)
      hcontinuous.continuousOn
      (fun s hs => hderiv s hs.1)
      (fun s hs => hbound s hs.1)
    exact hfinite t ⟨ht, le_rfl⟩
  apply tendsto_zero_of_nonneg_of_le_exp_decay
    (fun t => boundedAgeWasserstein eta (mu t) (nu t)) Gamma
      (ageCouplingExpectedCost eta P 0) hGamma
  · intro t
    letI : IsProbabilityMeasure (mu t) := hmuProb t
    letI : IsProbabilityMeasure (nu t) := hnuProb t
    exact boundedAgeWasserstein_nonneg eta (mu t) (nu t) heta
  · exact hdecay

/-- For a constructed real-time coupling, the coupling condition in the
global attraction theorem is automatic: the two laws are its coordinate
marginals. Thus only the analytic Dynkin drift identity remains to be
verified for exponential synchronization. -/
theorem coordinateMarginals_boundedAgeWasserstein_tendsto_zero
    (eta Gamma : ℝ)
    (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (D' : ℝ → ℝ) (heta : 0 ≤ eta) (hGamma : 0 < Gamma)
    (hcontinuous : Continuous (ageCouplingExpectedCost eta P))
    (hderiv : ∀ t, 0 ≤ t →
      HasDerivWithinAt (ageCouplingExpectedCost eta P) (D' t) (Set.Ici t) t)
    (hbound : ∀ t, 0 ≤ t →
      D' t ≤ -Gamma * ageCouplingExpectedCost eta P t) :
    Tendsto
      (fun t => boundedAgeWasserstein eta (ageCouplingFirstMarginal P t)
        (ageCouplingSecondMarginal P t))
      atTop (nhds 0) := by
  exact boundedAgeWasserstein_tendsto_zero_of_globalCouplingDynkin
    eta Gamma P (ageCouplingFirstMarginal P) (ageCouplingSecondMarginal P)
      D' (fun t => ageCouplingFirstMarginal_isProbability P t)
      (fun t => ageCouplingSecondMarginal_isProbability P t) heta hGamma
      (fun t _ht => ageCouplingRealTimeMarginal_isAgeCoupling P t)
      hcontinuous hderiv hbound

/-- Specialization of global coupling convergence to the explicit stationary
renewal measure. -/
theorem boundedAgeWasserstein_tendsto_stationaryRenewalMeasure
    (cumulativeHazard : ℝ → ℝ) (rho eta Gamma : ℝ)
    (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (mu : ℝ → Measure ℝ) (D' : ℝ → ℝ)
    (hrho : 0 < rho)
    (hintegrable : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1)
    (hmuProb : ∀ t, IsProbabilityMeasure (mu t))
    (heta : 0 ≤ eta) (hGamma : 0 < Gamma)
    (hcoupling : ∀ t, 0 ≤ t →
      IsAgeCoupling (mu t) (stationaryRenewalMeasure cumulativeHazard rho)
        (ageCouplingRealTimeMarginal P t))
    (hcontinuous : Continuous (ageCouplingExpectedCost eta P))
    (hderiv : ∀ t, 0 ≤ t →
      HasDerivWithinAt (ageCouplingExpectedCost eta P) (D' t) (Set.Ici t) t)
    (hbound : ∀ t, 0 ≤ t →
      D' t ≤ -Gamma * ageCouplingExpectedCost eta P t) :
    Tendsto
      (fun t => boundedAgeWasserstein eta (mu t)
        (stationaryRenewalMeasure cumulativeHazard rho))
      atTop (nhds 0) := by
  letI : IsProbabilityMeasure (stationaryRenewalMeasure cumulativeHazard rho) :=
    stationaryRenewalMeasure_isProbability cumulativeHazard rho hrho
      hintegrable hnormalize
  exact boundedAgeWasserstein_tendsto_zero_of_globalCouplingDynkin eta Gamma P
    mu (fun _ => stationaryRenewalMeasure cumulativeHazard rho) D' hmuProb
    (fun _ => inferInstance) heta hGamma hcoupling hcontinuous hderiv hbound

/-- A strict stationary self-contraction forces equality of the two laws.
This upgrades uniqueness "in transportation cost" to literal measure
equality using definiteness of the bounded age Wasserstein metric. -/
theorem eq_of_boundedAgeWasserstein_strict_self_contraction
    (eta Delta : ℝ) (mu nu : Measure ℝ)
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (heta : 0 < eta) (hDelta : 0 < Delta)
    (hcontract : ∀ t, 0 ≤ t →
      boundedAgeWasserstein eta mu nu ≤
        Real.exp (-Delta * t) * boundedAgeWasserstein eta mu nu) :
    mu = nu := by
  let W := boundedAgeWasserstein eta mu nu
  have hW0 : 0 ≤ W := boundedAgeWasserstein_nonneg eta mu nu heta.le
  have hone := hcontract 1 zero_le_one
  have hexp : Real.exp (-Delta) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hWzero : W = 0 := by
    by_contra hne
    have hWpos : 0 < W := lt_of_le_of_ne hW0 (Ne.symm hne)
    change W ≤ Real.exp (-Delta * 1) * W at hone
    rw [mul_one] at hone
    nlinarith
  exact (boundedAgeWasserstein_eq_zero_iff eta mu nu heta).mp hWzero

/-- Uniqueness of the stationary probability law in the global slabwise
characteristic class.  A stationary trajectory subject to the proved
all-time contraction estimate must coincide literally with the explicit
renewal measure. -/
theorem stationaryRenewalMeasure_unique_of_gluedSlabContraction
    {δ : ℝ} (initial cumulativeHazard : ℝ → ℝ) (rho eta Delta : ℝ)
    (slabs : ℕ → ℝ → ℝ → ℝ) (mu : Measure ℝ)
    [IsProbabilityMeasure mu]
    [IsProbabilityMeasure (stationaryRenewalMeasure cumulativeHazard rho)]
    (heta : 0 < eta) (hDelta : 0 < Delta)
    (hinitial : ageDensitySliceMeasure (fun a _time => initial a) 0 = mu)
    (hstationary : ∀ t, 0 ≤ t →
      ageDensitySliceMeasure (gluedSlabDensity δ slabs) t = mu)
    (hdecay : ∀ t, 0 ≤ t →
      boundedAgeWasserstein eta
          (ageDensitySliceMeasure (gluedSlabDensity δ slabs) t)
          (stationaryRenewalMeasure cumulativeHazard rho) ≤
        Real.exp (-Delta * t) *
          boundedAgeWasserstein eta
            (ageDensitySliceMeasure (fun a _time => initial a) 0)
            (stationaryRenewalMeasure cumulativeHazard rho)) :
    mu = stationaryRenewalMeasure cumulativeHazard rho := by
  apply eq_of_boundedAgeWasserstein_strict_self_contraction eta Delta mu
    (stationaryRenewalMeasure cumulativeHazard rho) heta hDelta
  intro t ht
  simpa [hstationary t ht, hinitial] using hdecay t ht

/-- A global coupling contraction toward the explicit stationary renewal law
implies weak convergence of the probability-valued age trajectory. -/
theorem probabilityMeasure_tendsto_stationaryRenewal
    (cumulativeHazard : ℝ → ℝ) (rho eta Gamma : ℝ)
    (P : Measure (ℝ → ℝ × ℝ)) [IsProbabilityMeasure P]
    (mu : ℝ → ProbabilityMeasure ℝ) (D' : ℝ → ℝ)
    (hrho : 0 < rho)
    (hintegrable : IntegrableOn
      (StationaryAge.scaledSurvival cumulativeHazard 1) (Set.Ici (0 : ℝ)))
    (hnormalize : rho *
      (∫ a in Set.Ici (0 : ℝ),
        StationaryAge.scaledSurvival cumulativeHazard 1 a ∂volume) = 1)
    (heta : 0 < eta) (hGamma : 0 < Gamma)
    (hcoupling : ∀ t, 0 ≤ t →
      IsAgeCoupling (mu t) (stationaryRenewalMeasure cumulativeHazard rho)
        (ageCouplingRealTimeMarginal P t))
    (hcontinuous : Continuous (ageCouplingExpectedCost eta P))
    (hderiv : ∀ t, 0 ≤ t →
      HasDerivWithinAt (ageCouplingExpectedCost eta P) (D' t) (Set.Ici t) t)
    (hbound : ∀ t, 0 ≤ t →
      D' t ≤ -Gamma * ageCouplingExpectedCost eta P t) :
    Tendsto mu atTop
      (nhds (stationaryRenewalProbabilityMeasure cumulativeHazard rho hrho
        hintegrable hnormalize)) := by
  have hW : Tendsto
      (fun t => boundedAgeWasserstein eta (mu t)
        (stationaryRenewalProbabilityMeasure cumulativeHazard rho hrho
          hintegrable hnormalize))
      atTop (nhds 0) := by
    simpa [stationaryRenewalProbabilityMeasure] using
      boundedAgeWasserstein_tendsto_stationaryRenewalMeasure
        cumulativeHazard rho eta Gamma P (fun t => (mu t : Measure ℝ)) D'
        hrho hintegrable hnormalize (fun _ => inferInstance) heta.le hGamma
        hcoupling hcontinuous hderiv hbound
  exact tendsto_probabilityMeasure_of_boundedAgeWasserstein_tendsto_zero
    atTop eta mu
      (stationaryRenewalProbabilityMeasure cumulativeHazard rho hrho
        hintegrable hnormalize)
    heta hW

end

end Renewal.AgePDE
