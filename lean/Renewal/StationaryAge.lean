import Renewal.VarianceCriteria
import Mathlib

/-!
# Stationary renewal-age identities
-/

open scoped BigOperators
open MeasureTheory Filter

namespace Renewal.StationaryAge

noncomputable def stationaryAgeDensity
    (survival : ℝ → ℝ) (mean : ℝ) (a : ℝ) : ℝ :=
  survival a / mean

/-- The stationary renewal-age law constructed as the probability measure
with density `survival / mean` on nonnegative ages. -/
noncomputable def stationaryAgeMeasure
    (survival : ℝ → ℝ) (mean : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ici 0)).withDensity
    (fun a => ENNReal.ofReal (stationaryAgeDensity survival mean a))

theorem stationaryAgeDensity_integral
    (survival : ℝ → ℝ) (mean : ℝ) (hmean : mean ≠ 0)
    (hIntegral : ∫ a in Set.Ici (0 : ℝ), survival a ∂volume = mean) :
    ∫ a in Set.Ici (0 : ℝ), stationaryAgeDensity survival mean a ∂volume = 1 := by
  have hfun : stationaryAgeDensity survival mean =
      fun a => (1 / mean) * survival a := by
    funext a
    unfold stationaryAgeDensity
    ring
  rw [hfun, MeasureTheory.integral_const_mul, hIntegral]
  field_simp

theorem stationaryAgeMeasure_isProbability
    (survival : ℝ → ℝ) (mean : ℝ) (hmean : 0 < mean)
    (hsurvival : ∀ a ∈ Set.Ici (0 : ℝ), 0 ≤ survival a)
    (hintegrable : IntegrableOn survival (Set.Ici (0 : ℝ)))
    (hIntegral : ∫ a in Set.Ici (0 : ℝ), survival a ∂volume = mean) :
    IsProbabilityMeasure (stationaryAgeMeasure survival mean) := by
  have heq : stationaryAgeDensity survival mean =
      fun a => (1 / mean) * survival a := by
    funext a
    unfold stationaryAgeDensity
    ring
  have hstat : IntegrableOn (stationaryAgeDensity survival mean) (Set.Ici (0 : ℝ)) := by
    rw [heq]
    exact hintegrable.const_mul (1 / mean)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
      stationaryAgeDensity survival mean := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
    exact div_nonneg (hsurvival a ha) hmean.le
  refine ⟨?_⟩
  unfold stationaryAgeMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ]
  rw [setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hstat hnonneg]
  rw [stationaryAgeDensity_integral survival mean hmean.ne' hIntegral]
  norm_num

/-- Under the stationary age density, the observed mean hazard is the
reciprocal renewal mean.  The identity `hazard * survival = density` is the
usual hazard definition on the support of the survival function. -/
theorem observed_mean_hazard
    (survival density hazard : ℝ → ℝ) (mean : ℝ) (_hmean : mean ≠ 0)
    (hHazard : ∀ a, hazard a * survival a = density a)
    (hDensity : ∫ a in Set.Ici (0 : ℝ), density a ∂volume = 1) :
    ∫ a in Set.Ici (0 : ℝ),
        hazard a * stationaryAgeDensity survival mean a ∂volume = 1 / mean := by
  have hfun : (fun a => hazard a * stationaryAgeDensity survival mean a) =
      fun a => (1 / mean) * density a := by
    funext a
    unfold stationaryAgeDensity
    calc
      hazard a * (survival a / mean) =
          (1 / mean) * (hazard a * survival a) := by ring
      _ = (1 / mean) * density a := by rw [hHazard]
  rw [hfun, MeasureTheory.integral_const_mul, hDensity, mul_one]

theorem observed_mean_hazard_under_stationaryAgeMeasure
    (survival density hazard : ℝ → ℝ) (mean : ℝ) (hmean : 0 < mean)
    (hmeas : Measurable survival)
    (hsurvival : ∀ a ∈ Set.Ici (0 : ℝ), 0 ≤ survival a)
    (hHazard : ∀ a, hazard a * survival a = density a)
    (hDensity : ∫ a in Set.Ici (0 : ℝ), density a ∂volume = 1) :
    ∫ a, hazard a ∂stationaryAgeMeasure survival mean = 1 / mean := by
  have hstatMeas : Measurable (stationaryAgeDensity survival mean) := by
    unfold stationaryAgeDensity
    fun_prop
  have htop : ∀ᵐ a ∂volume.restrict (Set.Ici (0 : ℝ)),
      ENNReal.ofReal (stationaryAgeDensity survival mean a) < ⊤ := by
    exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  unfold stationaryAgeMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    hstatMeas.ennreal_ofReal htop]
  have hae : (fun a =>
      (ENNReal.ofReal (stationaryAgeDensity survival mean a)).toReal • hazard a) =ᵐ[
        volume.restrict (Set.Ici (0 : ℝ))]
      fun a => hazard a * stationaryAgeDensity survival mean a := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
    rw [ENNReal.toReal_ofReal]
    · simp [mul_comm]
    · exact div_nonneg (hsurvival a ha) hmean.le
  rw [integral_congr_ae hae]
  exact observed_mean_hazard survival density hazard mean hmean.ne' hHazard hDensity

section ScaledRenewal

/-- Survival under a constant positive multiplier, written using the
cumulative hazard. -/
noncomputable def scaledSurvival
    (cumulativeHazard : ℝ → ℝ) (c a : ℝ) : ℝ :=
  Real.exp (-c * cumulativeHazard a)

/-- Normalizing integral of the scaled survival law. -/
noncomputable def scaledSurvivalIntegral
    (cumulativeHazard : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ a in Set.Ioi (0 : ℝ), scaledSurvival cumulativeHazard c a ∂volume

/-- Normalized stationary density for a constant multiplier. -/
noncomputable def scaledStationaryDensity
    (cumulativeHazard : ℝ → ℝ) (c a : ℝ) : ℝ :=
  scaledSurvival cumulativeHazard c a /
    scaledSurvivalIntegral cumulativeHazard c

/-- Bare mean hazard under the normalized scaled stationary law. -/
noncomputable def scaledBareMean
    (cumulativeHazard hazard : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ a in Set.Ioi (0 : ℝ),
    hazard a * scaledStationaryDensity cumulativeHazard c a ∂volume

/-- The selection gain `I(1)/(c I(c))`. -/
noncomputable def scaledSelectionGain
    (cumulativeHazard : ℝ → ℝ) (c : ℝ) : ℝ :=
  scaledSurvivalIntegral cumulativeHazard 1 /
    (c * scaledSurvivalIntegral cumulativeHazard c)

theorem scaledSurvival_hasDerivAt
    (cumulativeHazard hazard : ℝ → ℝ) (c a : ℝ)
    (hderiv : HasDerivAt cumulativeHazard (hazard a) a) :
    HasDerivAt (scaledSurvival cumulativeHazard c)
      (-c * hazard a * scaledSurvival cumulativeHazard c a) a := by
  have h := (hderiv.const_mul (-c)).exp
  convert h using 1
  simp [scaledSurvival]
  ring

/-- The hazard integral of a scaled survival is exactly `1/c`.  This is
derived from the hazard ODE and the endpoint values, rather than supplied as
a normalization hypothesis. -/
theorem integral_hazard_mul_scaledSurvival
    (cumulativeHazard hazard : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a ∈ Set.Ici (0 : ℝ),
      HasDerivAt cumulativeHazard (hazard a) a)
    (hhazard : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop) :
    ∫ a in Set.Ioi (0 : ℝ),
      hazard a * scaledSurvival cumulativeHazard c a ∂volume = 1 / c := by
  let derivative : ℝ → ℝ := fun a =>
    -c * hazard a * scaledSurvival cumulativeHazard c a
  have hscaledDeriv : ∀ a ∈ Set.Ici (0 : ℝ),
      HasDerivAt (scaledSurvival cumulativeHazard c) (derivative a) a := by
    intro a ha
    exact scaledSurvival_hasDerivAt cumulativeHazard hazard c a (hderiv a ha)
  have hderivativeNonpos : ∀ a ∈ Set.Ioi (0 : ℝ), derivative a ≤ 0 := by
    intro a ha
    dsimp [derivative]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (hhazard a ha))
      (Real.exp_pos _).le
  have hscaledTop : Tendsto (scaledSurvival cumulativeHazard c) atTop (nhds 0) := by
    exact Real.tendsto_exp_atBot.comp
      (htop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hintegral := integral_Ioi_of_hasDerivAt_of_nonpos'
    hscaledDeriv hderivativeNonpos hscaledTop
  have hfactor :
      (∫ a in Set.Ioi (0 : ℝ), derivative a ∂volume) =
        -c * (∫ a in Set.Ioi (0 : ℝ),
          hazard a * scaledSurvival cumulativeHazard c a ∂volume) := by
    rw [show derivative = fun a =>
        -c * (hazard a * scaledSurvival cumulativeHazard c a) by
      funext a
      simp only [derivative]
      ring]
    rw [MeasureTheory.integral_const_mul]
  rw [hfactor] at hintegral
  simp [scaledSurvival, hzero] at hintegral
  apply (eq_div_iff hc.ne').2
  simpa [scaledSurvival, mul_comm] using hintegral

theorem scaledStationaryDensity_integral
    (cumulativeHazard : ℝ → ℝ) (c : ℝ)
    (hIntegral : scaledSurvivalIntegral cumulativeHazard c ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ),
      scaledStationaryDensity cumulativeHazard c a ∂volume = 1 := by
  unfold scaledStationaryDensity scaledSurvivalIntegral
  rw [MeasureTheory.integral_div]
  exact div_self hIntegral

theorem scaledBareMean_eq
    (cumulativeHazard hazard : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a ∈ Set.Ici (0 : ℝ),
      HasDerivAt cumulativeHazard (hazard a) a)
    (hhazard : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop) :
    scaledBareMean cumulativeHazard hazard c =
      1 / (c * scaledSurvivalIntegral cumulativeHazard c) := by
  unfold scaledBareMean scaledStationaryDensity
  rw [show (fun a => hazard a *
        (scaledSurvival cumulativeHazard c a /
          scaledSurvivalIntegral cumulativeHazard c)) =
      fun a => (hazard a * scaledSurvival cumulativeHazard c a) /
        scaledSurvivalIntegral cumulativeHazard c by
    funext a
    ring]
  rw [MeasureTheory.integral_div,
    integral_hazard_mul_scaledSurvival cumulativeHazard hazard c hc hzero hderiv
      hhazard htop]
  field_simp

/-- Full stationary scaled-renewal calculation: normalization, exact bare
mean, selection-gain identification, and the target fixed point. -/
theorem stationary_scaled_renewal_states
    (cumulativeHazard hazard : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hzero : cumulativeHazard 0 = 0)
    (hderiv : ∀ a ∈ Set.Ici (0 : ℝ),
      HasDerivAt cumulativeHazard (hazard a) a)
    (hhazard : ∀ a ∈ Set.Ioi (0 : ℝ), 0 ≤ hazard a)
    (htop : Tendsto cumulativeHazard atTop atTop)
    (hIc : scaledSurvivalIntegral cumulativeHazard c ≠ 0)
    (hIone : scaledSurvivalIntegral cumulativeHazard 1 ≠ 0)
    (m : ℕ) :
    (∫ a in Set.Ioi (0 : ℝ),
      scaledStationaryDensity cumulativeHazard c a ∂volume = 1) ∧
    scaledBareMean cumulativeHazard hazard c =
      1 / (c * scaledSurvivalIntegral cumulativeHazard c) ∧
    scaledBareMean cumulativeHazard hazard c /
        scaledBareMean cumulativeHazard hazard 1 =
      scaledSelectionGain cumulativeHazard c ∧
    ((c = (scaledBareMean cumulativeHazard hazard c /
          scaledBareMean cumulativeHazard hazard 1) ^ (m - 1)) ↔
      c = (scaledSelectionGain cumulativeHazard c) ^ (m - 1)) ∧
    scaledSelectionGain cumulativeHazard 1 = 1 := by
  have hmeanC := scaledBareMean_eq cumulativeHazard hazard c hc hzero hderiv
    hhazard htop
  have hmeanOne := scaledBareMean_eq cumulativeHazard hazard 1 one_pos hzero hderiv
    hhazard htop
  have hgain : scaledBareMean cumulativeHazard hazard c /
        scaledBareMean cumulativeHazard hazard 1 =
      scaledSelectionGain cumulativeHazard c := by
    rw [hmeanC, hmeanOne]
    unfold scaledSelectionGain
    field_simp
  refine ⟨scaledStationaryDensity_integral cumulativeHazard c hIc,
    hmeanC, hgain, ?_, ?_⟩
  · rw [hgain]
  · unfold scaledSelectionGain
    field_simp

/-! ## Differentiating the selection gain -/

/-- A locally stronger exponential moment gives the domination needed to
differentiate the scaled survival integral at `c = 1`.  The extra margin
`delta` is mathematically important: integrability only at `c = 1` need not
dominate the integrand on a two-sided neighborhood of `1`. -/
theorem scaledSurvivalIntegral_hasDerivAt_one
    (cumulativeHazard : ℝ → ℝ) (delta : ℝ)
    (hdeltaPos : 0 < delta) (hdeltaLt : delta < 1)
    (hHazardMeasurable : Measurable cumulativeHazard)
    (hHazardNonneg : ∀ a, 0 ≤ cumulativeHazard a)
    (hBaseIntegrable : IntegrableOn
      (fun a ↦ Real.exp (-cumulativeHazard a)) (Set.Ioi (0 : ℝ)))
    (hDerivativeDominator : IntegrableOn
      (fun a ↦ cumulativeHazard a *
        Real.exp (-(1 - delta) * cumulativeHazard a)) (Set.Ioi (0 : ℝ))) :
    HasDerivAt (scaledSurvivalIntegral cumulativeHazard)
      (-(∫ a in Set.Ioi (0 : ℝ), cumulativeHazard a *
        Real.exp (-cumulativeHazard a) ∂volume)) 1 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun c a ↦
    Real.exp (-c * cumulativeHazard a)
  let F' : ℝ → ℝ → ℝ := fun c a ↦
    -cumulativeHazard a * Real.exp (-c * cumulativeHazard a)
  let bound : ℝ → ℝ := fun a ↦
    cumulativeHazard a *
      Real.exp (-(1 - delta) * cumulativeHazard a)
  have hnhds : Set.Icc (1 - delta) (1 + delta) ∈ nhds (1 : ℝ) := by
    exact Icc_mem_nhds (by linarith) (by linarith)
  have hFMeas : ∀ᶠ c in nhds (1 : ℝ), AEStronglyMeasurable (F c) μ := by
    filter_upwards [] with c
    simpa [F, Function.comp_def] using
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul hHazardMeasurable).neg).aestronglyMeasurable
  have hFInt : Integrable (F 1) μ := by
    simpa [F, μ, IntegrableOn] using hBaseIntegrable
  have hF'Meas : AEStronglyMeasurable (F' 1) μ := by
    have hexpMeas : Measurable (fun a ↦ Real.exp (-cumulativeHazard a)) :=
      Real.continuous_exp.measurable.comp hHazardMeasurable.neg
    simpa [F'] using
      (hHazardMeasurable.neg.mul hexpMeas).aestronglyMeasurable
  have hBoundInt : Integrable bound μ := by
    simpa [bound, μ, IntegrableOn] using
      hDerivativeDominator
  have hBound : ∀ᵐ a ∂μ, ∀ c ∈ Set.Icc (1 - delta) (1 + delta),
      ‖F' c a‖ ≤ bound a := by
    filter_upwards [] with a
    intro c hc
    have hH : 0 ≤ cumulativeHazard a := hHazardNonneg a
    have hcoef :
        -c * cumulativeHazard a ≤
          -(1 - delta) * cumulativeHazard a := by
      nlinarith [hc.1]
    have hexp : Real.exp (-c * cumulativeHazard a) ≤
        Real.exp (-(1 - delta) * cumulativeHazard a) :=
      Real.exp_le_exp.mpr hcoef
    dsimp [F', bound]
    rw [abs_mul, abs_neg, abs_of_nonneg hH,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hexp hH
  have hDiff : ∀ᵐ a ∂μ, ∀ c ∈ Set.Icc (1 - delta) (1 + delta),
      HasDerivAt (F · a) (F' c a) c := by
    filter_upwards [] with a
    intro c _
    have hlinear : HasDerivAt
        (fun x : ℝ ↦ -x * cumulativeHazard a)
        (-cumulativeHazard a) c := by
      convert (hasDerivAt_id c).neg.mul_const (cumulativeHazard a) using 1
      all_goals ring
    convert hlinear.exp using 1
    all_goals simp only [F']
    all_goals ring
  have hIntegralDeriv :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (x₀ := (1 : ℝ)) (s := Set.Icc (1 - delta) (1 + delta))
      (F := F) (F' := F') (bound := bound) (μ := μ)
      hnhds hFMeas hFInt hF'Meas hBound hBoundInt hDiff
  rw [show scaledSurvivalIntegral cumulativeHazard =
      fun c ↦ ∫ a, F c a ∂μ by
    funext c
    simp [scaledSurvivalIntegral, scaledSurvival, F, μ]]
  convert hIntegralDeriv.2 using 1
  all_goals simp [F', μ, MeasureTheory.integral_neg]

/-- Corrected feedback-gain identity.  Under a genuine local domination
margin, the derivative of `I(1) / (c I(c))` is the equilibrium cumulative-
hazard mean minus one. -/
theorem scaledSelectionGain_hasDerivAt_one
    (cumulativeHazard : ℝ → ℝ) (delta : ℝ)
    (hdeltaPos : 0 < delta) (hdeltaLt : delta < 1)
    (hHazardMeasurable : Measurable cumulativeHazard)
    (hHazardNonneg : ∀ a, 0 ≤ cumulativeHazard a)
    (hBaseIntegrable : IntegrableOn
      (fun a ↦ Real.exp (-cumulativeHazard a)) (Set.Ioi (0 : ℝ)))
    (hDerivativeDominator : IntegrableOn
      (fun a ↦ cumulativeHazard a *
        Real.exp (-(1 - delta) * cumulativeHazard a)) (Set.Ioi (0 : ℝ)))
    (hIntegralNe : scaledSurvivalIntegral cumulativeHazard 1 ≠ 0) :
    HasDerivAt (scaledSelectionGain cumulativeHazard)
      ((∫ a in Set.Ioi (0 : ℝ), cumulativeHazard a *
          Real.exp (-cumulativeHazard a) ∂volume) /
        scaledSurvivalIntegral cumulativeHazard 1 - 1) 1 := by
  let J : ℝ := ∫ a in Set.Ioi (0 : ℝ), cumulativeHazard a *
    Real.exp (-cumulativeHazard a) ∂volume
  have hI := scaledSurvivalIntegral_hasDerivAt_one cumulativeHazard delta
    hdeltaPos hdeltaLt hHazardMeasurable hHazardNonneg hBaseIntegrable
    hDerivativeDominator
  have hdenom : HasDerivAt
      (fun c ↦ c * scaledSurvivalIntegral cumulativeHazard c)
      (scaledSurvivalIntegral cumulativeHazard 1 - J) 1 := by
    convert (hasDerivAt_id (1 : ℝ)).mul hI using 1
    all_goals dsimp [J]
    all_goals ring
  unfold scaledSelectionGain
  convert (hasDerivAt_const (1 : ℝ)
      (scaledSurvivalIntegral cumulativeHazard 1)).div hdenom
      (by simpa using hIntegralNe) using 1
  all_goals dsimp [J]
  all_goals field_simp
  all_goals ring

end ScaledRenewal

variable {Ω : Type*} [Fintype Ω]

/-- Exact finite `L²` identity for an average of centered, pairwise
uncorrelated observables on a finite probability space. -/
theorem centered_average_second_moment
    (p : Ω → ℝ) (n : ℕ) (X : Fin n → Ω → ℝ)
    (_hmean : ∀ i, Renewal.ResidualMemory.finiteExpectation p (X i) = 0)
    (hoff : ∀ i j, i ≠ j →
      Renewal.ResidualMemory.finiteCovariance p (X i) (X j) = 0) :
    Renewal.VarianceCriteria.weightedVariance p
        (fun ω => (∑ i, X i ω) / (n : ℝ)) =
      (∑ i, Renewal.ResidualMemory.finiteCovariance p (X i) (X i)) /
        (n : ℝ) ^ 2 := by
  rw [show (fun ω => (∑ i, X i ω) / (n : ℝ)) =
      (fun ω => (1 / (n : ℝ)) * ∑ i, X i ω) by
        funext ω
        ring]
  rw [Renewal.VarianceCriteria.weightedVariance_normalized_sum]
  have hsum : (∑ i, ∑ j, Renewal.ResidualMemory.finiteCovariance p (X i) (X j)) =
      ∑ i, Renewal.ResidualMemory.finiteCovariance p (X i) (X i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hz : (∑ j ∈ Finset.univ.erase i,
        Renewal.ResidualMemory.finiteCovariance p (X i) (X j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact hoff i j (Finset.ne_of_mem_erase hj).symm
    rw [hz, zero_add]
  rw [hsum]
  ring

/-- Triangular-array `L²` convergence criterion: once the exact finite
variance identity is supplied by pairwise uncorrelated centered variables,
the manuscript's normalized variance condition gives convergence to zero. -/
theorem population_hazard_L2_convergence
    (p : Ω → ℝ) (X : ∀ n, Fin n → Ω → ℝ)
    (hmean : ∀ n i, Renewal.ResidualMemory.finiteExpectation p (X n i) = 0)
    (hoff : ∀ n i j, i ≠ j →
      Renewal.ResidualMemory.finiteCovariance p (X n i) (X n j) = 0)
    (hvar : Tendsto
      (fun n => (∑ i, Renewal.ResidualMemory.finiteCovariance p (X n i) (X n i)) /
        (n : ℝ) ^ 2) atTop (nhds 0)) :
    Tendsto
      (fun n => Renewal.VarianceCriteria.weightedVariance p
        (fun ω => (∑ i, X n i ω) / (n : ℝ))) atTop (nhds 0) := by
  convert hvar using 1
  funext n
  exact centered_average_second_moment p n (X n) (hmean n) (hoff n)

/-- Combined supplied-law form of the manuscript proposition: normalized
stationary age density, reciprocal observed mean hazard, and the finite-space
triangular-array `L²` conclusion. -/
theorem stationary_age_density_observed_hazard_and_L2
    (survival density hazard : ℝ → ℝ) (mean : ℝ) (hmean : mean ≠ 0)
    (hSurvival : ∫ a in Set.Ici (0 : ℝ), survival a ∂volume = mean)
    (hHazard : ∀ a, hazard a * survival a = density a)
    (hDensity : ∫ a in Set.Ici (0 : ℝ), density a ∂volume = 1)
    (p : Ω → ℝ) (X : ∀ n, Fin n → Ω → ℝ)
    (hcenter : ∀ n i, Renewal.ResidualMemory.finiteExpectation p (X n i) = 0)
    (hoff : ∀ n i j, i ≠ j →
      Renewal.ResidualMemory.finiteCovariance p (X n i) (X n j) = 0)
    (hvar : Tendsto
      (fun n => (∑ i, Renewal.ResidualMemory.finiteCovariance p (X n i) (X n i)) /
        (n : ℝ) ^ 2) atTop (nhds 0)) :
    ((∫ a in Set.Ici (0 : ℝ), stationaryAgeDensity survival mean a ∂volume = 1) ∧
      (∫ a in Set.Ici (0 : ℝ),
        hazard a * stationaryAgeDensity survival mean a ∂volume = 1 / mean)) ∧
      Tendsto
        (fun n => Renewal.VarianceCriteria.weightedVariance p
          (fun ω => (∑ i, X n i ω) / (n : ℝ))) atTop (nhds 0) := by
  exact ⟨⟨stationaryAgeDensity_integral survival mean hmean hSurvival,
      observed_mean_hazard survival density hazard mean hmean hHazard hDensity⟩,
    population_hazard_L2_convergence p X hcenter hoff hvar⟩

end Renewal.StationaryAge
