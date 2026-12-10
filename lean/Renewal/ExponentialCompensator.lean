import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Exponential

/-!
# Exponential-clock compensator identities

Elementary analytic identities converting a reward sampled at an exponential
clock into the time integral accumulated before that clock.  These results
are independent of the renewal model and contain no stochastic-process
assumption.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Renewal.ExponentialCompensator

noncomputable section

/-- The strict upper tail of a rate-`rate` exponential clock. -/
theorem expMeasure_real_Ioi (rate s : ℝ) (hrate : 0 < rate) (hs : 0 ≤ s) :
    (expMeasure rate).real (Set.Ioi s) = Real.exp (-(rate * s)) := by
  letI : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  have hCDF := cdf_expMeasure_eq hrate s
  rw [cdf_eq_real] at hCDF
  simp [hs] at hCDF
  have hCompl := measureReal_compl (μ := expMeasure rate)
    (measurableSet_Iic : MeasurableSet (Set.Iic s))
  rw [Set.compl_Iic] at hCompl
  simp at hCompl
  linarith

/-- On a positive interval, integration against an exponential law is
ordinary Lebesgue integration against `rate * exp (-rate*x)`. -/
theorem setIntegral_div_expMeasure_eq_weighted
    (rate h : ℝ) (hrate : 0 < rate)
    (q : ℝ → ℝ) :
    (∫ x in Set.Ioc 0 h, q x / rate ∂expMeasure rate) =
      ∫ x in Set.Ioc 0 h, Real.exp (-(rate * x)) * q x := by
  rw [expMeasure, gammaMeasure]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (f := gammaPDF 1 rate)
    (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 rate))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _
    measurableSet_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 : 0 ≤ x := hx.1.le
  change (gammaPDF 1 rate x).toReal * (q x / rate) =
    Real.exp (-(rate * x)) * q x
  rw [show gammaPDF 1 rate x =
      ENNReal.ofReal (rate * Real.exp (-(rate * x))) by
    simpa [exponentialPDF, exponentialPDFReal] using
      (exponentialPDF_of_nonneg (r := rate) hx0)]
  rw [ENNReal.toReal_ofReal]
  · field_simp
  · positivity

/-- Nonnegative layer-cake form of the stopped exponential-clock identity. -/
theorem lintegral_stopped_interval_eq_weighted
    (rate h M : ℝ) (hrate : 0 < rate) (hh : 0 ≤ h)
    (q : ℝ → ℝ) (hqMeasurable : Measurable q)
    (hqNonneg : ∀ s, 0 ≤ q s) (hqBound : ∀ s, ‖q s‖ ≤ M) :
    (∫⁻ gap, ENNReal.ofReal
        (∫ s in (0 : ℝ)..min (max gap 0) h, q s) ∂expMeasure rate) =
      ∫⁻ s in Set.Ioo 0 h,
        ENNReal.ofReal (Real.exp (-(rate * s)) * q s) := by
  letI : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  let stopped : ℝ → ℝ := fun gap => min (max gap 0) h
  have hstoppedNonneg : ∀ gap, 0 ≤ stopped gap := by
    intro gap
    exact le_min (le_max_right gap 0) hh
  have hstoppedMeasurable : Measurable stopped := by
    dsimp [stopped]
    fun_prop
  have hqInterval : ∀ t > 0, IntervalIntegrable q volume 0 t := by
    intro t _ht
    rw [intervalIntegrable_iff]
    apply IntegrableOn.of_bound (by simp [Real.volume_uIoc])
      hqMeasurable.aestronglyMeasurable.restrict M
    exact ae_restrict_of_forall_mem measurableSet_uIoc fun s _hs => hqBound s
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul
    (expMeasure rate)
    (f := stopped) (g := q)
    (ae_of_all _ hstoppedNonneg) hstoppedMeasurable.aemeasurable hqInterval
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s _hs => hqNonneg s)
  rw [hlayer]
  rw [← lintegral_indicator measurableSet_Ioi]
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [] with s
  by_cases hs : 0 < s
  · have hsIoi : s ∈ Set.Ioi (0 : ℝ) := hs
    rw [Set.indicator_of_mem hsIoi]
    by_cases hsh : s < h
    · have hset : {gap : ℝ | s < stopped gap} = Set.Ioi s := by
        ext gap
        simp only [Set.mem_setOf_eq, Set.mem_Ioi, stopped]
        constructor
        · intro hgap
          have hmax : s < max gap 0 :=
            lt_of_lt_of_le hgap (min_le_left _ _)
          by_cases hgap0 : 0 ≤ gap
          · simpa [max_eq_left hgap0] using hmax
          · have hmax0 : max gap 0 = 0 := max_eq_right (le_of_not_ge hgap0)
            rw [hmax0] at hmax
            linarith
        · intro hgap
          exact lt_min (lt_max_of_lt_left hgap) hsh
      have htailReal := expMeasure_real_Ioi rate s hrate hs.le
      have htail : expMeasure rate (Set.Ioi s) =
          ENNReal.ofReal (Real.exp (-(rate * s))) := by
        rw [measureReal_def] at htailReal
        apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
          ENNReal.ofReal_ne_top |>.1
        rw [htailReal, ENNReal.toReal_ofReal]
        positivity
      rw [hset, htail]
      have hsIoo : s ∈ Set.Ioo (0 : ℝ) h := ⟨hs, hsh⟩
      rw [Set.indicator_of_mem hsIoo]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · have hset : {gap : ℝ | s < stopped gap} = ∅ := by
        ext gap
        change (s < stopped gap) ↔ False
        exact iff_false_intro
          (not_lt_of_ge (min_le_right _ _ |>.trans (le_of_not_gt hsh)))
      rw [hset]
      simp [Set.indicator_of_notMem, hsh]
  · simp [Set.indicator_of_notMem, hs]

/-- Real-valued stopped-clock identity for a nonnegative bounded measurable
integrand. -/
theorem integral_stopped_interval_eq_weighted_of_nonneg
    (rate h M : ℝ) (hrate : 0 < rate) (hh : 0 ≤ h)
    (q : ℝ → ℝ) (hqMeasurable : Measurable q)
    (hqNonneg : ∀ s, 0 ≤ q s) (hqBound : ∀ s, ‖q s‖ ≤ M) :
    (∫ gap, (∫ s in (0 : ℝ)..min (max gap 0) h, q s)
        ∂expMeasure rate) =
      ∫ s in Set.Ioo 0 h, Real.exp (-(rate * s)) * q s := by
  letI : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  let stopped : ℝ → ℝ := fun gap => min (max gap 0) h
  let primitive : ℝ → ℝ := fun gap =>
    ∫ s in (0 : ℝ)..stopped gap, q s
  have hM : 0 ≤ M := (norm_nonneg (q 0)).trans (hqBound 0)
  have hqAllInterval : ∀ a b, IntervalIntegrable q volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    apply IntegrableOn.of_bound (by simp [Real.volume_uIoc])
      hqMeasurable.aestronglyMeasurable.restrict M
    exact ae_restrict_of_forall_mem measurableSet_uIoc fun s _hs => hqBound s
  have hprimitiveMeasurable : Measurable primitive := by
    exact ((intervalIntegral.continuous_primitive hqAllInterval 0).comp
      (continuous_id.max continuous_const |>.min continuous_const)).measurable
  have hstoppedBounds (gap : ℝ) : 0 ≤ stopped gap ∧ stopped gap ≤ h := by
    exact ⟨le_min (le_max_right gap 0) hh, min_le_right _ _⟩
  have hprimitiveNonneg : ∀ gap, 0 ≤ primitive gap := by
    intro gap
    exact intervalIntegral.integral_nonneg (hstoppedBounds gap).1
      (fun s _hs => hqNonneg s)
  have hprimitiveBound : ∀ gap, ‖primitive gap‖ ≤ M * h := by
    intro gap
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := stopped gap) (C := M)
      (f := q) (fun s _hs => hqBound s)
    have habs : |stopped gap - 0| ≤ h := by
      rw [sub_zero, abs_of_nonneg (hstoppedBounds gap).1]
      exact (hstoppedBounds gap).2
    exact hnorm.trans (mul_le_mul_of_nonneg_left habs hM)
  have hprimitiveIntegrable : Integrable primitive (expMeasure rate) := by
    apply Integrable.of_bound hprimitiveMeasurable.aestronglyMeasurable (M * h)
    exact ae_of_all _ hprimitiveBound
  let weighted : ℝ → ℝ := fun s => Real.exp (-(rate * s)) * q s
  have hweightedMeasurable : Measurable weighted := by
    dsimp [weighted]
    fun_prop
  have hweightedNonneg : ∀ s, 0 ≤ weighted s := by
    intro s
    exact mul_nonneg (Real.exp_nonneg _) (hqNonneg s)
  have hweightedIntegrable : IntegrableOn weighted (Set.Ioo 0 h) volume := by
    apply IntegrableOn.of_bound (by simp [Real.volume_Ioo])
      hweightedMeasurable.aestronglyMeasurable.restrict M
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    have hexp : Real.exp (-(rate * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hrate, hs.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (hweightedNonneg s)]
    calc
      weighted s ≤ 1 * q s :=
        mul_le_mul_of_nonneg_right hexp (hqNonneg s)
      _ = q s := one_mul _
      _ ≤ ‖q s‖ := by
        simpa [Real.norm_eq_abs] using le_abs_self (q s)
      _ ≤ M := hqBound s
  have hlin := lintegral_stopped_interval_eq_weighted rate h M hrate hh q
    hqMeasurable hqNonneg hqBound
  rw [show (∫ gap, (∫ s in (0 : ℝ)..min (max gap 0) h, q s)
        ∂expMeasure rate) = ∫ gap, primitive gap ∂expMeasure rate by rfl]
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ hprimitiveNonneg) hprimitiveIntegrable.aestronglyMeasurable]
  rw [show (∫ s in Set.Ioo 0 h, Real.exp (-(rate * s)) * q s) =
      ∫ s in Set.Ioo 0 h, weighted s by rfl]
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s _hs => hweightedNonneg s)
    hweightedIntegrable.aestronglyMeasurable]
  exact congrArg ENNReal.toReal hlin

/-- Real-valued stopped-clock identity for an arbitrary bounded measurable
integrand.  The proof applies the nonnegative identity to the positive and
negative parts, so no sign condition is hidden in the compensator formula. -/
theorem integral_stopped_interval_eq_weighted
    (rate h M : ℝ) (hrate : 0 < rate) (hh : 0 ≤ h)
    (q : ℝ → ℝ) (hqMeasurable : Measurable q)
    (hqBound : ∀ s, ‖q s‖ ≤ M) :
    (∫ gap, (∫ s in (0 : ℝ)..min (max gap 0) h, q s)
        ∂expMeasure rate) =
      ∫ s in Set.Ioo 0 h, Real.exp (-(rate * s)) * q s := by
  letI : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  let qpos : ℝ → ℝ := fun s => (q s)⁺
  let qneg : ℝ → ℝ := fun s => (q s)⁻
  have hM : 0 ≤ M := (norm_nonneg (q 0)).trans (hqBound 0)
  have hqposMeasurable : Measurable qpos := by
    dsimp [qpos, posPart]
    fun_prop
  have hqnegMeasurable : Measurable qneg := by
    dsimp [qneg, negPart]
    fun_prop
  have hqposNonneg : ∀ s, 0 ≤ qpos s := fun s => posPart_nonneg (q s)
  have hqnegNonneg : ∀ s, 0 ≤ qneg s := fun s => negPart_nonneg (q s)
  have hqposBound : ∀ s, ‖qpos s‖ ≤ M := by
    intro s
    calc
      ‖qpos s‖ = (q s)⁺ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _)]
      _ ≤ |q s| := max_le (le_abs_self _) (abs_nonneg _)
      _ = ‖q s‖ := by rw [Real.norm_eq_abs]
      _ ≤ M := hqBound s
  have hqnegBound : ∀ s, ‖qneg s‖ ≤ M := by
    intro s
    calc
      ‖qneg s‖ = (q s)⁻ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (negPart_nonneg _)]
      _ ≤ |q s| := max_le (neg_le_abs _) (abs_nonneg _)
      _ = ‖q s‖ := by rw [Real.norm_eq_abs]
      _ ≤ M := hqBound s
  have hpos := integral_stopped_interval_eq_weighted_of_nonneg
    rate h M hrate hh qpos hqposMeasurable hqposNonneg hqposBound
  have hneg := integral_stopped_interval_eq_weighted_of_nonneg
    rate h M hrate hh qneg hqnegMeasurable hqnegNonneg hqnegBound
  have hqposInterval : ∀ a b, IntervalIntegrable qpos volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    apply IntegrableOn.of_bound (by simp [Real.volume_uIoc])
      hqposMeasurable.aestronglyMeasurable.restrict M
    exact ae_restrict_of_forall_mem measurableSet_uIoc fun s _hs => hqposBound s
  have hqnegInterval : ∀ a b, IntervalIntegrable qneg volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    apply IntegrableOn.of_bound (by simp [Real.volume_uIoc])
      hqnegMeasurable.aestronglyMeasurable.restrict M
    exact ae_restrict_of_forall_mem measurableSet_uIoc fun s _hs => hqnegBound s
  let stopped : ℝ → ℝ := fun gap => min (max gap 0) h
  have hstoppedNonneg : ∀ gap, 0 ≤ stopped gap := by
    intro gap
    exact le_min (le_max_right gap 0) hh
  have hstoppedLe : ∀ gap, stopped gap ≤ h := fun gap => min_le_right _ _
  have hprimitiveIntegrable
      (r : ℝ → ℝ) (hrMeasurable : Measurable r)
      (hrInterval : ∀ a b, IntervalIntegrable r volume a b)
      (hrBound : ∀ s, ‖r s‖ ≤ M) :
      Integrable (fun gap => ∫ s in (0 : ℝ)..stopped gap, r s)
        (expMeasure rate) := by
    have hmeasurable : Measurable (fun gap => ∫ s in (0 : ℝ)..stopped gap, r s) := by
      exact ((intervalIntegral.continuous_primitive hrInterval 0).comp
        (continuous_id.max continuous_const |>.min continuous_const)).measurable
    apply Integrable.of_bound hmeasurable.aestronglyMeasurable (M * h)
    apply ae_of_all
    intro gap
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := stopped gap) (C := M)
      (f := r) (fun s _hs => hrBound s)
    have habs : |stopped gap - 0| ≤ h := by
      rw [sub_zero, abs_of_nonneg (hstoppedNonneg gap)]
      exact hstoppedLe gap
    exact hnorm.trans (mul_le_mul_of_nonneg_left habs hM)
  have hprimitivePos := hprimitiveIntegrable qpos hqposMeasurable
    hqposInterval hqposBound
  have hprimitiveNeg := hprimitiveIntegrable qneg hqnegMeasurable
    hqnegInterval hqnegBound
  have hweightedIntegrable
      (r : ℝ → ℝ) (hrMeasurable : Measurable r)
      (hrNonneg : ∀ s, 0 ≤ r s) (hrBound : ∀ s, ‖r s‖ ≤ M) :
      IntegrableOn (fun s => Real.exp (-(rate * s)) * r s)
        (Set.Ioo 0 h) volume := by
    apply IntegrableOn.of_bound (by simp [Real.volume_Ioo])
      ((Real.measurable_exp.comp
        (measurable_const.mul measurable_id |>.neg)).mul
          hrMeasurable).aestronglyMeasurable.restrict M
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    have hexp : Real.exp (-(rate * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hrate, hs.1]
    change ‖Real.exp (-(rate * s)) * r s‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hrNonneg s))]
    calc
      Real.exp (-(rate * s)) * r s ≤ 1 * r s :=
        mul_le_mul_of_nonneg_right hexp (hrNonneg s)
      _ = r s := one_mul _
      _ ≤ ‖r s‖ := by simpa [Real.norm_eq_abs] using le_abs_self (r s)
      _ ≤ M := hrBound s
  have hweightedPos := hweightedIntegrable qpos hqposMeasurable
    hqposNonneg hqposBound
  have hweightedNeg := hweightedIntegrable qneg hqnegMeasurable
    hqnegNonneg hqnegBound
  calc
    (∫ gap, (∫ s in (0 : ℝ)..min (max gap 0) h, q s)
        ∂expMeasure rate) =
        ∫ gap, ((∫ s in (0 : ℝ)..stopped gap, qpos s) -
          (∫ s in (0 : ℝ)..stopped gap, qneg s)) ∂expMeasure rate := by
            apply integral_congr_ae
            filter_upwards [] with gap
            rw [← intervalIntegral.integral_sub
              (hqposInterval 0 (stopped gap)) (hqnegInterval 0 (stopped gap))]
            apply intervalIntegral.integral_congr
            intro s _hs
            exact (posPart_sub_negPart (q s)).symm
    _ = (∫ gap, (∫ s in (0 : ℝ)..stopped gap, qpos s) ∂expMeasure rate) -
        (∫ gap, (∫ s in (0 : ℝ)..stopped gap, qneg s) ∂expMeasure rate) := by
          rw [integral_sub hprimitivePos hprimitiveNeg]
    _ = (∫ s in Set.Ioo 0 h, Real.exp (-(rate * s)) * qpos s) -
        (∫ s in Set.Ioo 0 h, Real.exp (-(rate * s)) * qneg s) := by
          rw [hpos, hneg]
    _ = ∫ s in Set.Ioo 0 h,
        (Real.exp (-(rate * s)) * qpos s -
          Real.exp (-(rate * s)) * qneg s) := by
            rw [integral_sub hweightedPos hweightedNeg]
    _ = ∫ s in Set.Ioo 0 h, Real.exp (-(rate * s)) * q s := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro s _hs
          change Real.exp (-(rate * s)) * qpos s -
            Real.exp (-(rate * s)) * qneg s =
              Real.exp (-(rate * s)) * q s
          rw [← mul_sub, posPart_sub_negPart]

/-- Compensation at one exponential clock: the generator sampled at a clock
ring (and divided by the clock rate) has the same expectation as the
generator accumulated continuously up to the earlier of that ring and the
fixed horizon. -/
theorem setIntegral_div_expMeasure_eq_integral_stopped
    (rate h M : ℝ) (hrate : 0 < rate) (hh : 0 ≤ h)
    (q : ℝ → ℝ) (hqMeasurable : Measurable q)
    (hqBound : ∀ s, ‖q s‖ ≤ M) :
    (∫ gap in Set.Ioc 0 h, q gap / rate ∂expMeasure rate) =
      ∫ gap, (∫ s in (0 : ℝ)..min (max gap 0) h, q s)
        ∂expMeasure rate := by
  rw [setIntegral_div_expMeasure_eq_weighted rate h hrate q]
  rw [integral_Ioc_eq_integral_Ioo]
  exact (integral_stopped_interval_eq_weighted rate h M hrate hh q
    hqMeasurable hqBound).symm

end

end Renewal.ExponentialCompensator
