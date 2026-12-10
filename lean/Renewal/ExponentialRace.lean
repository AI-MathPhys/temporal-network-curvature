import Renewal.ExponentialMemoryless
import Renewal.ExponentialClockTail

/-!
# Finite races of independent exponential clocks

This module begins the measure-theoretic superposition bridge used by the
finite-block graphical coupling.  The first result identifies the minimum of
two independent positive exponential clocks with an exponential clock whose
rate is the sum.
-/

open MeasureTheory ProbabilityTheory Set

namespace Renewal.ExponentialRace

noncomputable section

/-- The minimum of two independent exponential clocks has the sum rate. -/
theorem expMeasure_prod_map_min
    (leftRate rightRate : ℝ)
    (hleft : 0 < leftRate) (hright : 0 < rightRate) :
    ((expMeasure leftRate).prod (expMeasure rightRate)).map
        (fun pair : ℝ × ℝ => min pair.1 pair.2) =
      expMeasure (leftRate + rightRate) := by
  let source := (expMeasure leftRate).prod (expMeasure rightRate)
  letI : IsProbabilityMeasure (expMeasure leftRate) :=
    isProbabilityMeasure_expMeasure hleft
  letI : IsProbabilityMeasure (expMeasure rightRate) :=
    isProbabilityMeasure_expMeasure hright
  letI : IsProbabilityMeasure source := by
    dsimp [source]
    infer_instance
  letI : IsProbabilityMeasure
      (expMeasure (leftRate + rightRate)) :=
    isProbabilityMeasure_expMeasure (add_pos hleft hright)
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply (measurable_fst.min measurable_snd) measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top source _) (measure_ne_top
      (expMeasure (leftRate + rightRate)) _)).mp
  change source.real
      ((fun pair : ℝ × ℝ => min pair.1 pair.2) ⁻¹' Iic t) =
    (expMeasure (leftRate + rightRate)).real (Iic t)
  by_cases ht : 0 ≤ t
  · have hpreimage :
        ((fun pair : ℝ × ℝ => min pair.1 pair.2) ⁻¹' Ioi t) =
          Ioi t ×ˢ Ioi t := by
      ext pair
      simp
    have htailSource :
        source.real
            ((fun pair : ℝ × ℝ => min pair.1 pair.2) ⁻¹' Ioi t) =
          Real.exp (-(leftRate * t)) *
            Real.exp (-(rightRate * t)) := by
      rw [hpreimage]
      change ENNReal.toReal
        (((expMeasure leftRate).prod (expMeasure rightRate))
          (Ioi t ×ˢ Ioi t)) = _
      rw [Measure.prod_prod, ENNReal.toReal_mul]
      rw [show ENNReal.toReal (expMeasure leftRate (Ioi t)) =
          (expMeasure leftRate).real (Ioi t) by rfl,
        show ENNReal.toReal (expMeasure rightRate (Ioi t)) =
          (expMeasure rightRate).real (Ioi t) by rfl,
        Renewal.ExponentialCompensator.expMeasure_real_Ioi
          leftRate t hleft ht,
        Renewal.ExponentialCompensator.expMeasure_real_Ioi
          rightRate t hright ht]
    have hsourceCompl :=
      measureReal_compl (μ := source)
        (show MeasurableSet
          ((fun pair : ℝ × ℝ => min pair.1 pair.2) ⁻¹' Iic t) from
            measurableSet_Iic.preimage
              (measurable_fst.min measurable_snd))
    have htarget :
        (expMeasure (leftRate + rightRate)).real (Iic t) =
          1 - Real.exp (-((leftRate + rightRate) * t)) := by
      rw [← cdf_eq_real,
        cdf_expMeasure_eq (add_pos hleft hright)]
      simp [ht]
    rw [show
        ((fun pair : ℝ × ℝ => min pair.1 pair.2) ⁻¹' Iic t)ᶜ =
          (fun pair : ℝ × ℝ => min pair.1 pair.2) ⁻¹' Ioi t by
        ext pair
        simp] at hsourceCompl
    rw [htailSource] at hsourceCompl
    have huniv : source.real (Set.univ : Set (ℝ × ℝ)) = 1 := by
      simp
    rw [huniv] at hsourceCompl
    have hsourceCDF :
        source.real
            ((fun pair : ℝ × ℝ => min pair.1 pair.2) ⁻¹' Iic t) =
          1 - (Real.exp (-(leftRate * t)) *
            Real.exp (-(rightRate * t))) := by
      linarith
    rw [hsourceCDF, htarget]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  · have htneg : t < 0 := lt_of_not_ge ht
    have hsubset :
        ((fun pair : ℝ × ℝ => min pair.1 pair.2) ⁻¹' Iic t) ⊆
          (Iic 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Iic 0) := by
      intro pair hpair
      simp only [mem_preimage, mem_Iic] at hpair
      simp only [mem_union, mem_prod, mem_Iic, mem_univ, and_true,
        true_and]
      exact (min_le_iff.mp hpair).elim
        (fun h => Or.inl (h.trans htneg.le))
        (fun h => Or.inr (h.trans htneg.le))
    have hleftNull :
        source (Iic 0 ×ˢ (Set.univ : Set ℝ)) = 0 := by
      dsimp [source]
      rw [Measure.prod_prod, Renewal.FinitePDMP.expMeasure_Iic_zero
        leftRate hleft]
      simp
    have hrightNull :
        source ((Set.univ : Set ℝ) ×ˢ Iic 0) = 0 := by
      dsimp [source]
      rw [Measure.prod_prod, Renewal.FinitePDMP.expMeasure_Iic_zero
        rightRate hright]
      simp
    have hsourceZero :
        source
            ((fun pair : ℝ × ℝ => min pair.1 pair.2) ⁻¹' Iic t) = 0 := by
      apply measure_mono_null hsubset
      rw [measure_union_null hleftNull hrightNull]
    have htargetZero :
        expMeasure (leftRate + rightRate) (Iic t) = 0 :=
      measure_mono_null (Iic_subset_Iic.mpr htneg.le)
        (Renewal.FinitePDMP.expMeasure_Iic_zero
          (leftRate + rightRate) (add_pos hleft hright))
    change ENNReal.toReal
        (source
          ((fun pair : ℝ × ℝ => min pair.1 pair.2) ⁻¹' Iic t)) =
      ENNReal.toReal (expMeasure (leftRate + rightRate) (Iic t))
    rw [hsourceZero, htargetZero]

/-- In a two-clock exponential race, the left clock wins with probability
equal to its rate divided by the total rate. -/
theorem expMeasure_prod_fst_lt_snd
    (leftRate rightRate : ℝ)
    (hleft : 0 < leftRate) (hright : 0 < rightRate) :
    (expMeasure leftRate).prod (expMeasure rightRate)
        {pair : ℝ × ℝ | pair.1 < pair.2} =
      ENNReal.ofReal (leftRate / (leftRate + rightRate)) := by
  letI : IsProbabilityMeasure (expMeasure leftRate) :=
    isProbabilityMeasure_expMeasure hleft
  letI : IsProbabilityMeasure (expMeasure rightRate) :=
    isProbabilityMeasure_expMeasure hright
  have hset : MeasurableSet {pair : ℝ × ℝ | pair.1 < pair.2} :=
    measurableSet_lt measurable_fst measurable_snd
  rw [Measure.prod_apply hset]
  have hsection :
      ∀ᵐ x ∂expMeasure leftRate,
        expMeasure rightRate
            (Prod.mk x ⁻¹' {pair : ℝ × ℝ | pair.1 < pair.2}) =
          ENNReal.ofReal (Real.exp (-(rightRate * x))) := by
    filter_upwards [Renewal.FinitePDMP.ae_expMeasure_pos
      leftRate hleft] with x hx
    have hpreimage :
        Prod.mk x ⁻¹' {pair : ℝ × ℝ | pair.1 < pair.2} = Ioi x := by
      ext y
      simp
    rw [hpreimage,
      Renewal.ExponentialMemoryless.expMeasure_Ioi
        rightRate x hright hx.le]
  rw [lintegral_congr_ae hsection]
  have hintegrable :
      Integrable (fun x : ℝ => Real.exp (-(rightRate * x)))
        (expMeasure leftRate) := by
    convert Renewal.FinitePDMP.integrable_exp_neg_coordinate
      leftRate rightRate hleft hright.le using 1
    funext x
    congr 1
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hintegrable
    (ae_of_all _ fun x => (Real.exp_pos _).le)]
  congr 1
  convert Renewal.FinitePDMP.integral_exp_neg_mul_expMeasure
    leftRate rightRate hleft hright.le using 1 with x
  congr 1
  ring

/-- Exponentially tilting a rate-`leftRate` clock by the survival of an
independent rate-`rightRate` competitor produces the summed-rate clock,
scaled by the left winning probability.  This is the submeasure form of the
joint winner/minimum race law. -/
theorem expMeasure_withDensity_competitorSurvival
    (leftRate rightRate : ℝ)
    (hleft : 0 < leftRate) (hright : 0 < rightRate) :
    (expMeasure leftRate).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-(rightRate * x)))) =
      ENNReal.ofReal (leftRate / (leftRate + rightRate)) •
        expMeasure (leftRate + rightRate) := by
  have hsurvival : Measurable
      (fun x : ℝ => ENNReal.ofReal (Real.exp (-(rightRate * x)))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp
        (measurable_const.mul measurable_id).neg)
  have hleftPDF : Measurable (gammaPDF 1 leftRate) := by
    simpa only [gammaPDF] using
      ENNReal.measurable_ofReal.comp
        (measurable_gammaPDFReal 1 leftRate)
  have htotalPDF :
      Measurable (gammaPDF 1 (leftRate + rightRate)) := by
    simpa only [gammaPDF] using
      ENNReal.measurable_ofReal.comp
        (measurable_gammaPDFReal 1 (leftRate + rightRate))
  unfold expMeasure gammaMeasure
  rw [← withDensity_mul volume hleftPDF hsurvival]
  rw [← withDensity_smul
    (μ := volume)
    (ENNReal.ofReal (leftRate / (leftRate + rightRate))) htotalPDF]
  congr 1
  funext x
  change gammaPDF 1 leftRate x *
      ENNReal.ofReal (Real.exp (-(rightRate * x))) =
    ENNReal.ofReal (leftRate / (leftRate + rightRate)) *
      gammaPDF 1 (leftRate + rightRate) x
  by_cases hx : 0 ≤ x
  · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx]
    norm_num [Real.rpow_zero, Real.Gamma_one]
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hexp :
        Real.exp (-(leftRate * x)) *
            Real.exp (-(rightRate * x)) =
          Real.exp (-((leftRate + rightRate) * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_assoc, hexp]
    field_simp [(add_pos hleft hright).ne']
  · have hxneg : x < 0 := lt_of_not_ge hx
    rw [gammaPDF_of_neg hxneg, gammaPDF_of_neg hxneg]
    simp

/-- The subprobability law of the left clock's timestamp on the event that
it wins is exactly the competitor-survival tilt of its exponential law. -/
theorem expMeasure_prod_restrict_fst_lt_snd_map_fst
    (leftRate rightRate : ℝ)
    (hleft : 0 < leftRate) (hright : 0 < rightRate) :
    (((expMeasure leftRate).prod (expMeasure rightRate)).restrict
        {pair : ℝ × ℝ | pair.1 < pair.2}).map Prod.fst =
      (expMeasure leftRate).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-(rightRate * x)))) := by
  letI : IsProbabilityMeasure (expMeasure leftRate) :=
    isProbabilityMeasure_expMeasure hleft
  letI : IsProbabilityMeasure (expMeasure rightRate) :=
    isProbabilityMeasure_expMeasure hright
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_fst hs]
  rw [Measure.restrict_apply (hs.preimage measurable_fst)]
  rw [withDensity_apply _ hs]
  have hevent :
      MeasurableSet
        (Prod.fst ⁻¹' s ∩ {pair : ℝ × ℝ | pair.1 < pair.2}) :=
    (hs.preimage measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  rw [Measure.prod_apply hevent]
  rw [← lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [Renewal.FinitePDMP.ae_expMeasure_pos
    leftRate hleft] with x hx
  by_cases hxs : x ∈ s
  · have hsection :
        Prod.mk x ⁻¹'
            (Prod.fst ⁻¹' s ∩
              {pair : ℝ × ℝ | pair.1 < pair.2}) =
          Ioi x := by
      ext y
      simp [hxs]
    rw [hsection,
      Renewal.ExponentialMemoryless.expMeasure_Ioi
        rightRate x hright hx.le]
    simp [hxs]
  · have hsection :
        Prod.mk x ⁻¹'
            (Prod.fst ⁻¹' s ∩
              {pair : ℝ × ℝ | pair.1 < pair.2}) =
          ∅ := by
      ext y
      simp [hxs]
    rw [hsection]
    simp [hxs]

/-- Consequently the left-winning timestamp submeasure is a fixed fraction
of the summed-rate exponential law. -/
theorem expMeasure_prod_restrict_fst_lt_snd_map_fst_eq_smul
    (leftRate rightRate : ℝ)
    (hleft : 0 < leftRate) (hright : 0 < rightRate) :
    (((expMeasure leftRate).prod (expMeasure rightRate)).restrict
        {pair : ℝ × ℝ | pair.1 < pair.2}).map Prod.fst =
      ENNReal.ofReal (leftRate / (leftRate + rightRate)) •
        expMeasure (leftRate + rightRate) := by
  rw [expMeasure_prod_restrict_fst_lt_snd_map_fst
      leftRate rightRate hleft hright,
    expMeasure_withDensity_competitorSurvival
      leftRate rightRate hleft hright]

/-- Symmetric right-winning timestamp submeasure. -/
theorem expMeasure_prod_restrict_snd_lt_fst_map_snd
    (leftRate rightRate : ℝ)
    (hleft : 0 < leftRate) (hright : 0 < rightRate) :
    (((expMeasure leftRate).prod (expMeasure rightRate)).restrict
        {pair : ℝ × ℝ | pair.2 < pair.1}).map Prod.snd =
      (expMeasure rightRate).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-(leftRate * x)))) := by
  letI : IsProbabilityMeasure (expMeasure leftRate) :=
    isProbabilityMeasure_expMeasure hleft
  letI : IsProbabilityMeasure (expMeasure rightRate) :=
    isProbabilityMeasure_expMeasure hright
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_snd hs]
  rw [Measure.restrict_apply (hs.preimage measurable_snd)]
  rw [withDensity_apply _ hs]
  have hevent :
      MeasurableSet
        (Prod.snd ⁻¹' s ∩ {pair : ℝ × ℝ | pair.2 < pair.1}) :=
    (hs.preimage measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  rw [Measure.prod_apply_symm hevent]
  rw [← lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [Renewal.FinitePDMP.ae_expMeasure_pos
    rightRate hright] with x hx
  by_cases hxs : x ∈ s
  · have hsection :
        (fun y : ℝ => (y, x)) ⁻¹'
            (Prod.snd ⁻¹' s ∩
              {pair : ℝ × ℝ | pair.2 < pair.1}) =
          Ioi x := by
      ext y
      simp [hxs]
    rw [hsection,
      Renewal.ExponentialMemoryless.expMeasure_Ioi
        leftRate x hleft hx.le]
    simp [hxs]
  · have hsection :
        (fun y : ℝ => (y, x)) ⁻¹'
            (Prod.snd ⁻¹' s ∩
              {pair : ℝ × ℝ | pair.2 < pair.1}) =
          ∅ := by
      ext y
      simp [hxs]
    rw [hsection]
    simp [hxs]

/-- The right-winning timestamp is the complementary fixed fraction of the
same summed-rate exponential clock. -/
theorem expMeasure_prod_restrict_snd_lt_fst_map_snd_eq_smul
    (leftRate rightRate : ℝ)
    (hleft : 0 < leftRate) (hright : 0 < rightRate) :
    (((expMeasure leftRate).prod (expMeasure rightRate)).restrict
        {pair : ℝ × ℝ | pair.2 < pair.1}).map Prod.snd =
      ENNReal.ofReal (rightRate / (leftRate + rightRate)) •
        expMeasure (leftRate + rightRate) := by
  rw [expMeasure_prod_restrict_snd_lt_fst_map_snd
      leftRate rightRate hleft hright,
    expMeasure_withDensity_competitorSurvival
      rightRate leftRate hright hleft]
  simp only [add_comm]

/-- Independent exponential clocks tie with probability zero. -/
theorem expMeasure_prod_eq_zero
    (leftRate rightRate : ℝ)
    (hright : 0 < rightRate) :
    (expMeasure leftRate).prod (expMeasure rightRate)
        {pair : ℝ × ℝ | pair.1 = pair.2} = 0 := by
  letI : IsProbabilityMeasure (expMeasure rightRate) :=
    isProbabilityMeasure_expMeasure hright
  have hevent :
      MeasurableSet {pair : ℝ × ℝ | pair.1 = pair.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply hevent]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [] with x
  have hsection :
      Prod.mk x ⁻¹' {pair : ℝ × ℝ | pair.1 = pair.2} = {x} := by
    ext y
    simp [eq_comm]
  rw [hsection]
  simp [expMeasure, gammaMeasure]

/-- The winning time and winning side in a two-clock race.  Ties are sent to
the right side; the tie event is null for positive exponential clocks. -/
def twoClockRaceOutcome (pair : ℝ × ℝ) : ℝ × Bool :=
  if pair.1 < pair.2 then (pair.1, true) else (pair.2, false)

theorem measurable_twoClockRaceOutcome :
    Measurable twoClockRaceOutcome := by
  unfold twoClockRaceOutcome
  apply Measurable.ite
    (measurableSet_lt measurable_fst measurable_snd)
  · exact measurable_fst.prodMk measurable_const
  · exact measurable_snd.prodMk measurable_const

/-- The categorical law of the winner in a two-clock exponential race. -/
def twoClockWinnerMeasure (leftRate rightRate : ℝ) : Measure Bool :=
  ENNReal.ofReal (leftRate / (leftRate + rightRate)) • Measure.dirac true +
    ENNReal.ofReal (rightRate / (leftRate + rightRate)) • Measure.dirac false

theorem twoClockWinnerMeasure_apply
    (leftRate rightRate : ℝ) (t : Set Bool) (ht : MeasurableSet t) :
    twoClockWinnerMeasure leftRate rightRate t =
      ENNReal.ofReal (leftRate / (leftRate + rightRate)) *
          t.indicator 1 true +
        ENNReal.ofReal (rightRate / (leftRate + rightRate)) *
          t.indicator 1 false := by
  simp [twoClockWinnerMeasure, Measure.dirac_apply' _ ht]

theorem twoClockWinnerMeasure_univ
    (leftRate rightRate : ℝ)
    (hleft : 0 < leftRate) (hright : 0 < rightRate) :
    twoClockWinnerMeasure leftRate rightRate Set.univ = 1 := by
  rw [twoClockWinnerMeasure_apply _ _ _ MeasurableSet.univ]
  simp only [Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add
    (div_nonneg hleft.le (add_pos hleft hright).le)
    (div_nonneg hright.le (add_pos hleft hright).le)]
  have hsum :
      leftRate / (leftRate + rightRate) +
          rightRate / (leftRate + rightRate) = 1 := by
    field_simp [(add_pos hleft hright).ne']
  rw [hsum, ENNReal.ofReal_one]

/-- The winning time is independent of the winning side: the former has the
summed exponential rate, while the latter chooses a side proportionally to
its rate.  This is the exact joint two-clock exponential-race law. -/
theorem expMeasure_prod_map_twoClockRaceOutcome
    (leftRate rightRate : ℝ)
    (hleft : 0 < leftRate) (hright : 0 < rightRate) :
    ((expMeasure leftRate).prod (expMeasure rightRate)).map
        twoClockRaceOutcome =
      (expMeasure (leftRate + rightRate)).prod
        (twoClockWinnerMeasure leftRate rightRate) := by
  let source := (expMeasure leftRate).prod (expMeasure rightRate)
  letI : IsProbabilityMeasure (expMeasure leftRate) :=
    isProbabilityMeasure_expMeasure hleft
  letI : IsProbabilityMeasure (expMeasure rightRate) :=
    isProbabilityMeasure_expMeasure hright
  letI : IsProbabilityMeasure (expMeasure (leftRate + rightRate)) :=
    isProbabilityMeasure_expMeasure (add_pos hleft hright)
  have htie :
      source {pair : ℝ × ℝ | pair.1 = pair.2} = 0 := by
    exact expMeasure_prod_eq_zero leftRate rightRate hright
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply measurable_twoClockRaceOutcome (hs.prod ht),
    Measure.prod_prod]
  by_cases htrue : true ∈ t
  · by_cases hfalse : false ∈ t
    · have htuniv : t = Set.univ := by
        ext b
        cases b <;> simp [htrue, hfalse]
      subst t
      have hpreimage :
          twoClockRaceOutcome ⁻¹' (s ×ˢ (Set.univ : Set Bool)) =
            (fun pair : ℝ × ℝ => min pair.1 pair.2) ⁻¹' s := by
        ext pair
        by_cases hp : pair.1 < pair.2
        · simp [twoClockRaceOutcome, hp, min_eq_left hp.le]
        · have hle : pair.2 ≤ pair.1 := le_of_not_gt hp
          simp [twoClockRaceOutcome, hp, min_eq_right hle]
      rw [hpreimage]
      have hmin := congrArg (fun μ : Measure ℝ => μ s)
        (expMeasure_prod_map_min
          leftRate rightRate hleft hright)
      change
        (Measure.map (fun pair : ℝ × ℝ => min pair.1 pair.2)
            ((expMeasure leftRate).prod (expMeasure rightRate))) s =
          expMeasure (leftRate + rightRate) s at hmin
      rw [Measure.map_apply
        (measurable_fst.min measurable_snd) hs] at hmin
      rw [hmin, twoClockWinnerMeasure_univ
        leftRate rightRate hleft hright, mul_one]
    · have hpreimage :
          twoClockRaceOutcome ⁻¹' (s ×ˢ t) =
            Prod.fst ⁻¹' s ∩
              {pair : ℝ × ℝ | pair.1 < pair.2} := by
        ext pair
        by_cases hp : pair.1 < pair.2 <;>
          simp [twoClockRaceOutcome, hp, htrue, hfalse]
      rw [hpreimage]
      have hmap := congrArg (fun μ : Measure ℝ => μ s)
        (expMeasure_prod_restrict_fst_lt_snd_map_fst_eq_smul
          leftRate rightRate hleft hright)
      change
        (Measure.map Prod.fst
          (((expMeasure leftRate).prod (expMeasure rightRate)).restrict
            {pair : ℝ × ℝ | pair.1 < pair.2})) s =
          (ENNReal.ofReal (leftRate / (leftRate + rightRate)) •
            expMeasure (leftRate + rightRate)) s at hmap
      rw [Measure.map_apply measurable_fst hs,
        Measure.restrict_apply
          (hs.preimage measurable_fst),
        Measure.smul_apply] at hmap
      rw [hmap, twoClockWinnerMeasure_apply _ _ _ ht,
        Set.indicator_of_mem htrue, Set.indicator_of_notMem hfalse]
      simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
      exact mul_comm _ _
  · by_cases hfalse : false ∈ t
    · have hpreimage :
          twoClockRaceOutcome ⁻¹' (s ×ˢ t) =
            (Prod.snd ⁻¹' s ∩
              {pair : ℝ × ℝ | pair.2 < pair.1}) ∪
            (Prod.snd ⁻¹' s ∩
              {pair : ℝ × ℝ | pair.1 = pair.2}) := by
        ext pair
        by_cases hp : pair.1 < pair.2
        · simp [twoClockRaceOutcome, hp, htrue, hp.le, hp.ne]
        · have hle : pair.2 ≤ pair.1 := le_of_not_gt hp
          rcases hle.eq_or_lt with heq | hlt
          · simp [twoClockRaceOutcome, hfalse, heq]
          · simp [twoClockRaceOutcome, hp, hfalse, hlt, hlt.ne']
      rw [hpreimage]
      have hstrictMeas :
          MeasurableSet
            (Prod.snd ⁻¹' s ∩
              {pair : ℝ × ℝ | pair.2 < pair.1}) :=
        (hs.preimage measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
      have htieMeas :
          MeasurableSet
            (Prod.snd ⁻¹' s ∩
              {pair : ℝ × ℝ | pair.1 = pair.2}) :=
        (hs.preimage measurable_snd).inter
          (measurableSet_eq_fun measurable_fst measurable_snd)
      have htiePart :
          source
              (Prod.snd ⁻¹' s ∩
                {pair : ℝ × ℝ | pair.1 = pair.2}) = 0 :=
        measure_mono_null inter_subset_right htie
      have hdisjoint :
          Disjoint
            (Prod.snd ⁻¹' s ∩
              {pair : ℝ × ℝ | pair.2 < pair.1})
            (Prod.snd ⁻¹' s ∩
              {pair : ℝ × ℝ | pair.1 = pair.2}) := by
        rw [Set.disjoint_left]
        intro pair hstrict htie'
        exact hstrict.2.ne htie'.2.symm
      rw [measure_union hdisjoint htieMeas, htiePart, add_zero]
      have hmap := congrArg (fun μ : Measure ℝ => μ s)
        (expMeasure_prod_restrict_snd_lt_fst_map_snd_eq_smul
          leftRate rightRate hleft hright)
      change
        (Measure.map Prod.snd
          (((expMeasure leftRate).prod (expMeasure rightRate)).restrict
            {pair : ℝ × ℝ | pair.2 < pair.1})) s =
          (ENNReal.ofReal (rightRate / (leftRate + rightRate)) •
            expMeasure (leftRate + rightRate)) s at hmap
      rw [Measure.map_apply measurable_snd hs,
        Measure.restrict_apply (hs.preimage measurable_snd),
        Measure.smul_apply] at hmap
      rw [hmap, twoClockWinnerMeasure_apply _ _ _ ht,
        Set.indicator_of_notMem htrue, Set.indicator_of_mem hfalse]
      simp only [Pi.one_apply, mul_zero, mul_one, zero_add]
      exact mul_comm _ _
    · have htempty : t = ∅ := by
        ext b
        cases b <;> simp [htrue, hfalse]
      subst t
      simp

/-- Race a fresh exponential clock against an independent exponential clock
that already carries an independent label.  The new winning time remains
independent of the pair consisting of the winning side and the old label. -/
def twoClockRaceWithLabel {Label : Type*}
    (sample : ℝ × (ℝ × Label)) : ℝ × (Bool × Label) :=
  let race := twoClockRaceOutcome (sample.1, sample.2.1)
  (race.1, (race.2, sample.2.2))

theorem measurable_twoClockRaceWithLabel
    {Label : Type*} [MeasurableSpace Label] :
    Measurable (twoClockRaceWithLabel (Label := Label)) := by
  have hrace :
      Measurable
        (fun sample : ℝ × (ℝ × Label) =>
          twoClockRaceOutcome (sample.1, sample.2.1)) :=
    measurable_twoClockRaceOutcome.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact hrace.fst.prodMk
    (hrace.snd.prodMk (measurable_snd.comp measurable_snd))

/-- Labeled form of the exact two-clock race law. -/
theorem expMeasure_prod_prod_map_twoClockRaceWithLabel
    {Label : Type*} [MeasurableSpace Label]
    (labelLaw : Measure Label) [IsProbabilityMeasure labelLaw]
    (leftRate rightRate : ℝ)
    (hleft : 0 < leftRate) (hright : 0 < rightRate) :
    ((expMeasure leftRate).prod
        ((expMeasure rightRate).prod labelLaw)).map
        (twoClockRaceWithLabel (Label := Label)) =
      (expMeasure (leftRate + rightRate)).prod
        ((twoClockWinnerMeasure leftRate rightRate).prod labelLaw) := by
  letI : IsProbabilityMeasure (expMeasure leftRate) :=
    isProbabilityMeasure_expMeasure hleft
  letI : IsProbabilityMeasure (expMeasure rightRate) :=
    isProbabilityMeasure_expMeasure hright
  letI : IsProbabilityMeasure (expMeasure (leftRate + rightRate)) :=
    isProbabilityMeasure_expMeasure (add_pos hleft hright)
  have hwinner :
      IsProbabilityMeasure
        (twoClockWinnerMeasure leftRate rightRate) := by
    refine ⟨twoClockWinnerMeasure_univ
      leftRate rightRate hleft hright⟩
  letI : IsProbabilityMeasure
      (twoClockWinnerMeasure leftRate rightRate) := hwinner
  let source :=
    ((expMeasure leftRate).prod (expMeasure rightRate)).prod labelLaw
  let split :
      (ℝ × ℝ) × Label → ℝ × (Bool × Label) :=
    fun sample =>
      ((twoClockRaceOutcome sample.1).1,
        ((twoClockRaceOutcome sample.1).2, sample.2))
  have hsourceAssoc :
      ((expMeasure leftRate).prod
          ((expMeasure rightRate).prod labelLaw)).map
          MeasurableEquiv.prodAssoc.symm =
        source := by
    apply MeasurableEquiv.prodAssoc.map_measurableEquiv_injective
    calc
      (((expMeasure leftRate).prod
          ((expMeasure rightRate).prod labelLaw)).map
          MeasurableEquiv.prodAssoc.symm).map
          MeasurableEquiv.prodAssoc =
        (expMeasure leftRate).prod
          ((expMeasure rightRate).prod labelLaw) :=
            MeasurableEquiv.map_map_symm MeasurableEquiv.prodAssoc
      _ = source.map MeasurableEquiv.prodAssoc := by
        symm
        exact Measure.prodAssoc_prod
  have hmapProduct :
      source.map
          (Prod.map twoClockRaceOutcome (id : Label → Label)) =
        (((expMeasure leftRate).prod
            (expMeasure rightRate)).map twoClockRaceOutcome).prod
          labelLaw := by
    rw [← Measure.map_prod_map]
    simp
    · exact measurable_twoClockRaceOutcome
    · exact measurable_id
  calc
    ((expMeasure leftRate).prod
        ((expMeasure rightRate).prod labelLaw)).map
        (twoClockRaceWithLabel (Label := Label)) =
        (((expMeasure leftRate).prod
          ((expMeasure rightRate).prod labelLaw)).map
          MeasurableEquiv.prodAssoc.symm).map split := by
            rw [Measure.map_map]
            · rfl
            · exact (measurable_twoClockRaceOutcome.comp
                measurable_fst).fst.prodMk
                  ((measurable_twoClockRaceOutcome.comp
                    measurable_fst).snd.prodMk measurable_snd)
            · exact MeasurableEquiv.prodAssoc.symm.measurable
    _ = source.map split := by rw [hsourceAssoc]
    _ = (source.map
          (Prod.map twoClockRaceOutcome
            (id : Label → Label))).map
          MeasurableEquiv.prodAssoc := by
            rw [Measure.map_map]
            · rfl
            · exact MeasurableEquiv.prodAssoc.measurable
            · exact measurable_twoClockRaceOutcome.prodMap measurable_id
    _ = ((((expMeasure leftRate).prod
          (expMeasure rightRate)).map twoClockRaceOutcome).prod
          labelLaw).map MeasurableEquiv.prodAssoc := by
            rw [hmapProduct]
    _ = (((expMeasure (leftRate + rightRate)).prod
          (twoClockWinnerMeasure leftRate rightRate)).prod
          labelLaw).map MeasurableEquiv.prodAssoc := by
            rw [expMeasure_prod_map_twoClockRaceOutcome
              leftRate rightRate hleft hright]
    _ = (expMeasure (leftRate + rightRate)).prod
          ((twoClockWinnerMeasure leftRate rightRate).prod labelLaw) :=
            Measure.prodAssoc_prod

/-- Minimum of a nonempty finite vector, exposed recursively through its
first coordinate. -/
def finClockMin : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, clock => clock 0
  | n + 1, clock =>
      min (clock 0) (finClockMin n (Fin.tail clock))

theorem measurable_finClockMin (n : ℕ) :
    Measurable (finClockMin n) := by
  induction n with
  | zero =>
      simpa [finClockMin] using
        (measurable_pi_apply (0 : Fin 1) :
          Measurable (fun clock : Fin 1 → ℝ => clock 0))
  | succ n ih =>
      simpa [finClockMin] using
        (measurable_pi_apply (0 : Fin (n + 2))).min
          (ih.comp (by fun_prop :
            Measurable (fun clock : Fin (n + 2) → ℝ =>
              Fin.tail clock)))

/-- Recursive winning coordinate, with ties broken toward the tail. -/
def finClockWinner : (n : ℕ) → (Fin (n + 1) → ℝ) → Fin (n + 1)
  | 0, _ => 0
  | n + 1, clock =>
      if clock 0 < finClockMin n (Fin.tail clock) then
        0
      else
        (finClockWinner n (Fin.tail clock)).succ

theorem measurable_finClockWinner (n : ℕ) :
    Measurable (finClockWinner n) := by
  induction n with
  | zero =>
      exact measurable_const
  | succ n ih =>
      change Measurable
        (fun clock : Fin (n + 2) → ℝ =>
          if clock 0 < finClockMin n (Fin.tail clock) then
            0
          else
            (finClockWinner n (Fin.tail clock)).succ)
      apply Measurable.ite
        (measurableSet_lt (measurable_pi_apply 0)
          ((measurable_finClockMin n).comp (by fun_prop)))
      · exact measurable_const
      · exact ((measurable_of_finite Fin.succ).comp
          (ih.comp (by fun_prop)))

/-- Joint winning time and winning coordinate of a finite clock vector. -/
def finClockOutcome (n : ℕ) (clock : Fin (n + 1) → ℝ) :
    ℝ × Fin (n + 1) :=
  (finClockMin n clock, finClockWinner n clock)

theorem measurable_finClockOutcome (n : ℕ) :
    Measurable (finClockOutcome n) :=
  (measurable_finClockMin n).prodMk (measurable_finClockWinner n)

/-- Insert the result of the first-versus-tail race into the full coordinate
type. -/
def prependWinnerLabel {n : ℕ} : Bool × Fin (n + 1) → Fin (n + 2)
  | (true, _) => 0
  | (false, i) => i.succ

theorem measurable_prependWinnerLabel {n : ℕ} :
    Measurable (prependWinnerLabel (n := n)) :=
  measurable_of_finite _

/-- Recursive categorical law of the winning coordinate. -/
def finClockWinnerMeasure :
    (n : ℕ) → (Fin (n + 1) → ℝ) → Measure (Fin (n + 1))
  | 0, _ => Measure.dirac 0
  | n + 1, rate =>
      let tailRate : Fin (n + 1) → ℝ := fun i => rate i.succ
      ((twoClockWinnerMeasure (rate 0) (∑ i, tailRate i)).prod
        (finClockWinnerMeasure n tailRate)).map prependWinnerLabel

theorem finClockWinnerMeasure_isProbability
    (n : ℕ) (rate : Fin (n + 1) → ℝ)
    (hrate : ∀ i, 0 < rate i) :
    IsProbabilityMeasure (finClockWinnerMeasure n rate) := by
  induction n with
  | zero =>
      simp [finClockWinnerMeasure]
      infer_instance
  | succ n ih =>
      let tailRate : Fin (n + 1) → ℝ := fun i => rate i.succ
      have htailRate : ∀ i, 0 < tailRate i := fun i => hrate i.succ
      have htailSum : 0 < ∑ i, tailRate i :=
        Finset.sum_pos (fun i _ => htailRate i)
          Finset.univ_nonempty
      letI : IsProbabilityMeasure
          (twoClockWinnerMeasure (rate 0) (∑ i, tailRate i)) :=
        ⟨twoClockWinnerMeasure_univ
          (rate 0) (∑ i, tailRate i) (hrate 0) htailSum⟩
      letI : IsProbabilityMeasure
          (finClockWinnerMeasure n tailRate) :=
        ih tailRate htailRate
      refine ⟨?_⟩
      change
        (((twoClockWinnerMeasure (rate 0) (∑ i, tailRate i)).prod
          (finClockWinnerMeasure n tailRate)).map
            prependWinnerLabel) Set.univ = 1
      rw [Measure.map_apply measurable_prependWinnerLabel
        MeasurableSet.univ]
      simp

/-- The minimum of any nonempty finite independent exponential family is
exponential with rate equal to the sum of the coordinate rates. -/
theorem pi_expMeasure_map_finClockMin
    (n : ℕ) (rate : Fin (n + 1) → ℝ)
    (hrate : ∀ i, 0 < rate i) :
    (Measure.pi (fun i => expMeasure (rate i))).map (finClockMin n) =
      expMeasure (∑ i, rate i) := by
  induction n with
  | zero =>
      letI (i : Fin 1) : IsProbabilityMeasure (expMeasure (rate i)) :=
        isProbabilityMeasure_expMeasure (hrate i)
      have heval :=
        (MeasureTheory.measurePreserving_eval
          (μ := fun i : Fin 1 => expMeasure (rate i)) (0 : Fin 1)).map_eq
      simpa [finClockMin] using heval
  | succ n ih =>
      let tailRate : Fin (n + 1) → ℝ := fun i => rate i.succ
      have htailRate : ∀ i, 0 < tailRate i := fun i => hrate i.succ
      have htailSum : 0 < ∑ i, tailRate i :=
        Finset.sum_pos (fun i _ => htailRate i)
          Finset.univ_nonempty
      let fullLaw : Measure (Fin (n + 2) → ℝ) :=
        Measure.pi (fun i => expMeasure (rate i))
      let tailLaw : Measure (Fin (n + 1) → ℝ) :=
        Measure.pi (fun i => expMeasure (tailRate i))
      letI (i : Fin (n + 2)) :
          IsProbabilityMeasure (expMeasure (rate i)) :=
        isProbabilityMeasure_expMeasure (hrate i)
      letI (i : Fin (n + 1)) :
          IsProbabilityMeasure (expMeasure (tailRate i)) :=
        isProbabilityMeasure_expMeasure (htailRate i)
      letI : IsProbabilityMeasure fullLaw := by
        dsimp [fullLaw]
        infer_instance
      letI : IsProbabilityMeasure tailLaw := by
        dsimp [tailLaw]
        infer_instance
      let split :=
        MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 2) => ℝ) (0 : Fin (n + 2))
      have hsplit :
          fullLaw.map split =
            (expMeasure (rate 0)).prod tailLaw := by
        have h :=
          (measurePreserving_piFinSuccAbove
            (μ := fun i : Fin (n + 2) => expMeasure (rate i))
            (0 : Fin (n + 2))).map_eq
        simpa [fullLaw, tailLaw, tailRate, split] using h
      have htail :
          tailLaw.map (finClockMin n) =
            expMeasure (∑ i, tailRate i) := by
        simpa [tailLaw] using ih tailRate htailRate
      have hmapProduct :
          (expMeasure (rate 0)).prod
              (tailLaw.map (finClockMin n)) =
            ((expMeasure (rate 0)).prod tailLaw).map
              (Prod.map id (finClockMin n)) := by
        simpa using
          (Measure.map_prod_map
            (expMeasure (rate 0)) tailLaw
            measurable_id (measurable_finClockMin n))
      calc
        (Measure.pi (fun i => expMeasure (rate i))).map
            (finClockMin (n + 1)) =
            fullLaw.map (finClockMin (n + 1)) := by rfl
        _ = (fullLaw.map split).map
              (fun pair => min pair.1 (finClockMin n pair.2)) := by
            rw [Measure.map_map]
            · rfl
            · exact measurable_fst.min
                ((measurable_finClockMin n).comp measurable_snd)
            · exact split.measurable
        _ = ((expMeasure (rate 0)).prod tailLaw).map
              (fun pair => min pair.1 (finClockMin n pair.2)) := by
            rw [hsplit]
        _ = (((expMeasure (rate 0)).prod tailLaw).map
              (Prod.map id (finClockMin n))).map
                (fun pair : ℝ × ℝ => min pair.1 pair.2) := by
            rw [Measure.map_map]
            · rfl
            · exact measurable_fst.min measurable_snd
            · exact measurable_id.prodMap (measurable_finClockMin n)
        _ = ((expMeasure (rate 0)).prod
              (tailLaw.map (finClockMin n))).map
                (fun pair : ℝ × ℝ => min pair.1 pair.2) := by
            rw [← hmapProduct]
        _ = ((expMeasure (rate 0)).prod
              (expMeasure (∑ i, tailRate i))).map
                (fun pair : ℝ × ℝ => min pair.1 pair.2) := by
            rw [htail]
        _ = expMeasure (rate 0 + ∑ i, tailRate i) :=
          expMeasure_prod_map_min (rate 0) (∑ i, tailRate i)
            (hrate 0) htailSum
        _ = expMeasure (∑ i, rate i) := by
          congr 1
          symm
          simpa [tailRate] using (Fin.sum_univ_succ rate)

/-- Exact finite exponential-superposition law: for any nonempty finite
family of independent positive exponential clocks, the minimum timestamp is
independent of the winning coordinate.  Its rate is the sum of all rates,
and the coordinate law is `finClockWinnerMeasure`. -/
theorem pi_expMeasure_map_finClockOutcome
    (n : ℕ) (rate : Fin (n + 1) → ℝ)
    (hrate : ∀ i, 0 < rate i) :
    (Measure.pi (fun i => expMeasure (rate i))).map
        (finClockOutcome n) =
      (expMeasure (∑ i, rate i)).prod
        (finClockWinnerMeasure n rate) := by
  induction n with
  | zero =>
      letI (i : Fin 1) : IsProbabilityMeasure (expMeasure (rate i)) :=
        isProbabilityMeasure_expMeasure (hrate i)
      have heval :=
        (MeasureTheory.measurePreserving_eval
          (μ := fun i : Fin 1 => expMeasure (rate i)) (0 : Fin 1)).map_eq
      calc
        (Measure.pi (fun i => expMeasure (rate i))).map
            (finClockOutcome 0) =
            ((Measure.pi (fun i => expMeasure (rate i))).map
              (fun clock : Fin 1 → ℝ => clock 0)).map
                (fun x : ℝ => (x, (0 : Fin 1))) := by
                  rw [Measure.map_map]
                  · rfl
                  · exact measurable_id.prodMk measurable_const
                  · exact measurable_pi_apply 0
        _ = (expMeasure (rate 0)).map
              (fun x : ℝ => (x, (0 : Fin 1))) := by
                rw [heval]
        _ = (expMeasure (rate 0)).prod (Measure.dirac (0 : Fin 1)) := by
              symm
              exact Measure.prod_dirac 0
        _ = (expMeasure (∑ i, rate i)).prod
              (finClockWinnerMeasure 0 rate) := by
                simp [finClockWinnerMeasure]
  | succ n ih =>
      let tailRate : Fin (n + 1) → ℝ := fun i => rate i.succ
      have htailRate : ∀ i, 0 < tailRate i := fun i => hrate i.succ
      have htailSum : 0 < ∑ i, tailRate i :=
        Finset.sum_pos (fun i _ => htailRate i)
          Finset.univ_nonempty
      let fullLaw : Measure (Fin (n + 2) → ℝ) :=
        Measure.pi (fun i => expMeasure (rate i))
      let tailLaw : Measure (Fin (n + 1) → ℝ) :=
        Measure.pi (fun i => expMeasure (tailRate i))
      let tailWinnerLaw : Measure (Fin (n + 1)) :=
        finClockWinnerMeasure n tailRate
      let split :=
        MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 2) => ℝ) (0 : Fin (n + 2))
      let liftTail :
          ℝ × (Fin (n + 1) → ℝ) →
            ℝ × (ℝ × Fin (n + 1)) :=
        Prod.map id (finClockOutcome n)
      let postRace :
          ℝ × (Bool × Fin (n + 1)) → ℝ × Fin (n + 2) :=
        Prod.map id prependWinnerLabel
      let combine :
          ℝ × (ℝ × Fin (n + 1)) → ℝ × Fin (n + 2) :=
        postRace ∘ twoClockRaceWithLabel
      letI (i : Fin (n + 2)) :
          IsProbabilityMeasure (expMeasure (rate i)) :=
        isProbabilityMeasure_expMeasure (hrate i)
      letI (i : Fin (n + 1)) :
          IsProbabilityMeasure (expMeasure (tailRate i)) :=
        isProbabilityMeasure_expMeasure (htailRate i)
      letI : IsProbabilityMeasure fullLaw := by
        dsimp [fullLaw]
        infer_instance
      letI : IsProbabilityMeasure tailLaw := by
        dsimp [tailLaw]
        infer_instance
      letI : IsProbabilityMeasure tailWinnerLaw :=
        finClockWinnerMeasure_isProbability n tailRate htailRate
      letI : IsProbabilityMeasure
          (twoClockWinnerMeasure (rate 0) (∑ i, tailRate i)) :=
        ⟨twoClockWinnerMeasure_univ
          (rate 0) (∑ i, tailRate i) (hrate 0) htailSum⟩
      letI : IsProbabilityMeasure
          (expMeasure (rate 0 + ∑ i, tailRate i)) :=
        isProbabilityMeasure_expMeasure (add_pos (hrate 0) htailSum)
      have hsplit :
          fullLaw.map split =
            (expMeasure (rate 0)).prod tailLaw := by
        have h :=
          (measurePreserving_piFinSuccAbove
            (μ := fun i : Fin (n + 2) => expMeasure (rate i))
            (0 : Fin (n + 2))).map_eq
        simpa [fullLaw, tailLaw, tailRate, split] using h
      have htailJoint :
          tailLaw.map (finClockOutcome n) =
            (expMeasure (∑ i, tailRate i)).prod
              tailWinnerLaw := by
        simpa [tailLaw, tailWinnerLaw] using
          ih tailRate htailRate
      have hliftMeas : Measurable liftTail := by
        exact measurable_id.prodMap (measurable_finClockOutcome n)
      have hpostMeas : Measurable postRace := by
        exact measurable_id.prodMap measurable_prependWinnerLabel
      have hcombineMeas : Measurable combine :=
        hpostMeas.comp
          (measurable_twoClockRaceWithLabel
            (Label := Fin (n + 1)))
      have hliftProduct :
          ((expMeasure (rate 0)).prod tailLaw).map liftTail =
            (expMeasure (rate 0)).prod
              (tailLaw.map (finClockOutcome n)) := by
        rw [← Measure.map_prod_map]
        simp
        · exact measurable_id
        · exact measurable_finClockOutcome n
      have hwinnerProduct :
          ((expMeasure (rate 0 + ∑ i, tailRate i)).prod
            ((twoClockWinnerMeasure (rate 0) (∑ i, tailRate i)).prod
              tailWinnerLaw)).map postRace =
            (expMeasure (rate 0 + ∑ i, tailRate i)).prod
              (finClockWinnerMeasure (n + 1) rate) := by
        rw [← Measure.map_prod_map]
        · simp only [Measure.map_id]
          congr 1
        · exact measurable_id
        · exact measurable_prependWinnerLabel
      have houtcomeSplit :
          finClockOutcome (n + 1) =
            combine ∘ Prod.map id (finClockOutcome n) ∘ split := by
        funext clock
        by_cases hfirst :
            clock 0 < finClockMin n (Fin.tail clock)
        · simp [finClockOutcome, finClockMin, finClockWinner,
            combine, postRace, split,
            twoClockRaceWithLabel, twoClockRaceOutcome,
            prependWinnerLabel, hfirst, min_eq_left hfirst.le]
        · have htail :
              finClockMin n (Fin.tail clock) ≤ clock 0 :=
            le_of_not_gt hfirst
          simp [finClockOutcome, finClockMin, finClockWinner,
            combine, postRace, split,
            twoClockRaceWithLabel, twoClockRaceOutcome,
            prependWinnerLabel, hfirst, min_eq_right htail]
      calc
        (Measure.pi (fun i => expMeasure (rate i))).map
            (finClockOutcome (n + 1)) =
            fullLaw.map (finClockOutcome (n + 1)) := by rfl
        _ = fullLaw.map
            (combine ∘ Prod.map id (finClockOutcome n) ∘ split) := by
              rw [houtcomeSplit]
        _ = ((fullLaw.map split).map liftTail).map combine := by
              change
                fullLaw.map ((combine ∘ liftTail) ∘ split) =
                  ((fullLaw.map split).map liftTail).map combine
              rw [Measure.map_map, Measure.map_map]
              · exact hcombineMeas.comp hliftMeas
              · exact split.measurable
              · exact hcombineMeas
              · exact hliftMeas
        _ = ((((expMeasure (rate 0)).prod tailLaw).map
              liftTail)).map combine := by
                rw [hsplit]
        _ = ((expMeasure (rate 0)).prod
              (tailLaw.map (finClockOutcome n))).map combine := by
                rw [hliftProduct]
        _ = ((expMeasure (rate 0)).prod
              ((expMeasure (∑ i, tailRate i)).prod
                tailWinnerLaw)).map combine := by
                  rw [htailJoint]
        _ = (((expMeasure (rate 0)).prod
              ((expMeasure (∑ i, tailRate i)).prod
                tailWinnerLaw)).map
                  (twoClockRaceWithLabel
                    (Label := Fin (n + 1)))).map postRace := by
                      rw [Measure.map_map]
                      · exact hpostMeas
                      · exact measurable_twoClockRaceWithLabel
        _ = ((expMeasure
              (rate 0 + ∑ i, tailRate i)).prod
                ((twoClockWinnerMeasure
                  (rate 0) (∑ i, tailRate i)).prod
                    tailWinnerLaw)).map postRace := by
                      rw [expMeasure_prod_prod_map_twoClockRaceWithLabel
                        tailWinnerLaw (rate 0) (∑ i, tailRate i)
                        (hrate 0) htailSum]
        _ = (expMeasure
              (rate 0 + ∑ i, tailRate i)).prod
                (finClockWinnerMeasure (n + 1) rate) :=
                  hwinnerProduct
        _ = (expMeasure (∑ i, rate i)).prod
              (finClockWinnerMeasure (n + 1) rate) := by
                congr 2
                symm
                simpa [tailRate] using (Fin.sum_univ_succ rate)

/-- The recursive winner law has the expected explicit categorical weights:
coordinate `i` wins with probability `rate i / ∑ j, rate j`. -/
theorem finClockWinnerMeasure_singleton
    (n : ℕ) (rate : Fin (n + 1) → ℝ)
    (hrate : ∀ i, 0 < rate i) (i : Fin (n + 1)) :
    finClockWinnerMeasure n rate {i} =
      ENNReal.ofReal (rate i / ∑ j, rate j) := by
  induction n with
  | zero =>
      fin_cases i
      simp [finClockWinnerMeasure]
      rw [div_self (hrate 0).ne', ENNReal.ofReal_one]
  | succ n ih =>
      let tailRate : Fin (n + 1) → ℝ := fun j => rate j.succ
      have htailRate : ∀ j, 0 < tailRate j := fun j => hrate j.succ
      have htailSum : 0 < ∑ j, tailRate j :=
        Finset.sum_pos (fun j _ => htailRate j)
          Finset.univ_nonempty
      have hfullSum :
          ∑ j, rate j = rate 0 + ∑ j, tailRate j := by
        simpa [tailRate] using Fin.sum_univ_succ rate
      letI : IsProbabilityMeasure
          (finClockWinnerMeasure n tailRate) :=
        finClockWinnerMeasure_isProbability n tailRate htailRate
      refine Fin.cases ?_ (fun j => ?_) i
      · change
          (((twoClockWinnerMeasure (rate 0) (∑ j, tailRate j)).prod
            (finClockWinnerMeasure n tailRate)).map
              prependWinnerLabel) {0} =
            ENNReal.ofReal (rate 0 / ∑ j, rate j)
        rw [Measure.map_apply measurable_prependWinnerLabel
          (measurableSet_singleton _)]
        have hpreimage :
            prependWinnerLabel ⁻¹' ({0} : Set (Fin (n + 2))) =
              ({true} : Set Bool) ×ˢ Set.univ := by
          ext pair
          rcases pair with ⟨b, k⟩
          cases b <;> simp [prependWinnerLabel]
        rw [hpreimage, Measure.prod_prod,
          twoClockWinnerMeasure_apply _ _ _
            (measurableSet_singleton _)]
        simp only [Set.indicator_of_mem (Set.mem_singleton true),
          Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
          Pi.one_apply, mul_one, mul_zero, add_zero, measure_univ, mul_one]
        rw [hfullSum]
      · change
          (((twoClockWinnerMeasure (rate 0) (∑ k, tailRate k)).prod
            (finClockWinnerMeasure n tailRate)).map
              prependWinnerLabel) {j.succ} =
            ENNReal.ofReal (rate j.succ / ∑ k, rate k)
        rw [Measure.map_apply measurable_prependWinnerLabel
          (measurableSet_singleton _)]
        have hpreimage :
            prependWinnerLabel ⁻¹' ({j.succ} : Set (Fin (n + 2))) =
              ({false} : Set Bool) ×ˢ ({j} : Set (Fin (n + 1))) := by
          ext pair
          rcases pair with ⟨b, k⟩
          cases b
          · simp [prependWinnerLabel]
          · simp [prependWinnerLabel]
            exact (Fin.succ_ne_zero j).symm
        rw [hpreimage, Measure.prod_prod,
          twoClockWinnerMeasure_apply _ _ _
            (measurableSet_singleton _)]
        simp only [
          Set.indicator_of_notMem (by decide : true ∉ ({false} : Set Bool)),
          Set.indicator_of_mem (Set.mem_singleton false),
          Pi.one_apply, mul_zero, mul_one, zero_add]
        rw [ih tailRate htailRate j]
        rw [← ENNReal.ofReal_mul
          (div_nonneg htailSum.le
            (add_pos (hrate 0) htailSum).le)]
        congr 1
        rw [hfullSum]
        change
          (∑ k, tailRate k) /
              (rate 0 + ∑ k, tailRate k) *
              (tailRate j / ∑ k, tailRate k) =
            tailRate j / (rate 0 + ∑ k, tailRate k)
        field_simp [(add_pos (hrate 0) htailSum).ne',
          htailSum.ne']

/-- Restart iteration of the finite superposition law.  If a fresh independent
finite clock vector is drawn at every step, then the complete sequence of
`(minimum gap, winning coordinate)` records is iid with the product law from
`pi_expMeasure_map_finClockOutcome`. -/
theorem infinitePi_pi_expMeasure_map_finClockOutcome
    (n : ℕ) (rate : Fin (n + 1) → ℝ)
    (hrate : ∀ i, 0 < rate i) :
    (Measure.infinitePi (fun _ : ℕ =>
      Measure.pi (fun i => expMeasure (rate i)))).map
        (fun clockVectors k => finClockOutcome n (clockVectors k)) =
      Measure.infinitePi (fun _ : ℕ =>
        (expMeasure (∑ i, rate i)).prod
          (finClockWinnerMeasure n rate)) := by
  letI (i : Fin (n + 1)) :
      IsProbabilityMeasure (expMeasure (rate i)) :=
    isProbabilityMeasure_expMeasure (hrate i)
  rw [Measure.infinitePi_map_pi]
  · congr 1
    funext k
    exact pi_expMeasure_map_finClockOutcome n rate hrate
  · intro k
    exact measurable_finClockOutcome n

/-- Transport the finite clock outcome through an explicit enumeration of an
arbitrary finite label type. -/
def finiteClockOutcomeEquiv
    {Label : Type*} [Fintype Label]
    {n : ℕ} (enumeration : Label ≃ Fin (n + 1))
    (clock : Label → ℝ) : ℝ × Label :=
  let outcome :=
    finClockOutcome n (fun i => clock (enumeration.symm i))
  (outcome.1, enumeration.symm outcome.2)

theorem measurable_finiteClockOutcomeEquiv
    {Label : Type*} [Fintype Label]
    [MeasurableSpace Label] [MeasurableSingletonClass Label]
    {n : ℕ} (enumeration : Label ≃ Fin (n + 1)) :
    Measurable (finiteClockOutcomeEquiv enumeration) := by
  have hreindex :
      Measurable
        (fun clock : Label → ℝ =>
          fun i : Fin (n + 1) => clock (enumeration.symm i)) := by
    fun_prop
  have hlabel : Measurable enumeration.symm :=
    measurable_of_finite _
  simpa only [finiteClockOutcomeEquiv] using
    ((measurable_finClockOutcome n).comp hreindex).fst.prodMk
      (hlabel.comp
        ((measurable_finClockOutcome n).comp hreindex).snd)

/-- Winner-coordinate law on an arbitrary finite label type. -/
def finiteClockWinnerMeasureEquiv
    {Label : Type*} [Fintype Label]
    [MeasurableSpace Label] [MeasurableSingletonClass Label]
    {n : ℕ} (enumeration : Label ≃ Fin (n + 1))
    (rate : Label → ℝ) : Measure Label :=
  (finClockWinnerMeasure n (fun i => rate (enumeration.symm i))).map
    enumeration.symm

/-- Enumeration-invariant finite superposition law. -/
theorem pi_expMeasure_map_finiteClockOutcomeEquiv
    {Label : Type*} [Fintype Label]
    [MeasurableSpace Label] [MeasurableSingletonClass Label]
    {n : ℕ} (enumeration : Label ≃ Fin (n + 1))
    (rate : Label → ℝ) (hrate : ∀ label, 0 < rate label) :
    (Measure.pi (fun label => expMeasure (rate label))).map
        (finiteClockOutcomeEquiv enumeration) =
      (expMeasure (∑ label, rate label)).prod
        (finiteClockWinnerMeasureEquiv enumeration rate) := by
  let finRate : Fin (n + 1) → ℝ :=
    fun i => rate (enumeration.symm i)
  have hfinRate : ∀ i, 0 < finRate i :=
    fun i => hrate (enumeration.symm i)
  let reindex :
      (Label → ℝ) → (Fin (n + 1) → ℝ) :=
    fun clock i => clock (enumeration.symm i)
  let relabel : ℝ × Fin (n + 1) → ℝ × Label :=
    Prod.map id enumeration.symm
  letI (label : Label) :
      IsProbabilityMeasure (expMeasure (rate label)) :=
    isProbabilityMeasure_expMeasure (hrate label)
  letI (i : Fin (n + 1)) :
      IsProbabilityMeasure (expMeasure (finRate i)) :=
    isProbabilityMeasure_expMeasure (hfinRate i)
  letI : IsProbabilityMeasure (finClockWinnerMeasure n finRate) :=
    finClockWinnerMeasure_isProbability n finRate hfinRate
  have hfinSum : 0 < ∑ i, finRate i :=
    Finset.sum_pos (fun i _ => hfinRate i) Finset.univ_nonempty
  letI : IsProbabilityMeasure (expMeasure (∑ i, finRate i)) :=
    isProbabilityMeasure_expMeasure hfinSum
  have hreindex :
      (Measure.pi (fun label => expMeasure (rate label))).map reindex =
        Measure.pi (fun i => expMeasure (finRate i)) := by
    have hmap :=
      (measurePreserving_piCongrLeft
        (μ := fun i : Fin (n + 1) =>
          expMeasure (finRate i)) enumeration).map_eq
    have hfun :
        ⇑(MeasurableEquiv.piCongrLeft
          (fun _ : Fin (n + 1) => ℝ) enumeration) = reindex := by
      funext clock i
      rw [MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply]
      simp [reindex]
    rw [hfun] at hmap
    simpa [finRate] using hmap
  have hproductRelabel :
      ((expMeasure (∑ i, finRate i)).prod
        (finClockWinnerMeasure n finRate)).map relabel =
          (expMeasure (∑ i, finRate i)).prod
            ((finClockWinnerMeasure n finRate).map enumeration.symm) := by
    rw [← Measure.map_prod_map]
    simp
    · exact measurable_id
    · exact measurable_of_finite _
  have hsum : ∑ i, finRate i = ∑ label, rate label := by
    exact enumeration.symm.sum_comp rate
  calc
    (Measure.pi (fun label => expMeasure (rate label))).map
        (finiteClockOutcomeEquiv enumeration) =
        ((Measure.pi (fun label => expMeasure (rate label))).map
          reindex).map (relabel ∘ finClockOutcome n) := by
            rw [Measure.map_map]
            · rfl
            · exact (measurable_id.prodMap
                (measurable_of_finite enumeration.symm)).comp
                  (measurable_finClockOutcome n)
            · fun_prop
    _ = (Measure.pi (fun i => expMeasure (finRate i))).map
          (relabel ∘ finClockOutcome n) := by rw [hreindex]
    _ = ((Measure.pi (fun i => expMeasure (finRate i))).map
          (finClockOutcome n)).map relabel := by
            rw [Measure.map_map]
            · exact measurable_id.prodMap
                (measurable_of_finite enumeration.symm)
            · exact measurable_finClockOutcome n
    _ = (((expMeasure (∑ i, finRate i)).prod
          (finClockWinnerMeasure n finRate))).map relabel := by
            rw [pi_expMeasure_map_finClockOutcome n finRate hfinRate]
    _ = (expMeasure (∑ i, finRate i)).prod
          ((finClockWinnerMeasure n finRate).map enumeration.symm) :=
            hproductRelabel
    _ = (expMeasure (∑ label, rate label)).prod
          (finiteClockWinnerMeasureEquiv enumeration rate) := by
            rw [hsum]
            rfl

/-- Explicit singleton probability in the arbitrary finite-label
superposition law. -/
theorem finiteClockWinnerMeasureEquiv_singleton
    {Label : Type*} [Fintype Label]
    [MeasurableSpace Label] [MeasurableSingletonClass Label]
    {n : ℕ} (enumeration : Label ≃ Fin (n + 1))
    (rate : Label → ℝ) (hrate : ∀ label, 0 < rate label)
    (label : Label) :
    finiteClockWinnerMeasureEquiv enumeration rate {label} =
      ENNReal.ofReal (rate label / ∑ other, rate other) := by
  let finRate : Fin (n + 1) → ℝ :=
    fun i => rate (enumeration.symm i)
  have hfinRate : ∀ i, 0 < finRate i :=
    fun i => hrate (enumeration.symm i)
  rw [finiteClockWinnerMeasureEquiv,
    Measure.map_apply (measurable_of_finite enumeration.symm)
      (measurableSet_singleton _)]
  have hpreimage :
      enumeration.symm ⁻¹' ({label} : Set Label) =
        ({enumeration label} : Set (Fin (n + 1))) := by
    ext i
    constructor
    · intro hi
      change enumeration.symm i = label at hi
      change i = enumeration label
      simpa using congrArg enumeration hi
    · intro hi
      change i = enumeration label at hi
      change enumeration.symm i = label
      rw [hi, enumeration.symm_apply_apply]
  rw [hpreimage,
    finClockWinnerMeasure_singleton n finRate hfinRate
      (enumeration label)]
  have hsum : ∑ i, finRate i = ∑ other, rate other := by
    exact enumeration.symm.sum_comp rate
  rw [hsum]
  simp [finRate]

/-- Iid restart iteration for an arbitrary finite label type. -/
theorem infinitePi_pi_expMeasure_map_finiteClockOutcomeEquiv
    {Label : Type*} [Fintype Label]
    [MeasurableSpace Label] [MeasurableSingletonClass Label]
    {n : ℕ} (enumeration : Label ≃ Fin (n + 1))
    (rate : Label → ℝ) (hrate : ∀ label, 0 < rate label) :
    (Measure.infinitePi (fun _ : ℕ =>
      Measure.pi (fun label => expMeasure (rate label)))).map
        (fun clockVectors k =>
          finiteClockOutcomeEquiv enumeration (clockVectors k)) =
      Measure.infinitePi (fun _ : ℕ =>
        (expMeasure (∑ label, rate label)).prod
          (finiteClockWinnerMeasureEquiv enumeration rate)) := by
  letI (label : Label) :
      IsProbabilityMeasure (expMeasure (rate label)) :=
    isProbabilityMeasure_expMeasure (hrate label)
  rw [Measure.infinitePi_map_pi]
  · congr 1
    funext k
    exact pi_expMeasure_map_finiteClockOutcomeEquiv
      enumeration rate hrate
  · intro k
    exact measurable_finiteClockOutcomeEquiv enumeration

end

end Renewal.ExponentialRace
