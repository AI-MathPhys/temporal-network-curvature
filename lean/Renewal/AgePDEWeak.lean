import Renewal.AgePDEWellPosed
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Mass conservation and weak formulation for the nonlinear age equation

This file develops the integral layer missing from the characteristic
construction.  The first step is an exact decomposition of total mass into
the initial-data and reset-born characteristic branches.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Renewal.AgePDE

noncomputable section

/-- Fubini's theorem on the lower time triangle.  This reusable form keeps
the oriented-interval bookkeeping out of the renewal calculation. -/
theorem continuous_triangle_integral_swap (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (t : ℝ) (ht : 0 ≤ t) :
    (∫ b in (0 : ℝ)..t, ∫ s in b..t, f b s) =
      ∫ s in (0 : ℝ)..t, ∫ b in (0 : ℝ)..s, f b s := by
  let I : Set ℝ := Ioo 0 t
  let D : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let g : ℝ → ℝ → ℝ := fun b s => D.indicator (Function.uncurry f) (b, s)
  have hD : MeasurableSet D := by
    exact measurableSet_lt measurable_fst measurable_snd
  have hfrect : IntegrableOn (Function.uncurry f)
      (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hfI : Integrable (Function.uncurry f)
      ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact hfrect.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hgmeas : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict I).prod (volume.restrict I)) := by
    exact hf.aestronglyMeasurable.indicator hD
  have hgint : Integrable (Function.uncurry g)
      ((volume.restrict I).prod (volume.restrict I)) := by
    apply hfI.mono hgmeas
    filter_upwards with z
    change ‖if z ∈ D then Function.uncurry f z else 0‖ ≤ ‖Function.uncurry f z‖
    by_cases hz : z ∈ D <;> simp [hz]
  have hleft (b : ℝ) (hb : b ∈ I) :
      (∫ s in I, g b s) = ∫ s in Ioo b t, f b s := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with s
    simp only [indicator_apply]
    by_cases hs : s ∈ I
    · have hiiff : s ∈ Ioo b t ↔ b < s := by
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, hs.2⟩
      change (if s ∈ I then (if (b, s) ∈ D then f b s else 0) else 0) =
        if s ∈ Ioo b t then f b s else 0
      simp [hs, hiiff, D]
    · have hnot : s ∉ Ioo b t := by
        intro hmem
        exact hs ⟨lt_trans hb.1 hmem.1, hmem.2⟩
      change (if s ∈ I then (if (b, s) ∈ D then f b s else 0) else 0) =
        if s ∈ Ioo b t then f b s else 0
      simp [hs, hnot]
  have hright (s : ℝ) (hs : s ∈ I) :
      (∫ b in I, g b s) = ∫ b in Ioo 0 s, f b s := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with b
    simp only [indicator_apply]
    by_cases hb : b ∈ I
    · have hiiff : b ∈ Ioo 0 s ↔ b < s := by
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨hb.1, h⟩
      change (if b ∈ I then (if (b, s) ∈ D then f b s else 0) else 0) =
        if b ∈ Ioo 0 s then f b s else 0
      simp [hb, hiiff, D]
    · have hnot : b ∉ Ioo 0 s := by
        intro hmem
        exact hb ⟨hmem.1, lt_trans hmem.2 hs.2⟩
      change (if b ∈ I then (if (b, s) ∈ D then f b s else 0) else 0) =
        if b ∈ Ioo 0 s then f b s else 0
      simp [hb, hnot]
  have hswap := MeasureTheory.integral_integral_swap hgint
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  calc
    (∫ b in I, ∫ s in b..t, f b s) =
        ∫ b in I, ∫ s in I, g b s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
      rw [intervalIntegral.integral_of_le (le_of_lt hb.2), integral_Ioc_eq_integral_Ioo,
        hleft b hb]
    _ = ∫ s in I, ∫ b in I, g b s := hswap
    _ = ∫ s in I, ∫ b in (0 : ℝ)..s, f b s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [intervalIntegral.integral_of_le (le_of_lt hs.1), integral_Ioc_eq_integral_Ioo,
        hright s hs]

/-- Fubini on a finite time rectangle when the spatial support is uniformly
contained in a fixed compact set. -/
theorem integral_interval_integral_swap_of_uniform_compact_support
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (K : Set ℝ) (hK : IsCompact K) (hzero : ∀ x ∉ K, ∀ s, f x s = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ x : ℝ, ∫ s in (0 : ℝ)..t, f x s) =
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, f x s := by
  let I : Set ℝ := Ioc 0 t
  have hcompactInt : IntegrableOn (Function.uncurry f) (K ×ˢ I) := by
    apply (hf.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)).mono_set
    exact Set.prod_mono Subset.rfl Ioc_subset_Icc_self
  have hmeasKI : MeasurableSet (K ×ˢ I) := hK.measurableSet.prod measurableSet_Ioc
  have hi : Integrable ((K ×ˢ I).indicator (Function.uncurry f)) :=
    hcompactInt.integrable_indicator hmeasKI
  have hall : IntegrableOn (Function.uncurry f) (Set.univ ×ˢ I) := by
    rw [← integrable_indicator_iff
      (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioc)]
    apply hi.congr'
    · exact hf.aestronglyMeasurable.indicator
        (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioc)
    · filter_upwards with z
      simp only [indicator_apply]
      by_cases hzI : z.2 ∈ I
      · have hzI' : 0 < z.2 ∧ z.2 ≤ t := hzI
        by_cases hzK : z.1 ∈ K
        · have hzmem : z ∈ K ×ˢ I := ⟨hzK, hzI⟩
          have hzright : z ∈ Set.univ ×ˢ Ioc (0 : ℝ) t :=
            ⟨Set.mem_univ _, hzI'⟩
          rw [indicator_of_mem hzmem]
          simp [hzright]
        · have hznmem : z ∉ K ×ˢ I := fun hz => hzK hz.1
          have hzright : z ∈ Set.univ ×ˢ Ioc (0 : ℝ) t :=
            ⟨Set.mem_univ _, hzI'⟩
          have hzval : Function.uncurry f z = 0 := hzero z.1 hzK z.2
          rw [hzval]
          simp [Set.indicator, hznmem]
      · have hzI' : ¬(0 < z.2 ∧ z.2 ≤ t) := hzI
        simp [hzI', hzI]
  have hint : Integrable (Function.uncurry f)
      (volume.prod (volume.restrict I)) := by
    rw [show volume.prod (volume.restrict I) =
        (volume.prod volume).restrict (Set.univ ×ˢ I) by
      simpa using (Measure.prod_restrict (μ := volume) (ν := volume) Set.univ I)]
    exact hall
  have hswap := MeasureTheory.integral_integral_swap hint
  simp_rw [intervalIntegral.integral_of_le ht]
  exact hswap

/-- Fubini on a finite time interval under an integrable spatial dominating
function.  This is the version needed after restarting from a noncompact but
integrable age density. -/
theorem integral_interval_integral_swap_of_dominated
    (f : ℝ → ℝ → ℝ)
    (hf : AEStronglyMeasurable (Function.uncurry f))
    (g : ℝ → ℝ) (hg : Integrable g)
    (t : ℝ) (ht : 0 ≤ t)
    (hbound : ∀ x s, s ∈ Set.Ioc (0 : ℝ) t → ‖f x s‖ ≤ ‖g x‖) :
    (∫ x : ℝ, ∫ s in (0 : ℝ)..t, f x s) =
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, f x s := by
  let I : Set ℝ := Set.Ioc 0 t
  have hI : MeasurableSet I := measurableSet_Ioc
  have hprodMeas : AEStronglyMeasurable (Function.uncurry f)
      (volume.prod (volume.restrict I)) := by
    rw [show volume.prod (volume.restrict I) =
        (volume.prod volume).restrict (Set.univ ×ˢ I) by
      simpa using (Measure.prod_restrict (μ := volume) (ν := volume) Set.univ I)]
    exact hf.restrict
  have hgprod : Integrable (fun z : ℝ × ℝ => g z.1)
      (volume.prod (volume.restrict I)) := hg.comp_fst (volume.restrict I)
  have hdom : ∀ᵐ z ∂volume.prod (volume.restrict I),
      ‖Function.uncurry f z‖ ≤ ‖g z.1‖ := by
    rw [show volume.prod (volume.restrict I) =
        (volume.prod volume).restrict (Set.univ ×ˢ I) by
      simpa using (Measure.prod_restrict (μ := volume) (ν := volume) Set.univ I)]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hI)] with z hz
    exact hbound z.1 z.2 hz.2
  have hint : Integrable (Function.uncurry f)
      (volume.prod (volume.restrict I)) :=
    hgprod.mono hprodMeas hdom
  have hswap := MeasureTheory.integral_integral_swap hint
  simp_rw [intervalIntegral.integral_of_le ht]
  exact hswap

theorem integrable_intervalIntegral_of_dominated
    (f : ℝ → ℝ → ℝ)
    (hf : AEStronglyMeasurable (Function.uncurry f))
    (g : ℝ → ℝ) (hg : Integrable g)
    (t : ℝ) (ht : 0 ≤ t)
    (hbound : ∀ x s, s ∈ Set.Ioc (0 : ℝ) t → ‖f x s‖ ≤ ‖g x‖) :
    Integrable (fun x : ℝ => ∫ s in (0 : ℝ)..t, f x s) := by
  let I : Set ℝ := Set.Ioc 0 t
  have hI : MeasurableSet I := measurableSet_Ioc
  have hprodMeas : AEStronglyMeasurable (Function.uncurry f)
      (volume.prod (volume.restrict I)) := by
    rw [show volume.prod (volume.restrict I) =
        (volume.prod volume).restrict (Set.univ ×ˢ I) by
      simpa using (Measure.prod_restrict (μ := volume) (ν := volume) Set.univ I)]
    exact hf.restrict
  have hgprod : Integrable (fun z : ℝ × ℝ => g z.1)
      (volume.prod (volume.restrict I)) := hg.comp_fst (volume.restrict I)
  have hdom : ∀ᵐ z ∂volume.prod (volume.restrict I),
      ‖Function.uncurry f z‖ ≤ ‖g z.1‖ := by
    rw [show volume.prod (volume.restrict I) =
        (volume.prod volume).restrict (Set.univ ×ˢ I) by
      simpa using (Measure.prod_restrict (μ := volume) (ν := volume) Set.univ I)]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hI)] with z hz
    exact hbound z.1 z.2 hz.2
  have hint : Integrable (Function.uncurry f)
      (volume.prod (volume.restrict I)) := hgprod.mono hprodMeas hdom
  simpa only [intervalIntegral.integral_of_le ht] using hint.integral_prod_left

theorem intervalIntegrable_integral_of_dominated
    (f : ℝ → ℝ → ℝ)
    (hf : AEStronglyMeasurable (Function.uncurry f))
    (g : ℝ → ℝ) (hg : Integrable g)
    (t : ℝ) (ht : 0 ≤ t)
    (hbound : ∀ x s, s ∈ Set.Ioc (0 : ℝ) t → ‖f x s‖ ≤ ‖g x‖) :
    IntervalIntegrable (fun s => ∫ x : ℝ, f x s) volume 0 t := by
  let I : Set ℝ := Set.Ioc 0 t
  have hI : MeasurableSet I := measurableSet_Ioc
  have hprodMeas : AEStronglyMeasurable (Function.uncurry f)
      (volume.prod (volume.restrict I)) := by
    rw [show volume.prod (volume.restrict I) =
        (volume.prod volume).restrict (Set.univ ×ˢ I) by
      simpa using (Measure.prod_restrict (μ := volume) (ν := volume) Set.univ I)]
    exact hf.restrict
  have hgprod : Integrable (fun z : ℝ × ℝ => g z.1)
      (volume.prod (volume.restrict I)) := hg.comp_fst (volume.restrict I)
  have hdom : ∀ᵐ z ∂volume.prod (volume.restrict I),
      ‖Function.uncurry f z‖ ≤ ‖g z.1‖ := by
    rw [show volume.prod (volume.restrict I) =
        (volume.prod volume).restrict (Set.univ ×ˢ I) by
      simpa using (Measure.prod_restrict (μ := volume) (ν := volume) Set.univ I)]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hI)] with z hz
    exact hbound z.1 z.2 hz.2
  have hint : Integrable (Function.uncurry f)
      (volume.prod (volume.restrict I)) := hgprod.mono hprodMeas hdom
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
  exact hint.integral_prod_right

/-- Total mass transported from the initial line. -/
noncomputable def oldMassContribution {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, initial x *
    Real.exp (-(∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (x + s)))

/-- Total mass transported from the renewal boundary. -/
noncomputable def newbornMassContribution {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∫ age in (0 : ℝ)..t, meanPathFlux hT M rho m (t - age) *
    Real.exp (-(∫ s in (0 : ℝ)..age,
      meanPathFeedback hT M rho m (t - age + s) * hazard s))

/-- Sum of the two characteristic mass branches. -/
noncomputable def characteristicTotalMass {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  oldMassContribution hT initial hazard M rho m t +
    newbornMassContribution hT hazard M rho m t

/-- The mass transported from the initial line depends continuously on
physical time. -/
theorem continuous_oldMassContribution {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) :
    Continuous (oldMassContribution hT initial hazard M rho m) := by
  let f : ℝ → ℝ → ℝ := fun t x => initial x *
    Real.exp (-(∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (x + s)))
  have hf : Continuous (Function.uncurry f) := by
    change Continuous (fun p : ℝ × ℝ => initial p.2 *
      Real.exp (-(∫ s in (0 : ℝ)..p.1,
        meanPathFeedback hT M rho m s * hazard (p.2 + s))))
    exact (hinitial.comp continuous_snd).mul
      (Real.continuous_exp.comp
        ((continuous_oldKillingKernel hT hazard hhazard M rho m).comp
          continuous_swap).neg)
  have hsupp : ∀ t x, x ∉ tsupport initial → f t x = 0 := by
    intro t x hx
    have hzero : initial x = 0 := by
      by_contra hne
      exact hx (subset_closure (Function.mem_support.mpr hne))
    simp [f, hzero]
  have hcont : ContinuousOn (fun t => ∫ x, f t x) Set.univ :=
    continuousOn_integral_of_compact_support (s := Set.univ)
      hinitialCompact hf.continuousOn (fun t x _ hx => hsupp t x hx)
  simpa [oldMassContribution, f, continuousOn_univ] using hcont

/-- On nonnegative physical times the old-data mass is continuous for every
integrable restart density. -/
theorem continuousOn_oldMassContribution_of_integrable {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H) :
    ContinuousOn (oldMassContribution hT initial hazard M rho m)
      (Set.Ici (0 : ℝ)) := by
  let F : ℝ → ℝ → ℝ := fun t x => initial x *
    Real.exp (-oldMeanPathKilling hT hazard M rho m x t)
  have hFcontinuous (x : ℝ) : Continuous (fun t => F t x) := by
    dsimp [F]
    exact continuous_const.mul
      (Real.continuous_exp.comp
        ((continuous_oldKillingKernel hT hazard hhazard M rho m).comp
          (continuous_const.prodMk continuous_id)).neg)
  intro t ht
  change Tendsto (fun s => ∫ x, F s x) (𝓝[Set.Ici (0 : ℝ)] t)
    (𝓝 (∫ x, F t x))
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |initial x|)
  · filter_upwards with s
    have hk : Measurable (fun x => oldMeanPathKilling hT hazard M rho m x s) :=
      (continuous_oldKillingKernel hT hazard hhazard M rho m).measurable.comp
        (measurable_id.prodMk measurable_const)
    have he : AEStronglyMeasurable
        (fun x => Real.exp (-oldMeanPathKilling hT hazard M rho m x s)) :=
      (Real.continuous_exp.measurable.comp hk.neg).aestronglyMeasurable
    exact hinitial.aestronglyMeasurable.mul he
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with x
    by_cases hx : x < 0
    · simp [F, hinitialNegative x hx]
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hk0 : 0 ≤ oldMeanPathKilling hT hazard M rho m x s :=
        oldMeanPathKilling_nonneg hT m hrho hM
          (fun age hage => (hhazardBound age hage).1) hx0 hs
      have hexp : Real.exp (-oldMeanPathKilling hT hazard M rho m x s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
      dsimp [F]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) hexp
  · exact hinitial.abs
  · filter_upwards with x
    exact (hFcontinuous x).continuousAt.mono_left inf_le_left

/-- The mass above the characteristic interface is exactly the old-data
contribution. -/
theorem old_mass_branch_eq {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    {t : ℝ} (_ht : 0 ≤ t) :
    (∫ age in Set.Ici t,
      densityFromMeanPath hT initial hazard M rho m age t) =
      oldMassContribution hT initial hazard M rho m t := by
  calc
    (∫ age in Set.Ici t,
        densityFromMeanPath hT initial hazard M rho m age t) =
        ∫ x in Set.Ici (0 : ℝ),
          densityFromMeanPath hT initial hazard M rho m (x + t) t :=
      integral_Ici_add_right
        (fun age => densityFromMeanPath hT initial hazard M rho m age t) t
    _ = ∫ x in Set.Ici (0 : ℝ), initial x *
          Real.exp (-(∫ s in (0 : ℝ)..t,
            meanPathFeedback hT M rho m s * hazard (x + s))) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rw [densityFromMeanPath,
        characteristicDensity_old_ray initial (meanPathFlux hT M rho m)
          (meanPathFeedback hT M rho m) hazard x t (Set.mem_Ici.mp hx)]
      simp [oldCharacteristic, oldKilling]
    _ = ∫ x : ℝ, initial x *
          Real.exp (-(∫ s in (0 : ℝ)..t,
            meanPathFeedback hT M rho m s * hazard (x + s))) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxneg : x < 0 := lt_of_not_ge (fun hx0 => hx (Set.mem_Ici.mpr hx0))
      simp [hinitialNegative x hxneg]
    _ = oldMassContribution hT initial hazard M rho m t := rfl

/-- The mass below the characteristic interface is exactly the reset-born
contribution. -/
theorem newborn_mass_branch_eq {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ age in Set.Ioc (0 : ℝ) t,
      densityFromMeanPath hT initial hazard M rho m age t) =
      newbornMassContribution hT hazard M rho m t := by
  rw [newbornMassContribution, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with age hage
  unfold densityFromMeanPath characteristicDensity newbornCharacteristic
    newbornKilling
  rw [if_neg (not_le.mpr hage.2)]

/-- The integral of the assembled density over physical ages is exactly the
sum of its old and reset-born characteristic masses. -/
theorem integral_densityFromMeanPath_eq_characteristicTotalMass {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ age in Set.Ici (0 : ℝ),
      densityFromMeanPath hT initial hazard M rho m age t) =
      characteristicTotalMass hT initial hazard M rho m t := by
  let f : ℝ → ℝ := fun age =>
    densityFromMeanPath hT initial hazard M rho m age t
  let oldf : ℝ → ℝ := fun age => initial (age - t) *
    Real.exp (-(∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (age - t + s)))
  have hkold : Continuous (fun age : ℝ => ∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (age - t + s)) := by
    exact (continuous_oldKillingKernel hT hazard hhazard M rho m).comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)
  have holdcont : Continuous oldf := by
    exact (hinitial.comp (continuous_id.sub continuous_const)).mul
      (Real.continuous_exp.comp hkold.neg)
  have holdcompact : HasCompactSupport oldf := by
    apply (hinitialCompact.comp_homeomorph (Homeomorph.subRight t)).mono
    intro age hage
    rw [Function.mem_support] at hage ⊢
    intro hzero
    have hinitialZero : initial (age - t) = 0 := by simpa using hzero
    exact hage (by simp [oldf, hinitialZero])
  have holdint : IntegrableOn f (Set.Ici t) := by
    have hbase : Integrable oldf :=
      holdcont.integrable_of_hasCompactSupport holdcompact
    apply hbase.integrableOn.congr_fun _ measurableSet_Ici
    intro age hage
    simp only [f, oldf]
    unfold densityFromMeanPath characteristicDensity oldCharacteristic oldKilling
    rw [if_pos (Set.mem_Ici.mp hage)]
  have hinner : Continuous (fun age : ℝ => ∫ s in (0 : ℝ)..age,
      meanPathFeedback hT M rho m (t - age + s) * hazard s) := by
    have hintegrand : Continuous (Function.uncurry
        (fun birth : ℝ => fun s =>
          meanPathFeedback hT M rho m (birth + s) * hazard s)) := by
      exact ((continuous_meanPathFeedback hT M rho m).comp
        (continuous_fst.add continuous_snd)).mul (hhazard.comp continuous_snd)
    have hbase : Continuous (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.2,
        meanPathFeedback hT M rho m (q.1 + s) * hazard s) := by
      simpa only using
        (intervalIntegral.continuous_parametric_primitive_of_continuous
          (μ := volume) hintegrand)
    exact hbase.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  let newbornf : ℝ → ℝ := fun age =>
    meanPathFlux hT M rho m (t - age) *
      Real.exp (-(∫ s in (0 : ℝ)..age,
        meanPathFeedback hT M rho m (t - age + s) * hazard s))
  have hnewcont : Continuous newbornf := by
    exact ((continuous_meanPathFlux hT M rho m).comp
      (continuous_const.sub continuous_id)).mul
        (Real.continuous_exp.comp hinner.neg)
  have hnewint : IntegrableOn f (Set.Ioo (0 : ℝ) t) := by
    have hbase : IntegrableOn newbornf (Set.Icc (0 : ℝ) t) :=
      hnewcont.continuousOn.integrableOn_compact isCompact_Icc
    apply (hbase.mono_set Set.Ioo_subset_Icc_self).congr_fun _ measurableSet_Ioo
    intro age hage
    simp only [f, newbornf]
    unfold densityFromMeanPath characteristicDensity newbornCharacteristic
      newbornKilling
    rw [if_neg (not_le.mpr hage.2)]
  by_cases ht0 : t = 0
  · subst t
    rw [old_mass_branch_eq hT initial hazard hinitialNegative M rho m
      (le_refl 0)]
    simp [characteristicTotalMass, newbornMassContribution]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [integral_Ici_eq_integral_Ioi,
      ← Set.Ioo_union_Ici_eq_Ioi htpos, setIntegral_union]
    · rw [← integral_Ioc_eq_integral_Ioo,
        newborn_mass_branch_eq hT initial hazard M rho m ht,
        old_mass_branch_eq hT initial hazard hinitialNegative M rho m ht]
      simp [characteristicTotalMass, add_comm]
    · rw [Set.disjoint_left]
      intro age hage htAge
      exact (not_lt_of_ge htAge hage.2)
    · exact measurableSet_Ici
    · exact hnewint
    · exact holdint

/-- Every nonnegative-time characteristic slice is integrable on physical
ages. -/
theorem integrableOn_densityFromMeanPath {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun age => densityFromMeanPath hT initial hazard M rho m age t)
      (volume.restrict (Set.Ici (0 : ℝ))) := by
  let f : ℝ → ℝ := fun age =>
    densityFromMeanPath hT initial hazard M rho m age t
  let oldf : ℝ → ℝ := fun age => initial (age - t) *
    Real.exp (-(∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (age - t + s)))
  have hkold : Continuous (fun age : ℝ => ∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (age - t + s)) := by
    exact (continuous_oldKillingKernel hT hazard hhazard M rho m).comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)
  have holdcont : Continuous oldf :=
    (hinitial.comp (continuous_id.sub continuous_const)).mul
      (Real.continuous_exp.comp hkold.neg)
  have holdcompact : HasCompactSupport oldf := by
    apply (hinitialCompact.comp_homeomorph (Homeomorph.subRight t)).mono
    intro age hage
    rw [Function.mem_support] at hage ⊢
    intro hzero
    have hinitialZero : initial (age - t) = 0 := by simpa using hzero
    exact hage (by simp [oldf, hinitialZero])
  have holdint : IntegrableOn f (Set.Ici t) := by
    have hbase : Integrable oldf :=
      holdcont.integrable_of_hasCompactSupport holdcompact
    apply hbase.integrableOn.congr_fun _ measurableSet_Ici
    intro age hage
    simp only [f, oldf]
    unfold densityFromMeanPath characteristicDensity oldCharacteristic oldKilling
    rw [if_pos (Set.mem_Ici.mp hage)]
  have hinner : Continuous (fun age : ℝ => ∫ s in (0 : ℝ)..age,
      meanPathFeedback hT M rho m (t - age + s) * hazard s) := by
    have hintegrand : Continuous (Function.uncurry
        (fun birth : ℝ => fun s =>
          meanPathFeedback hT M rho m (birth + s) * hazard s)) :=
      ((continuous_meanPathFeedback hT M rho m).comp
        (continuous_fst.add continuous_snd)).mul (hhazard.comp continuous_snd)
    have hbase : Continuous (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.2,
        meanPathFeedback hT M rho m (q.1 + s) * hazard s) := by
      simpa only using
        (intervalIntegral.continuous_parametric_primitive_of_continuous
          (μ := volume) hintegrand)
    exact hbase.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  let newbornf : ℝ → ℝ := fun age =>
    meanPathFlux hT M rho m (t - age) *
      Real.exp (-(∫ s in (0 : ℝ)..age,
        meanPathFeedback hT M rho m (t - age + s) * hazard s))
  have hnewcont : Continuous newbornf :=
    ((continuous_meanPathFlux hT M rho m).comp
      (continuous_const.sub continuous_id)).mul
        (Real.continuous_exp.comp hinner.neg)
  have hnewint : IntegrableOn f (Set.Ioo (0 : ℝ) t) := by
    have hbase : IntegrableOn newbornf (Set.Icc (0 : ℝ) t) :=
      hnewcont.continuousOn.integrableOn_compact isCompact_Icc
    apply (hbase.mono_set Set.Ioo_subset_Icc_self).congr_fun _ measurableSet_Ioo
    intro age hage
    simp only [f, newbornf]
    unfold densityFromMeanPath characteristicDensity newbornCharacteristic newbornKilling
    rw [if_neg (not_le.mpr hage.2)]
  by_cases ht0 : t = 0
  · subst t
    have hint : Integrable initial :=
      hinitial.integrable_of_hasCompactSupport hinitialCompact
    apply hint.integrableOn.congr_fun _ measurableSet_Ici
    intro age hage
    exact (characteristicDensity_initial initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard age (Set.mem_Ici.mp hage)).symm
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    apply Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    rw [← Set.Ioo_union_Ici_eq_Ioi htpos]
    exact hnewint.union holdint

/-- Integrability of a characteristic slice from merely integrable restart
data.  Nonnegative feedback makes the survival multiplier at most one, so
translation preserves the only tail integrability needed here. -/
theorem integrableOn_densityFromMeanPath_of_integrable {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Integrable initial)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun age => densityFromMeanPath hT initial hazard M rho m age t)
      (volume.restrict (Set.Ici (0 : ℝ))) := by
  let f : ℝ → ℝ := fun age =>
    densityFromMeanPath hT initial hazard M rho m age t
  let oldf : ℝ → ℝ := fun age => initial (age - t) *
    Real.exp (-(∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (age - t + s)))
  have hkold : Continuous (fun age : ℝ => ∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (age - t + s)) := by
    exact (continuous_oldKillingKernel hT hazard hhazard M rho m).comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)
  have htranslated : Integrable (fun age : ℝ => initial (age - t)) :=
    hinitial.comp_sub_right t
  have holdmeas : AEStronglyMeasurable oldf := by
    exact htranslated.aestronglyMeasurable.mul
      (Real.continuous_exp.comp hkold.neg).aestronglyMeasurable
  have holdint : IntegrableOn f (Set.Ici t) := by
    have hbase : IntegrableOn oldf (Set.Ici t) := by
      apply Integrable.mono (μ := volume.restrict (Set.Ici t))
        htranslated.integrableOn holdmeas.restrict
      filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
      have hx0 : 0 ≤ age - t := sub_nonneg.mpr (Set.mem_Ici.mp hage)
      have hk0 : 0 ≤ ∫ s in (0 : ℝ)..t,
          meanPathFeedback hT M rho m s * hazard (age - t + s) := by
        exact oldMeanPathKilling_nonneg hT m hrho hM
          (fun a ha => (hhazardBound a ha).1) hx0 ht
      have hexp : Real.exp (-(∫ s in (0 : ℝ)..t,
          meanPathFeedback hT M rho m s * hazard (age - t + s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
      dsimp [oldf]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) hexp
    apply hbase.congr_fun _ measurableSet_Ici
    intro age hage
    simp only [f, oldf]
    unfold densityFromMeanPath characteristicDensity oldCharacteristic oldKilling
    rw [if_pos (Set.mem_Ici.mp hage)]
  have hinner : Continuous (fun age : ℝ => ∫ s in (0 : ℝ)..age,
      meanPathFeedback hT M rho m (t - age + s) * hazard s) := by
    have hintegrand : Continuous (Function.uncurry
        (fun birth : ℝ => fun s =>
          meanPathFeedback hT M rho m (birth + s) * hazard s)) :=
      ((continuous_meanPathFeedback hT M rho m).comp
        (continuous_fst.add continuous_snd)).mul (hhazard.comp continuous_snd)
    have hbase : Continuous (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.2,
        meanPathFeedback hT M rho m (q.1 + s) * hazard s) := by
      simpa only using
        (intervalIntegral.continuous_parametric_primitive_of_continuous
          (μ := volume) hintegrand)
    exact hbase.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  let newbornf : ℝ → ℝ := fun age =>
    meanPathFlux hT M rho m (t - age) *
      Real.exp (-(∫ s in (0 : ℝ)..age,
        meanPathFeedback hT M rho m (t - age + s) * hazard s))
  have hnewcont : Continuous newbornf :=
    ((continuous_meanPathFlux hT M rho m).comp
      (continuous_const.sub continuous_id)).mul
        (Real.continuous_exp.comp hinner.neg)
  have hnewint : IntegrableOn f (Set.Ioo (0 : ℝ) t) := by
    have hbase : IntegrableOn newbornf (Set.Icc (0 : ℝ) t) :=
      hnewcont.continuousOn.integrableOn_compact isCompact_Icc
    apply (hbase.mono_set Set.Ioo_subset_Icc_self).congr_fun _ measurableSet_Ioo
    intro age hage
    simp only [f, newbornf]
    unfold densityFromMeanPath characteristicDensity newbornCharacteristic newbornKilling
    rw [if_neg (not_le.mpr hage.2)]
  by_cases ht0 : t = 0
  · subst t
    apply hinitial.integrableOn.congr_fun _ measurableSet_Ici
    intro age hage
    exact (characteristicDensity_initial initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard age (Set.mem_Ici.mp hage)).symm
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    apply Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    rw [← Set.Ioo_union_Ici_eq_Ioi htpos]
    exact hnewint.union holdint

/-- The characteristic mass decomposition remains valid for integrable
restart data. -/
theorem integral_densityFromMeanPath_eq_characteristicTotalMass_of_integrable
    {T : ℝ} (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ age in Set.Ici (0 : ℝ),
      densityFromMeanPath hT initial hazard M rho m age t) =
      characteristicTotalMass hT initial hazard M rho m t := by
  let f : ℝ → ℝ := fun age =>
    densityFromMeanPath hT initial hazard M rho m age t
  have hfint : IntegrableOn f (Set.Ici (0 : ℝ)) :=
    integrableOn_densityFromMeanPath_of_integrable hT initial hazard hinitial
      hhazard M B rho H m hrho hM hhazardBound ht
  by_cases ht0 : t = 0
  · subst t
    rw [old_mass_branch_eq hT initial hazard hinitialNegative M rho m
      (le_refl 0)]
    simp [characteristicTotalMass, newbornMassContribution]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [integral_Ici_eq_integral_Ioi,
      ← Set.Ioo_union_Ici_eq_Ioi htpos, setIntegral_union]
    · rw [← integral_Ioc_eq_integral_Ioo,
        newborn_mass_branch_eq hT initial hazard M rho m ht,
        old_mass_branch_eq hT initial hazard hinitialNegative M rho m ht]
      simp [characteristicTotalMass, add_comm]
    · rw [Set.disjoint_left]
      intro age hage htAge
      exact (not_lt_of_ge htAge hage.2)
    · exact measurableSet_Ici
    · exact hfint.mono_set (fun age hage => Set.mem_Ici.mpr hage.1.le)
    · exact hfint.mono_set (fun age hage => Set.mem_Ici.mpr (ht.trans hage))

/-- Test moment transported from the initial line. -/
noncomputable def oldTestContribution {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (test : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, test (x + t) * initial x *
    Real.exp (-(∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (x + s)))

/-- Test moment transported from the renewal boundary. -/
noncomputable def newbornTestContribution {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (test : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ age in (0 : ℝ)..t, test age * meanPathFlux hT M rho m (t - age) *
    Real.exp (-(∫ s in (0 : ℝ)..age,
      meanPathFeedback hT M rho m (t - age + s) * hazard s))

/-- Sum of the two characteristic test moments. -/
noncomputable def characteristicTestMoment {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (test : ℝ → ℝ) (t : ℝ) : ℝ :=
  oldTestContribution hT initial hazard M rho m test t +
    newbornTestContribution hT hazard M rho m test t

theorem old_test_branch_eq {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) (test : ℝ → ℝ)
    {t : ℝ} (_ht : 0 ≤ t) :
    (∫ age in Set.Ici t, test age *
      densityFromMeanPath hT initial hazard M rho m age t) =
      oldTestContribution hT initial hazard M rho m test t := by
  calc
    (∫ age in Set.Ici t, test age *
        densityFromMeanPath hT initial hazard M rho m age t) =
        ∫ x in Set.Ici (0 : ℝ), test (x + t) *
          densityFromMeanPath hT initial hazard M rho m (x + t) t :=
      integral_Ici_add_right
        (fun age => test age *
          densityFromMeanPath hT initial hazard M rho m age t) t
    _ = ∫ x in Set.Ici (0 : ℝ), test (x + t) * initial x *
          Real.exp (-(∫ s in (0 : ℝ)..t,
            meanPathFeedback hT M rho m s * hazard (x + s))) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rw [densityFromMeanPath,
        characteristicDensity_old_ray initial (meanPathFlux hT M rho m)
          (meanPathFeedback hT M rho m) hazard x t (Set.mem_Ici.mp hx)]
      simp [oldCharacteristic, oldKilling]
      ring
    _ = ∫ x : ℝ, test (x + t) * initial x *
          Real.exp (-(∫ s in (0 : ℝ)..t,
            meanPathFeedback hT M rho m s * hazard (x + s))) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxneg : x < 0 := lt_of_not_ge (fun hx0 => hx (Set.mem_Ici.mpr hx0))
      simp [hinitialNegative x hxneg]
    _ = oldTestContribution hT initial hazard M rho m test t := rfl

theorem newborn_test_branch_eq {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (test : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ age in Set.Ioc (0 : ℝ) t, test age *
      densityFromMeanPath hT initial hazard M rho m age t) =
      newbornTestContribution hT hazard M rho m test t := by
  rw [newbornTestContribution, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with age hage
  unfold densityFromMeanPath characteristicDensity newbornCharacteristic newbornKilling
  rw [if_neg (not_le.mpr hage.2)]
  ring

/-- The physical test moment is exactly the sum of the old and reset-born
characteristic moments. -/
theorem integral_test_densityFromMeanPath_eq_characteristicTestMoment {T : ℝ}
    (hT : 0 ≤ T) (initial hazard test : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (htest : Continuous test)
    (htestCompact : HasCompactSupport test) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ age in Set.Ici (0 : ℝ), test age *
      densityFromMeanPath hT initial hazard M rho m age t) =
      characteristicTestMoment hT initial hazard M rho m test t := by
  let f : ℝ → ℝ := fun age => test age *
    densityFromMeanPath hT initial hazard M rho m age t
  have hdensity : IntegrableOn
      (fun age => densityFromMeanPath hT initial hazard M rho m age t)
      (Set.Ici (0 : ℝ)) :=
    integrableOn_densityFromMeanPath hT initial hazard hinitial hinitialCompact
      hhazard M rho m ht
  obtain ⟨K, hK⟩ := htest.bounded_above_of_compact_support htestCompact
  have hfint : IntegrableOn f (Set.Ici (0 : ℝ)) := by
    apply hdensity.bdd_mul
    · exact htest.aestronglyMeasurable
    · exact ae_of_all _ fun age => hK age
  by_cases ht0 : t = 0
  · subst t
    rw [old_test_branch_eq hT initial hazard hinitialNegative M rho m test
      (le_refl 0)]
    simp [characteristicTestMoment, newbornTestContribution]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [integral_Ici_eq_integral_Ioi,
      ← Set.Ioo_union_Ici_eq_Ioi htpos, setIntegral_union]
    · rw [← integral_Ioc_eq_integral_Ioo,
        newborn_test_branch_eq hT initial hazard M rho m test ht,
        old_test_branch_eq hT initial hazard hinitialNegative M rho m test ht]
      simp [characteristicTestMoment, add_comm]
    · rw [Set.disjoint_left]
      intro age hage htAge
      exact not_lt_of_ge htAge hage.2
    · exact measurableSet_Ici
    · exact hfint.mono_set (by
        intro age hage
        exact Set.mem_Ici.mpr hage.1.le)
    · exact hfint.mono_set (fun age hage =>
        Set.mem_Ici.mpr (ht.trans hage))

/-- Compact-test characteristic moment decomposition for integrable restart
data. -/
theorem integral_test_densityFromMeanPath_eq_characteristicTestMoment_of_integrable
    {T : ℝ} (hT : 0 ≤ T) (initial hazard test : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (htest : Continuous test)
    (htestCompact : HasCompactSupport test)
    (M : FiniteHorizonMeanPath T) (B rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ age in Set.Ici (0 : ℝ), test age *
      densityFromMeanPath hT initial hazard M rho m age t) =
      characteristicTestMoment hT initial hazard M rho m test t := by
  let density := densityFromMeanPath hT initial hazard M rho m
  let f : ℝ → ℝ := fun age => test age * density age t
  have hp : IntegrableOn (fun age => density age t) (Set.Ici (0 : ℝ)) :=
    integrableOn_densityFromMeanPath_of_integrable hT initial hazard hinitial
      hhazard M B rho H m hrho hM hhazardBound ht
  obtain ⟨K, hK⟩ := htest.bounded_above_of_compact_support htestCompact
  have hfint : IntegrableOn f (Set.Ici (0 : ℝ)) :=
    hp.bdd_mul htest.aestronglyMeasurable (ae_of_all _ fun age => hK age)
  by_cases ht0 : t = 0
  · subst t
    rw [old_test_branch_eq hT initial hazard hinitialNegative M rho m test
      (le_refl 0)]
    simp [characteristicTestMoment, newbornTestContribution]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [integral_Ici_eq_integral_Ioi,
      ← Set.Ioo_union_Ici_eq_Ioi htpos, setIntegral_union]
    · rw [← integral_Ioc_eq_integral_Ioo,
        newborn_test_branch_eq hT initial hazard M rho m test ht,
        old_test_branch_eq hT initial hazard hinitialNegative M rho m test ht]
      simp [characteristicTestMoment, add_comm]
    · rw [Set.disjoint_left]
      intro age hage htAge
      exact not_lt_of_ge htAge hage.2
    · exact measurableSet_Ici
    · exact hfint.mono_set (fun age hage => Set.mem_Ici.mpr hage.1.le)
    · exact hfint.mono_set (fun age hage => Set.mem_Ici.mpr (ht.trans hage))

/-- Derivative of the initial-data mass branch. -/
theorem oldMassContribution_hasDerivAt {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oldMassContribution hT initial hazard M rho m)
      (-meanPathFeedback hT M rho m t *
        oldMeanContribution hT initial hazard M rho m t) t := by
  let c : ℝ → ℝ := meanPathFeedback hT M rho m
  let F : ℝ → ℝ → ℝ := fun time x => initial x *
    Real.exp (-oldMeanPathKilling hT hazard M rho m x time)
  let F' : ℝ → ℝ → ℝ := fun time x =>
    -c time * hazard (x + time) * F time x
  let C : ℝ := (B / rho) ^ (m - 1)
  let bound : ℝ → ℝ := fun x => C * H * |initial x|
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hk : Continuous (fun pair : ℝ × ℝ =>
      oldMeanPathKilling hT hazard M rho m pair.2 pair.1) := by
    exact (continuous_oldKillingKernel hT hazard hhazard M rho m).comp
      continuous_swap
  have hFcont : Continuous (Function.uncurry F) := by
    exact (hinitial.comp continuous_snd).mul
      (Real.continuous_exp.comp hk.neg)
  have hFmeas : ∀ᶠ time in 𝓝 t, AEStronglyMeasurable (F time) volume :=
    Filter.Eventually.of_forall fun time =>
      (hFcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hFcompact : HasCompactSupport (F t) := by
    apply hinitialCompact.mono
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro hzero
    exact hx (by simp [F, hzero])
  have hFint : Integrable (F t) volume :=
    (hFcont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      hFcompact
  have hF'cont : Continuous (F' t) := by
    dsimp [F', c]
    exact (((continuous_const.mul
      (hhazard.comp (continuous_id.add continuous_const))).mul
        (hFcont.comp (continuous_const.prodMk continuous_id))))
  have hF'meas : AEStronglyMeasurable (F' t) volume :=
    hF'cont.aestronglyMeasurable
  have hboundInt : Integrable bound volume := by
    have habs : Integrable (fun x => |initial x|) volume :=
      hinitial.abs.integrable_of_hasCompactSupport hinitialCompact.abs
    simpa [bound, mul_assoc] using (habs.const_mul H).const_mul C
  have hbound : ∀ᵐ x ∂volume, ∀ time ∈ Set.Ioi (0 : ℝ),
      ‖F' time x‖ ≤ bound x := by
    exact ae_of_all _ fun x time htime => by
      by_cases hx : x < 0
      · simp [F', F, bound, hinitialNegative x hx]
      · have hx0 : 0 ≤ x := le_of_not_gt hx
        have hxt0 : 0 ≤ x + time := add_nonneg hx0 htime.le
        have hc0 := meanPathFeedback_nonneg hT m hrho hM time
        have hcC := meanPathFeedback_le hT m hrho hM time
        have hh0 := (hhazardBound (x + time) (Set.mem_Ici.mpr hxt0)).1
        have hhH := (hhazardBound (x + time) (Set.mem_Ici.mpr hxt0)).2
        have hkill : 0 ≤ oldMeanPathKilling hT hazard M rho m x time :=
          oldMeanPathKilling_nonneg hT m hrho hM
            (fun age hage => (hhazardBound age hage).1) hx0 htime.le
        have hexp : Real.exp (-oldMeanPathKilling hT hazard M rho m x time) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr hkill)
        rw [Real.norm_eq_abs]
        simp only [F', F, c, bound]
        rw [abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg hc0, abs_of_nonneg hh0,
          abs_of_pos (Real.exp_pos _)]
        gcongr
        simpa using mul_le_mul_of_nonneg_left hexp (abs_nonneg (initial x))
  have hdiff : ∀ᵐ x ∂volume, ∀ time ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y => F y x) (F' time x) time := by
    exact ae_of_all _ fun x time htime => by
      dsimp [F, F', c]
      simpa [oldMeanPathKilling, oldCharacteristic, oldKilling] using
        (oldCharacteristic_hasDerivAt initial (meanPathFeedback hT M rho m)
          hazard x time (continuous_meanPathFeedback hT M rho m) hhazard)
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (show Set.Ioi (0 : ℝ) ∈ 𝓝 t from Ioi_mem_nhds ht)
    hFmeas hFint hF'meas hbound hboundInt hdiff
  have hderiv := hparam.2
  unfold oldMassContribution
  change HasDerivAt (fun time => ∫ x, F time x)
    (-meanPathFeedback hT M rho m t * oldMeanContribution hT initial hazard M rho m t) t
  convert hderiv using 1
  unfold oldMeanContribution
  dsimp [F', F, c]
  rw [← integral_const_mul]
  congr 1
  funext x
  unfold oldMeanPathKilling
  ring

/-- Differentiation of the old-data mass for an integrable restart density.
The derivative is dominated by a constant multiple of the initial density,
so no continuity or compact support of that density is needed. -/
theorem oldMassContribution_hasDerivAt_of_integrable {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oldMassContribution hT initial hazard M rho m)
      (-meanPathFeedback hT M rho m t *
        oldMeanContribution hT initial hazard M rho m t) t := by
  let c : ℝ → ℝ := meanPathFeedback hT M rho m
  let F : ℝ → ℝ → ℝ := fun time x => initial x *
    Real.exp (-oldMeanPathKilling hT hazard M rho m x time)
  let F' : ℝ → ℝ → ℝ := fun time x =>
    -c time * hazard (x + time) * F time x
  let C : ℝ := (B / rho) ^ (m - 1)
  let bound : ℝ → ℝ := fun x => C * H * |initial x|
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hkmeas (time : ℝ) : Measurable
      (fun x => oldMeanPathKilling hT hazard M rho m x time) :=
    (continuous_oldKillingKernel hT hazard hhazard M rho m).measurable.comp
      (measurable_id.prodMk measurable_const)
  have hFmeasAll (time : ℝ) : AEStronglyMeasurable (F time) := by
    have he : AEStronglyMeasurable
        (fun x => Real.exp (-oldMeanPathKilling hT hazard M rho m x time)) :=
      (Real.continuous_exp.measurable.comp (hkmeas time).neg).aestronglyMeasurable
    exact hinitial.aestronglyMeasurable.mul he
  have hFmeas : ∀ᶠ time in 𝓝 t, AEStronglyMeasurable (F time) volume :=
    Filter.Eventually.of_forall hFmeasAll
  have hFint : Integrable (F t) volume := by
    apply hinitial.abs.mono (hFmeasAll t)
    exact ae_of_all _ fun x => by
      by_cases hx : x < 0
      · simp [F, hinitialNegative x hx]
      · have hx0 : 0 ≤ x := le_of_not_gt hx
        have hkill : 0 ≤ oldMeanPathKilling hT hazard M rho m x t :=
          oldMeanPathKilling_nonneg hT m hrho hM
            (fun age hage => (hhazardBound age hage).1) hx0 ht.le
        have hexp : Real.exp (-oldMeanPathKilling hT hazard M rho m x t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr hkill)
        dsimp [F]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        simpa only [abs_abs] using
          (mul_le_of_le_one_right (abs_nonneg (initial x)) hexp)
  have hF'meas : AEStronglyMeasurable (F' t) volume := by
    have hh : AEStronglyMeasurable (fun x => hazard (x + t)) :=
      (hhazard.measurable.comp
        (measurable_id.add measurable_const)).aestronglyMeasurable
    exact ((aestronglyMeasurable_const.mul hh).mul (hFmeasAll t))
  have hboundInt : Integrable bound volume := by
    simpa [bound, mul_assoc] using (hinitial.abs.const_mul H).const_mul C
  have hbound : ∀ᵐ x ∂volume, ∀ time ∈ Set.Ioi (0 : ℝ),
      ‖F' time x‖ ≤ bound x := by
    exact ae_of_all _ fun x time htime => by
      by_cases hx : x < 0
      · simp [F', F, bound, hinitialNegative x hx]
      · have hx0 : 0 ≤ x := le_of_not_gt hx
        have hxt0 : 0 ≤ x + time := add_nonneg hx0 htime.le
        have hc0 := meanPathFeedback_nonneg hT m hrho hM time
        have hcC := meanPathFeedback_le hT m hrho hM time
        have hh0 := (hhazardBound (x + time) (Set.mem_Ici.mpr hxt0)).1
        have hhH := (hhazardBound (x + time) (Set.mem_Ici.mpr hxt0)).2
        have hkill : 0 ≤ oldMeanPathKilling hT hazard M rho m x time :=
          oldMeanPathKilling_nonneg hT m hrho hM
            (fun age hage => (hhazardBound age hage).1) hx0 htime.le
        have hexp : Real.exp (-oldMeanPathKilling hT hazard M rho m x time) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr hkill)
        rw [Real.norm_eq_abs]
        simp only [F', F, c, bound]
        rw [abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg hc0, abs_of_nonneg hh0,
          abs_of_pos (Real.exp_pos _)]
        gcongr
        simpa using mul_le_mul_of_nonneg_left hexp (abs_nonneg (initial x))
  have hdiff : ∀ᵐ x ∂volume, ∀ time ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y => F y x) (F' time x) time := by
    exact ae_of_all _ fun x time htime => by
      dsimp [F, F', c]
      simpa [oldMeanPathKilling, oldCharacteristic, oldKilling] using
        (oldCharacteristic_hasDerivAt initial (meanPathFeedback hT M rho m)
          hazard x time (continuous_meanPathFeedback hT M rho m) hhazard)
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (show Set.Ioi (0 : ℝ) ∈ 𝓝 t from Ioi_mem_nhds ht)
    hFmeas hFint hF'meas hbound hboundInt hdiff
  have hderiv := hparam.2
  unfold oldMassContribution
  change HasDerivAt (fun time => ∫ x, F time x)
    (-meanPathFeedback hT M rho m t *
      oldMeanContribution hT initial hazard M rho m t) t
  convert hderiv using 1
  unfold oldMeanContribution
  dsimp [F', F, c]
  rw [← integral_const_mul]
  congr 1
  funext x
  unfold oldMeanPathKilling
  ring

/-- Integrated balance law for the mass transported from the initial line. -/
theorem oldMassContribution_integral_equation {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (t : ℝ) (ht : 0 ≤ t) :
    oldMassContribution hT initial hazard M rho m t =
      (∫ x : ℝ, initial x) -
        ∫ time in (0 : ℝ)..t,
          meanPathFeedback hT M rho m time *
            oldMeanContribution hT initial hazard M rho m time := by
  let loss : ℝ → ℝ := fun time =>
    meanPathFeedback hT M rho m time *
      oldMeanContribution hT initial hazard M rho m time
  have hloss : Continuous loss :=
    (continuous_meanPathFeedback hT M rho m).mul
      (continuous_oldMeanContribution hT initial hazard hinitial
        hinitialCompact hhazard M rho m)
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((continuous_oldMassContribution hT initial hazard hinitial hinitialCompact
      hhazard M rho m).continuousOn)
    (fun time htime => by
      simpa [loss] using oldMassContribution_hasDerivAt hT initial hazard
        hinitial hinitialCompact hinitialNegative hhazard M B rho H m hrho hM
        hhazardBound htime.1)
    (hloss.neg.intervalIntegrable 0 t)
  have hzero : oldMassContribution hT initial hazard M rho m 0 =
      ∫ x : ℝ, initial x := by
    simp [oldMassContribution]
  rw [intervalIntegral.integral_neg, hzero] at hfund
  dsimp [loss] at hfund ⊢
  linarith

/-- Integrated old-mass balance for an integrable restart density. -/
theorem oldMassContribution_integral_equation_of_integrable {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (t : ℝ) (ht : 0 ≤ t) :
    oldMassContribution hT initial hazard M rho m t =
      (∫ x : ℝ, initial x) -
        ∫ time in (0 : ℝ)..t,
          meanPathFeedback hT M rho m time *
            oldMeanContribution hT initial hazard M rho m time := by
  let loss : ℝ → ℝ := fun time =>
    meanPathFeedback hT M rho m time *
      oldMeanContribution hT initial hazard M rho m time
  have holdcont := continuousOn_oldMassContribution_of_integrable hT
    initial hazard hinitial hinitialNegative hhazard M B rho H m hrho hM
    hhazardBound
  have hmeancont := continuousOn_oldMeanContribution_of_integrable hT
    initial hazard hinitial hinitialNegative hhazard M B rho H m hrho hM
    hhazardBound
  have hloss : ContinuousOn loss (Set.Ici (0 : ℝ)) :=
    (continuous_meanPathFeedback hT M rho m).continuousOn.mul hmeancont
  have hIccIci : Set.Icc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) :=
    Set.Icc_subset_Ici_self
  have huIccIci : Set.uIcc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) := by
    rw [Set.uIcc_of_le ht]
    exact Set.Icc_subset_Ici_self
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (holdcont.mono hIccIci)
    (fun time htime => by
      simpa [loss] using oldMassContribution_hasDerivAt_of_integrable hT
        initial hazard hinitial hinitialNegative hhazard M B rho H m hrho hM
        hhazardBound htime.1)
    ((hloss.neg.mono huIccIci).intervalIntegrable)
  have hzero : oldMassContribution hT initial hazard M rho m 0 =
      ∫ x : ℝ, initial x := by
    simp [oldMassContribution]
  rw [intervalIntegral.integral_neg, hzero] at hfund
  dsimp [loss] at hfund ⊢
  linarith

/-- Survival from a reset at physical time `birth` until physical time
`time`. -/
noncomputable def newbornSurvivalFromBirth {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (birth time : ℝ) : ℝ :=
  Real.exp (-(∫ s in birth..time,
    meanPathFeedback hT M rho m s * hazard (s - birth)))

/-- Joint continuity of reset-born survival in the reset and observation
times. -/
theorem continuous_newbornSurvivalFromBirth_uncurry {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) :
    Continuous (Function.uncurry
      (newbornSurvivalFromBirth hT hazard M rho m)) := by
  let rate : ℝ → ℝ → ℝ := fun birth s =>
    meanPathFeedback hT M rho m s * hazard (s - birth)
  have hrate : Continuous (Function.uncurry rate) := by
    exact ((continuous_meanPathFeedback hT M rho m).comp continuous_snd).mul
      (hhazard.comp (continuous_snd.sub continuous_fst))
  let pairRate : (ℝ × ℝ) → ℝ → ℝ := fun p s => rate p.1 s
  have hpairRate : Continuous (Function.uncurry pairRate) := by
    exact hrate.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hzeroToTime : Continuous (fun p : ℝ × ℝ =>
      ∫ s in (0 : ℝ)..p.2, rate p.1 s) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hpairRate continuous_snd
  have hzeroToBirth : Continuous (fun p : ℝ × ℝ =>
      ∫ s in (0 : ℝ)..p.1, rate p.1 s) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hpairRate continuous_fst
  have hinterval : Continuous (fun p : ℝ × ℝ =>
      ∫ s in p.1..p.2, rate p.1 s) := by
    have heq : (fun p : ℝ × ℝ => ∫ s in p.1..p.2, rate p.1 s) =
        fun p => (∫ s in (0 : ℝ)..p.2, rate p.1 s) -
          ∫ s in (0 : ℝ)..p.1, rate p.1 s := by
      funext p
      exact (intervalIntegral.integral_interval_sub_left
        ((hrate.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 p.2)
        ((hrate.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 p.1)).symm
    rw [heq]
    exact hzeroToTime.sub hzeroToBirth
  exact Real.continuous_exp.comp (hinterval.neg.congr fun p => by
    rfl)

theorem newbornSurvivalFromBirth_hasDerivAt {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (birth time : ℝ) :
    HasDerivAt (newbornSurvivalFromBirth hT hazard M rho m birth)
      (-meanPathFeedback hT M rho m time * hazard (time - birth) *
        newbornSurvivalFromBirth hT hazard M rho m birth time) time := by
  let rate : ℝ → ℝ := fun s =>
    meanPathFeedback hT M rho m s * hazard (s - birth)
  have hrate : Continuous rate :=
    (continuous_meanPathFeedback hT M rho m).mul
      (hhazard.comp (continuous_id.sub continuous_const))
  have hIntegral : HasDerivAt (fun u => ∫ s in birth..u, rate s)
      (rate time) time :=
    intervalIntegral.integral_hasDerivAt_right
      (hrate.intervalIntegrable birth time)
      hrate.aestronglyMeasurable.stronglyMeasurableAtFilter
      hrate.continuousAt
  have hExp := hIntegral.neg.exp
  convert hExp using 1
  all_goals simp [newbornSurvivalFromBirth, rate, sub_eq_add_neg]
  all_goals ring

/-- Integrated survival equation between a reset time and an observation
time. -/
theorem newbornSurvivalFromBirth_integral_equation {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (birth time : ℝ) :
    newbornSurvivalFromBirth hT hazard M rho m birth time = 1 -
      ∫ s in birth..time,
        meanPathFeedback hT M rho m s * hazard (s - birth) *
          newbornSurvivalFromBirth hT hazard M rho m birth s := by
  let loss : ℝ → ℝ := fun s =>
    meanPathFeedback hT M rho m s * hazard (s - birth) *
      newbornSurvivalFromBirth hT hazard M rho m birth s
  have hderiv : ∀ s, HasDerivAt
      (newbornSurvivalFromBirth hT hazard M rho m birth) (-loss s) s := by
    intro s
    rw [show -loss s =
        -meanPathFeedback hT M rho m s * hazard (s - birth) *
          newbornSurvivalFromBirth hT hazard M rho m birth s by
      dsimp [loss]
      ring]
    exact newbornSurvivalFromBirth_hasDerivAt hT hazard hhazard M rho m birth s
  have hloss : Continuous loss := by
    exact ((continuous_meanPathFeedback hT M rho m).mul
      (hhazard.comp (continuous_id.sub continuous_const))).mul
      (continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt)
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) (hloss.neg.intervalIntegrable birth time)
  have hone : newbornSurvivalFromBirth hT hazard M rho m birth birth = 1 := by
    simp [newbornSurvivalFromBirth]
  rw [intervalIntegral.integral_neg] at hfund
  dsimp [loss] at hfund ⊢
  rw [hone] at hfund
  linarith

theorem newbornKilling_eq_birth_interval {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (birth age : ℝ) :
    newbornMeanPathKilling hT hazard M rho m birth age =
      ∫ time in birth..birth + age,
        meanPathFeedback hT M rho m time * hazard (time - birth) := by
  unfold newbornMeanPathKilling
  let f : ℝ → ℝ := fun time =>
    meanPathFeedback hT M rho m time * hazard (time - birth)
  have hchange := intervalIntegral.integral_comp_add_right
    (a := (0 : ℝ)) (b := age) f birth
  simp only [zero_add] at hchange
  calc
    (∫ s in (0 : ℝ)..age,
        meanPathFeedback hT M rho m (birth + s) * hazard s) =
        ∫ s in (0 : ℝ)..age, f (s + birth) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp [f]
      congr 2 <;> ring
    _ = ∫ time in birth..age + birth, f time := hchange
    _ = ∫ time in birth..birth + age,
        meanPathFeedback hT M rho m time * hazard (time - birth) := by
      rw [add_comm age birth]

/-- Birth-time form of the reset-born mass.  It avoids differentiating the
renewal flux when the observation time varies. -/
theorem newbornMassContribution_eq_birthIntegral {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (t : ℝ) :
    newbornMassContribution hT hazard M rho m t =
      ∫ birth in (0 : ℝ)..t,
        meanPathFlux hT M rho m birth *
          newbornSurvivalFromBirth hT hazard M rho m birth t := by
  let g : ℝ → ℝ := fun birth =>
    meanPathFlux hT M rho m birth *
      newbornSurvivalFromBirth hT hazard M rho m birth t
  have hreverse := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := t) g t
  simp only [sub_self, sub_zero] at hreverse
  rw [← hreverse]
  unfold newbornMassContribution
  apply intervalIntegral.integral_congr
  intro age hage
  dsimp [g, newbornSurvivalFromBirth]
  have hk := newbornKilling_eq_birth_interval hT hazard M rho m (t - age) age
  unfold newbornMeanPathKilling at hk
  rw [show t - age + age = t by ring] at hk
  rw [hk]

/-- Birth-time representation of the reset-born contribution to the bare
hazard mean. -/
theorem newbornMeanContribution_eq_birthIntegral {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (t : ℝ) :
    newbornMeanContribution hT hazard M rho m t =
      ∫ birth in (0 : ℝ)..t,
        hazard (t - birth) * meanPathFlux hT M rho m birth *
          newbornSurvivalFromBirth hT hazard M rho m birth t := by
  let g : ℝ → ℝ := fun birth =>
    hazard (t - birth) * meanPathFlux hT M rho m birth *
      newbornSurvivalFromBirth hT hazard M rho m birth t
  have hreverse := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := t) g t
  simp only [sub_self, sub_zero] at hreverse
  rw [← hreverse]
  unfold newbornMeanContribution
  apply intervalIntegral.integral_congr
  intro age hage
  dsimp [g, newbornSurvivalFromBirth]
  have hk := newbornKilling_eq_birth_interval hT hazard M rho m (t - age) age
  unfold newbornMeanPathKilling at hk
  rw [show t - age + age = t by ring] at hk
  rw [hk]
  congr 3
  ring

/-- Birth-time representation of the reset-born test moment. -/
theorem newbornTestContribution_eq_birthIntegral {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (test : ℝ → ℝ) (t : ℝ) :
    newbornTestContribution hT hazard M rho m test t =
      ∫ birth in (0 : ℝ)..t,
        test (t - birth) * meanPathFlux hT M rho m birth *
          newbornSurvivalFromBirth hT hazard M rho m birth t := by
  let g : ℝ → ℝ := fun birth =>
    test (t - birth) * meanPathFlux hT M rho m birth *
      newbornSurvivalFromBirth hT hazard M rho m birth t
  have hreverse := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := t) g t
  simp only [sub_self, sub_zero] at hreverse
  rw [← hreverse]
  unfold newbornTestContribution
  apply intervalIntegral.integral_congr
  intro age hage
  dsimp [g, newbornSurvivalFromBirth]
  have hk := newbornKilling_eq_birth_interval hT hazard M rho m (t - age) age
  unfold newbornMeanPathKilling at hk
  rw [show t - age + age = t by ring] at hk
  rw [hk]
  congr 3
  ring

/-- Weak balance of the reset-born test moment. -/
theorem newbornTestContribution_integral_equation {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (test test' : ℝ → ℝ) (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest'Continuous : Continuous test') (t : ℝ) (ht : 0 ≤ t) :
    newbornTestContribution hT hazard M rho m test t =
      test 0 * (∫ birth in (0 : ℝ)..t, meanPathFlux hT M rho m birth) +
        ∫ time in (0 : ℝ)..t,
          newbornTestContribution hT hazard M rho m
            (fun age => test' age - meanPathFeedback hT M rho m time *
              hazard age * test age) time := by
  have htestContinuous : Continuous test :=
    continuous_iff_continuousAt.mpr fun age => (htest age).continuousAt
  let gain : ℝ → ℝ → ℝ := fun birth time =>
    meanPathFlux hT M rho m birth *
      (test' (time - birth) - meanPathFeedback hT M rho m time *
        hazard (time - birth) * test (time - birth)) *
      newbornSurvivalFromBirth hT hazard M rho m birth time
  have hgain : Continuous (Function.uncurry gain) := by
    exact ((((continuous_meanPathFlux hT M rho m).comp continuous_fst).mul
      ((htest'Continuous.comp (continuous_snd.sub continuous_fst)).sub
        ((((continuous_meanPathFeedback hT M rho m).comp continuous_snd).mul
          (hhazard.comp (continuous_snd.sub continuous_fst))).mul
          (htestContinuous.comp (continuous_snd.sub continuous_fst))))).mul
      (continuous_newbornSurvivalFromBirth_uncurry hT hazard hhazard M rho m))
  have hpoint : ∀ birth time,
      test (time - birth) * meanPathFlux hT M rho m birth *
          newbornSurvivalFromBirth hT hazard M rho m birth time =
        test 0 * meanPathFlux hT M rho m birth +
          ∫ s in birth..time, gain birth s := by
    intro birth time
    let q : ℝ → ℝ := fun s => test (s - birth) *
      meanPathFlux hT M rho m birth *
        newbornSurvivalFromBirth hT hazard M rho m birth s
    have hqderiv : ∀ s, HasDerivAt q (gain birth s) s := by
      intro s
      have htestComp : HasDerivAt (fun u => test (u - birth))
          (test' (s - birth)) s := by
        simpa [Function.comp_def] using
          (htest (s - birth)).comp s ((hasDerivAt_id s).sub_const birth)
      have hsurv := newbornSurvivalFromBirth_hasDerivAt hT hazard hhazard
        M rho m birth s
      convert (htestComp.mul_const (meanPathFlux hT M rho m birth)).mul hsurv using 1
      dsimp [gain, q]
      ring
    have hgainSlice : Continuous (gain birth) :=
      hgain.comp (continuous_const.prodMk continuous_id)
    have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hqderiv s) (hgainSlice.intervalIntegrable birth time)
    have hqBirth : q birth = test 0 * meanPathFlux hT M rho m birth := by
      simp [q, newbornSurvivalFromBirth]
    change q time = test 0 * meanPathFlux hT M rho m birth +
      ∫ s in birth..time, gain birth s
    rw [hqBirth] at hfund
    linarith
  have hinner : Continuous (fun birth : ℝ => ∫ time in birth..t, gain birth time) := by
    have hzeroToT : Continuous (fun birth : ℝ =>
        ∫ time in (0 : ℝ)..t, gain birth time) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hgain continuous_const
    have hzeroToBirth : Continuous (fun birth : ℝ =>
        ∫ time in (0 : ℝ)..birth, gain birth time) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hgain continuous_id
    have heq : (fun birth : ℝ => ∫ time in birth..t, gain birth time) =
        fun birth => (∫ time in (0 : ℝ)..t, gain birth time) -
          ∫ time in (0 : ℝ)..birth, gain birth time := by
      funext birth
      exact (intervalIntegral.integral_interval_sub_left
        ((hgain.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t)
        ((hgain.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 birth)).symm
    rw [heq]
    exact hzeroToT.sub hzeroToBirth
  rw [newbornTestContribution_eq_birthIntegral hT hazard M rho m test t]
  calc
    (∫ birth in (0 : ℝ)..t,
        test (t - birth) * meanPathFlux hT M rho m birth *
          newbornSurvivalFromBirth hT hazard M rho m birth t) =
        ∫ birth in (0 : ℝ)..t,
          (test 0 * meanPathFlux hT M rho m birth +
            ∫ time in birth..t, gain birth time) := by
      apply intervalIntegral.integral_congr
      intro birth hbirth
      change test (t - birth) * meanPathFlux hT M rho m birth *
          newbornSurvivalFromBirth hT hazard M rho m birth t =
        test 0 * meanPathFlux hT M rho m birth +
          ∫ time in birth..t, gain birth time
      exact hpoint birth t
    _ = test 0 * (∫ birth in (0 : ℝ)..t, meanPathFlux hT M rho m birth) +
        ∫ birth in (0 : ℝ)..t, ∫ time in birth..t, gain birth time := by
      have hfirst : IntervalIntegrable (fun birth =>
          test 0 * meanPathFlux hT M rho m birth) volume 0 t :=
        (continuous_const.mul (continuous_meanPathFlux hT M rho m)).intervalIntegrable 0 t
      have hsecond : IntervalIntegrable (fun birth =>
          ∫ time in birth..t, gain birth time) volume 0 t :=
        hinner.intervalIntegrable 0 t
      rw [intervalIntegral.integral_add hfirst hsecond,
        intervalIntegral.integral_const_mul]
    _ = test 0 * (∫ birth in (0 : ℝ)..t, meanPathFlux hT M rho m birth) +
        ∫ time in (0 : ℝ)..t, ∫ birth in (0 : ℝ)..time, gain birth time := by
      rw [continuous_triangle_integral_swap gain hgain t ht]
    _ = test 0 * (∫ birth in (0 : ℝ)..t, meanPathFlux hT M rho m birth) +
        ∫ time in (0 : ℝ)..t,
          newbornTestContribution hT hazard M rho m
            (fun age => test' age - meanPathFeedback hT M rho m time *
              hazard age * test age) time := by
      congr 1
      apply intervalIntegral.integral_congr
      intro time htime
      change (∫ birth in (0 : ℝ)..time, gain birth time) =
        newbornTestContribution hT hazard M rho m
          (fun age => test' age - meanPathFeedback hT M rho m time *
            hazard age * test age) time
      rw [newbornTestContribution_eq_birthIntegral hT hazard M rho m
        (fun age => test' age - meanPathFeedback hT M rho m time *
          hazard age * test age) time]
      apply intervalIntegral.integral_congr
      intro birth hbirth
      dsimp [gain]
      ring

/-- Weak balance of the test moment transported from the initial line. -/
theorem oldTestContribution_integral_equation {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest'Continuous : Continuous test') (t : ℝ) (ht : 0 ≤ t) :
    oldTestContribution hT initial hazard M rho m test t =
      (∫ x : ℝ, test x * initial x) +
        ∫ time in (0 : ℝ)..t,
          oldTestContribution hT initial hazard M rho m
            (fun age => test' age - meanPathFeedback hT M rho m time *
              hazard age * test age) time := by
  have htestContinuous : Continuous test :=
    continuous_iff_continuousAt.mpr fun age => (htest age).continuousAt
  let oldChar : ℝ → ℝ → ℝ := fun x time =>
    oldCharacteristic initial (meanPathFeedback hT M rho m) hazard x time
  have holdChar : Continuous (Function.uncurry oldChar) := by
    change Continuous (fun p : ℝ × ℝ => initial p.1 *
      Real.exp (-(∫ s in (0 : ℝ)..p.2,
        meanPathFeedback hT M rho m s * hazard (p.1 + s))))
    exact (hinitial.comp continuous_fst).mul
      (Real.continuous_exp.comp
        (continuous_oldKillingKernel hT hazard hhazard M rho m).neg)
  let gain : ℝ → ℝ → ℝ := fun x time =>
    (test' (x + time) - meanPathFeedback hT M rho m time *
      hazard (x + time) * test (x + time)) * oldChar x time
  have hgain : Continuous (Function.uncurry gain) := by
    have hkillTerm : Continuous (fun p : ℝ × ℝ =>
        meanPathFeedback hT M rho m p.2 * hazard (p.1 + p.2) *
          test (p.1 + p.2)) :=
      ((((continuous_meanPathFeedback hT M rho m).comp continuous_snd).mul
        (hhazard.comp (continuous_fst.add continuous_snd))).mul
        (htestContinuous.comp (continuous_fst.add continuous_snd)))
    exact ((htest'Continuous.comp (continuous_fst.add continuous_snd)).sub
      hkillTerm).mul holdChar
  have hpoint : ∀ x time,
      test (x + time) * oldChar x time =
        test x * initial x + ∫ s in (0 : ℝ)..time, gain x s := by
    intro x time
    let q : ℝ → ℝ := fun s => test (x + s) * oldChar x s
    have hqderiv : ∀ s, HasDerivAt q (gain x s) s := by
      intro s
      have htestComp : HasDerivAt (fun u => test (x + u))
          (test' (x + s)) s := by
        have hadd : HasDerivAt (fun u : ℝ => x + u) 1 s := by
          simpa using (hasDerivAt_const s x).add (hasDerivAt_id s)
        simpa [Function.comp_def] using (htest (x + s)).comp s hadd
      have hchar := oldCharacteristic_hasDerivAt initial
        (meanPathFeedback hT M rho m) hazard x s
        (continuous_meanPathFeedback hT M rho m) hhazard
      convert htestComp.mul hchar using 1
      dsimp [gain, q, oldChar]
      ring
    have hgainSlice : Continuous (gain x) :=
      hgain.comp (continuous_const.prodMk continuous_id)
    have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hqderiv s) (hgainSlice.intervalIntegrable 0 time)
    have hqzero : q 0 = test x * initial x := by
      simp [q, oldChar]
    change q time = test x * initial x + ∫ s in (0 : ℝ)..time, gain x s
    rw [hqzero] at hfund
    linarith
  have hinner : Continuous (fun x : ℝ => ∫ time in (0 : ℝ)..t, gain x time) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hgain continuous_const
  have hfirstInt : Integrable (fun x : ℝ => test x * initial x) := by
    exact (htestContinuous.mul hinitial).integrable_of_hasCompactSupport
      hinitialCompact.mul_left
  have hinnerCompact : HasCompactSupport
      (fun x : ℝ => ∫ time in (0 : ℝ)..t, gain x time) := by
    apply hinitialCompact.mono
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro hinitialZero
    apply hx
    have hgainzero : gain x = 0 := by
      funext time
      simp [gain, oldChar, oldCharacteristic, hinitialZero]
    rw [hgainzero]
    simp
  have hinnerInt : Integrable (fun x : ℝ =>
      ∫ time in (0 : ℝ)..t, gain x time) :=
    hinner.integrable_of_hasCompactSupport hinnerCompact
  rw [oldTestContribution]
  calc
    (∫ x : ℝ, test (x + t) * initial x *
        Real.exp (-(∫ s in (0 : ℝ)..t,
          meanPathFeedback hT M rho m s * hazard (x + s)))) =
        ∫ x : ℝ, test (x + t) * oldChar x t := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [oldChar]
      unfold oldCharacteristic oldKilling
      ring

    _ =
        ∫ x : ℝ, (test x * initial x +
          ∫ time in (0 : ℝ)..t, gain x time) := by
      apply integral_congr_ae
      filter_upwards with x
      exact hpoint x t
    _ = (∫ x : ℝ, test x * initial x) +
        ∫ x : ℝ, ∫ time in (0 : ℝ)..t, gain x time := by
      rw [integral_add hfirstInt hinnerInt]
    _ = (∫ x : ℝ, test x * initial x) +
        ∫ time in (0 : ℝ)..t, ∫ x : ℝ, gain x time := by
      rw [integral_interval_integral_swap_of_uniform_compact_support gain hgain
        (tsupport initial) hinitialCompact (fun x hx time => by
          simp [gain, oldChar, oldCharacteristic]
          have hzero : initial x = 0 := by
            by_contra hne
            exact hx (subset_closure (Function.mem_support.mpr hne))
          simp [hzero]) t ht]
    _ = (∫ x : ℝ, test x * initial x) +
        ∫ time in (0 : ℝ)..t,
          oldTestContribution hT initial hazard M rho m
            (fun age => test' age - meanPathFeedback hT M rho m time *
              hazard age * test age) time := by
      congr 1
      apply intervalIntegral.integral_congr
      intro time htime
      unfold oldTestContribution
      apply integral_congr_ae
      filter_upwards with x
      dsimp [gain, oldChar]
      unfold oldCharacteristic oldKilling
      ring

/-- Weak balance of the old-data test moment for an integrable restart
density.  Compactness of the test and its derivative supplies the uniform
spatial multiplier; the initial density itself need not be compact or
continuous. -/
theorem oldTestContribution_integral_equation_of_integrable {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test')
    (t : ℝ) (ht : 0 ≤ t) :
    oldTestContribution hT initial hazard M rho m test t =
      (∫ x : ℝ, test x * initial x) +
        ∫ time in (0 : ℝ)..t,
          oldTestContribution hT initial hazard M rho m
            (fun age => test' age - meanPathFeedback hT M rho m time *
              hazard age * test age) time := by
  have htestContinuous : Continuous test :=
    continuous_iff_continuousAt.mpr fun age => (htest age).continuousAt
  obtain ⟨K, hK⟩ := htestContinuous.bounded_above_of_compact_support htestCompact
  obtain ⟨K', hK'⟩ :=
    htest'Continuous.bounded_above_of_compact_support htest'Compact
  have hK0 : 0 ≤ K := (norm_nonneg (test 0)).trans (hK 0)
  have hK'0 : 0 ≤ K' := (norm_nonneg (test' 0)).trans (hK' 0)
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans (hM (Set.projIcc 0 T hT 0)).2
  let C : ℝ := (B / rho) ^ (m - 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  let oldChar : ℝ → ℝ → ℝ := fun x time =>
    oldCharacteristic initial (meanPathFeedback hT M rho m) hazard x time
  have hkcont : Continuous (fun p : ℝ × ℝ =>
      oldMeanPathKilling hT hazard M rho m p.1 p.2) :=
    continuous_oldKillingKernel hT hazard hhazard M rho m
  have holdCharMeas : AEStronglyMeasurable (Function.uncurry oldChar) := by
    have hi : AEStronglyMeasurable (fun p : ℝ × ℝ => initial p.1) :=
      hinitial.aestronglyMeasurable.comp_fst
    have he : AEStronglyMeasurable
        (fun p : ℝ × ℝ => Real.exp (-oldMeanPathKilling hT hazard M rho m p.1 p.2)) :=
      (Real.continuous_exp.comp hkcont.neg).aestronglyMeasurable
    simpa [oldChar, oldCharacteristic, oldKilling, oldMeanPathKilling] using hi.mul he
  let gain : ℝ → ℝ → ℝ := fun x time =>
    (test' (x + time) - meanPathFeedback hT M rho m time *
      hazard (x + time) * test (x + time)) * oldChar x time
  have hcoefContinuous : Continuous (fun p : ℝ × ℝ =>
      test' (p.1 + p.2) - meanPathFeedback hT M rho m p.2 *
        hazard (p.1 + p.2) * test (p.1 + p.2)) := by
    exact (htest'Continuous.comp (continuous_fst.add continuous_snd)).sub
      ((((continuous_meanPathFeedback hT M rho m).comp continuous_snd).mul
        (hhazard.comp (continuous_fst.add continuous_snd))).mul
        (htestContinuous.comp (continuous_fst.add continuous_snd)))
  have hgainMeas : AEStronglyMeasurable (Function.uncurry gain) := by
    exact hcoefContinuous.aestronglyMeasurable.mul holdCharMeas
  have hpoint : ∀ x time,
      test (x + time) * oldChar x time =
        test x * initial x + ∫ s in (0 : ℝ)..time, gain x s := by
    intro x time
    let q : ℝ → ℝ := fun s => test (x + s) * oldChar x s
    have hqderiv : ∀ s, HasDerivAt q (gain x s) s := by
      intro s
      have htestComp : HasDerivAt (fun u => test (x + u)) (test' (x + s)) s := by
        have hadd : HasDerivAt (fun u : ℝ => x + u) 1 s := by
          simpa using (hasDerivAt_const s x).add (hasDerivAt_id s)
        simpa [Function.comp_def] using (htest (x + s)).comp s hadd
      have hchar := oldCharacteristic_hasDerivAt initial
        (meanPathFeedback hT M rho m) hazard x s
        (continuous_meanPathFeedback hT M rho m) hhazard
      convert htestComp.mul hchar using 1
      dsimp [gain, q, oldChar]
      ring
    have hgainSlice : Continuous (gain x) := by
      dsimp [gain, oldChar, oldCharacteristic]
      exact ((htest'Continuous.comp (continuous_const.add continuous_id)).sub
        ((((continuous_meanPathFeedback hT M rho m).mul
          (hhazard.comp (continuous_const.add continuous_id))).mul
          (htestContinuous.comp (continuous_const.add continuous_id))))).mul
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_oldKillingKernel hT hazard hhazard M rho m).comp
            (continuous_const.prodMk continuous_id)).neg))
    have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hqderiv s) (hgainSlice.intervalIntegrable 0 time)
    have hqzero : q 0 = test x * initial x := by simp [q, oldChar]
    change q time = test x * initial x + ∫ s in (0 : ℝ)..time, gain x s
    rw [hqzero] at hfund
    linarith
  let D : ℝ := K' + C * H * K
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let g : ℝ → ℝ := fun x => D * |initial x|
  have hg : Integrable g := hinitial.abs.const_mul D
  have hgainBound : ∀ x s, s ∈ Set.Ioc (0 : ℝ) t → ‖gain x s‖ ≤ ‖g x‖ := by
    intro x s hs
    by_cases hx : x < 0
    · simp [gain, oldChar, oldCharacteristic, g, hinitialNegative x hx]
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hxs0 : 0 ≤ x + s := add_nonneg hx0 hs.1.le
      have hc0 := meanPathFeedback_nonneg hT m hrho hM s
      have hcC := meanPathFeedback_le hT m hrho hM s
      have hh0 := (hhazardBound (x + s) (Set.mem_Ici.mpr hxs0)).1
      have hhH := (hhazardBound (x + s) (Set.mem_Ici.mpr hxs0)).2
      have hkill : 0 ≤ oldMeanPathKilling hT hazard M rho m x s :=
        oldMeanPathKilling_nonneg hT m hrho hM
          (fun age hage => (hhazardBound age hage).1) hx0 hs.1.le
      have hexp : Real.exp (-oldMeanPathKilling hT hazard M rho m x s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hkill)
      have hcoef : |test' (x + s) - meanPathFeedback hT M rho m s *
          hazard (x + s) * test (x + s)| ≤ D := by
        have ht' : |test' (x + s)| ≤ K' := by
          simpa [Real.norm_eq_abs] using hK' (x + s)
        have ht : |test (x + s)| ≤ K := by
          simpa [Real.norm_eq_abs] using hK (x + s)
        calc
          |test' (x + s) - meanPathFeedback hT M rho m s *
              hazard (x + s) * test (x + s)| ≤
            |test' (x + s)| + |meanPathFeedback hT M rho m s *
              hazard (x + s) * test (x + s)| := abs_sub _ _
          _ ≤ K' + C * H * K := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hh0]
            exact add_le_add ht' (by gcongr)
          _ = D := rfl
      change ‖(test' (x + s) - meanPathFeedback hT M rho m s *
          hazard (x + s) * test (x + s)) *
          (initial x * Real.exp (-oldMeanPathKilling hT hazard M rho m x s))‖ ≤
        ‖D * |initial x|‖
      have hrhs : ‖D * |initial x|‖ = D * |initial x| :=
        Real.norm_of_nonneg (mul_nonneg hD (abs_nonneg _))
      rw [hrhs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      calc
        |test' (x + s) - meanPathFeedback hT M rho m s * hazard (x + s) *
            test (x + s)| * (|initial x| *
              Real.exp (-(∫ u in (0 : ℝ)..s,
                meanPathFeedback hT M rho m u * hazard (x + u)))) ≤
          D * (|initial x| *
              Real.exp (-(∫ u in (0 : ℝ)..s,
                meanPathFeedback hT M rho m u * hazard (x + u)))) := by
            gcongr
        _ ≤ D * (|initial x| * 1) := by
          gcongr
          simpa [oldMeanPathKilling] using hexp
        _ = D * |initial x| := by ring
  have hfirstInt : Integrable (fun x : ℝ => test x * initial x) :=
    hinitial.bdd_mul htestContinuous.aestronglyMeasurable
      (ae_of_all _ fun x => hK x)
  have hinnerInt : Integrable (fun x : ℝ =>
      ∫ time in (0 : ℝ)..t, gain x time) :=
    integrable_intervalIntegral_of_dominated gain hgainMeas g hg t ht hgainBound
  rw [oldTestContribution]
  calc
    (∫ x : ℝ, test (x + t) * initial x *
        Real.exp (-(∫ s in (0 : ℝ)..t,
          meanPathFeedback hT M rho m s * hazard (x + s)))) =
        ∫ x : ℝ, test (x + t) * oldChar x t := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [oldChar]
      unfold oldCharacteristic oldKilling
      ring
    _ = ∫ x : ℝ, (test x * initial x +
          ∫ time in (0 : ℝ)..t, gain x time) := by
      apply integral_congr_ae
      filter_upwards with x
      exact hpoint x t
    _ = (∫ x : ℝ, test x * initial x) +
        ∫ x : ℝ, ∫ time in (0 : ℝ)..t, gain x time := by
      rw [integral_add hfirstInt hinnerInt]
    _ = (∫ x : ℝ, test x * initial x) +
        ∫ time in (0 : ℝ)..t, ∫ x : ℝ, gain x time := by
      rw [integral_interval_integral_swap_of_dominated gain hgainMeas g hg t ht
        hgainBound]
    _ = (∫ x : ℝ, test x * initial x) +
        ∫ time in (0 : ℝ)..t,
          oldTestContribution hT initial hazard M rho m
            (fun age => test' age - meanPathFeedback hT M rho m time *
              hazard age * test age) time := by
      congr 1
      apply intervalIntegral.integral_congr
      intro time htime
      unfold oldTestContribution
      apply integral_congr_ae
      filter_upwards with x
      dsimp [gain, oldChar]
      unfold oldCharacteristic oldKilling
      ring

/-- The old-data generator moment is interval-integrable for every integrable
restart density and compactly supported smooth test. -/
theorem intervalIntegrable_oldTestGenerator_of_integrable {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test')
    (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun time =>
      oldTestContribution hT initial hazard M rho m
        (fun age => test' age - meanPathFeedback hT M rho m time *
          hazard age * test age) time) volume 0 t := by
  have htestContinuous : Continuous test :=
    continuous_iff_continuousAt.mpr fun age => (htest age).continuousAt
  obtain ⟨K, hK⟩ := htestContinuous.bounded_above_of_compact_support htestCompact
  obtain ⟨K', hK'⟩ :=
    htest'Continuous.bounded_above_of_compact_support htest'Compact
  have hK0 : 0 ≤ K := (norm_nonneg (test 0)).trans (hK 0)
  have hK'0 : 0 ≤ K' := (norm_nonneg (test' 0)).trans (hK' 0)
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans (hM (Set.projIcc 0 T hT 0)).2
  let C : ℝ := (B / rho) ^ (m - 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  let G : ℝ → ℝ → ℝ := fun time age =>
    test' age - meanPathFeedback hT M rho m time * hazard age * test age
  let gain : ℝ → ℝ → ℝ := fun x time =>
    G time (x + time) * initial x *
      Real.exp (-oldMeanPathKilling hT hazard M rho m x time)
  have hgainMeas : AEStronglyMeasurable (Function.uncurry gain) := by
    have hi : AEStronglyMeasurable (fun p : ℝ × ℝ => initial p.1) :=
      hinitial.aestronglyMeasurable.comp_fst
    have hcoef : Continuous (fun p : ℝ × ℝ => G p.2 (p.1 + p.2)) := by
      exact (htest'Continuous.comp (continuous_fst.add continuous_snd)).sub
        ((((continuous_meanPathFeedback hT M rho m).comp continuous_snd).mul
          (hhazard.comp (continuous_fst.add continuous_snd))).mul
          (htestContinuous.comp (continuous_fst.add continuous_snd)))
    have hexp : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        Real.exp (-oldMeanPathKilling hT hazard M rho m p.1 p.2)) :=
      (Real.continuous_exp.comp
        (continuous_oldKillingKernel hT hazard hhazard M rho m).neg).aestronglyMeasurable
    simpa [gain] using hcoef.aestronglyMeasurable.mul hi |>.mul hexp
  let D : ℝ := K' + C * H * K
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let g : ℝ → ℝ := fun x => D * |initial x|
  have hg : Integrable g := hinitial.abs.const_mul D
  have hgainBound : ∀ x s, s ∈ Set.Ioc (0 : ℝ) t → ‖gain x s‖ ≤ ‖g x‖ := by
    intro x s hs
    by_cases hx : x < 0
    · simp [gain, g, hinitialNegative x hx]
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hxs0 : 0 ≤ x + s := add_nonneg hx0 hs.1.le
      have hc0 := meanPathFeedback_nonneg hT m hrho hM s
      have hcC := meanPathFeedback_le hT m hrho hM s
      have hh0 := (hhazardBound (x + s) (Set.mem_Ici.mpr hxs0)).1
      have hhH := (hhazardBound (x + s) (Set.mem_Ici.mpr hxs0)).2
      have hkill : 0 ≤ oldMeanPathKilling hT hazard M rho m x s :=
        oldMeanPathKilling_nonneg hT m hrho hM
          (fun age hage => (hhazardBound age hage).1) hx0 hs.1.le
      have hexp : Real.exp (-oldMeanPathKilling hT hazard M rho m x s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hkill)
      have hcoef : |G s (x + s)| ≤ D := by
        have ht' : |test' (x + s)| ≤ K' := by
          simpa [Real.norm_eq_abs] using hK' (x + s)
        have htst : |test (x + s)| ≤ K := by
          simpa [Real.norm_eq_abs] using hK (x + s)
        calc
          |G s (x + s)| ≤ |test' (x + s)| +
              |meanPathFeedback hT M rho m s * hazard (x + s) *
                test (x + s)| := by
            dsimp [G]
            exact abs_sub _ _
          _ ≤ K' + C * H * K := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hh0]
            exact add_le_add ht' (by gcongr)
          _ = D := rfl
      change ‖G s (x + s) * initial x *
          Real.exp (-oldMeanPathKilling hT hazard M rho m x s)‖ ≤
        ‖D * |initial x|‖
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hD, abs_abs]
      calc
        |G s (x + s)| * |initial x| *
            Real.exp (-oldMeanPathKilling hT hazard M rho m x s) ≤
          D * |initial x| *
            Real.exp (-oldMeanPathKilling hT hazard M rho m x s) := by gcongr
        _ ≤ D * |initial x| * 1 := by gcongr
        _ = D * |initial x| := by ring
  have hbase := intervalIntegrable_integral_of_dominated gain hgainMeas g hg t ht
    hgainBound
  simpa [gain, G, oldTestContribution, oldMeanPathKilling] using hbase

/-- Weak characteristic moment equation with the boundary-reset term and
the transport/killing generator assembled. -/
theorem characteristicTestMoment_integral_equation {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest'Continuous : Continuous test') (t : ℝ) (ht : 0 ≤ t) :
    characteristicTestMoment hT initial hazard M rho m test t =
      (∫ x : ℝ, test x * initial x) +
        ∫ time in (0 : ℝ)..t,
          (test 0 * meanPathFlux hT M rho m time +
            characteristicTestMoment hT initial hazard M rho m
              (fun age => test' age - meanPathFeedback hT M rho m time *
                hazard age * test age) time) := by
  have htestContinuous : Continuous test :=
    continuous_iff_continuousAt.mpr fun age => (htest age).continuousAt
  let G : ℝ → ℝ → ℝ := fun time age =>
    test' age - meanPathFeedback hT M rho m time * hazard age * test age
  have hG : Continuous (Function.uncurry G) := by
    exact (htest'Continuous.comp continuous_snd).sub
      ((((continuous_meanPathFeedback hT M rho m).comp continuous_fst).mul
        (hhazard.comp continuous_snd)).mul (htestContinuous.comp continuous_snd))
  let oldG : ℝ → ℝ := fun time =>
    oldTestContribution hT initial hazard M rho m (G time) time
  have holdG : Continuous oldG := by
    let F : ℝ → ℝ → ℝ := fun time x =>
      G time (x + time) * initial x *
        Real.exp (-(∫ s in (0 : ℝ)..time,
          meanPathFeedback hT M rho m s * hazard (x + s)))
    have hF : Continuous (Function.uncurry F) := by
      exact (((hG.comp
        (continuous_fst.prodMk (continuous_snd.add continuous_fst))).mul
        (hinitial.comp continuous_snd)).mul
        (Real.continuous_exp.comp
          ((continuous_oldKillingKernel hT hazard hhazard M rho m).comp
            continuous_swap).neg))
    have hsupp : ∀ time x, x ∉ tsupport initial → F time x = 0 := by
      intro time x hx
      have hzero : initial x = 0 := by
        by_contra hne
        exact hx (subset_closure (Function.mem_support.mpr hne))
      simp [F, hzero]
    have hcont : ContinuousOn (fun time => ∫ x, F time x) Set.univ :=
      continuousOn_integral_of_compact_support (s := Set.univ)
        hinitialCompact hF.continuousOn (fun time x _ hx => hsupp time x hx)
    simpa [oldG, oldTestContribution, F, G, continuousOn_univ] using hcont
  let newG : ℝ → ℝ := fun time =>
    newbornTestContribution hT hazard M rho m (G time) time
  have hnewG : Continuous newG := by
    unfold newG newbornTestContribution
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · change Continuous (fun p : ℝ × ℝ =>
        G p.1 p.2 * meanPathFlux hT M rho m (p.1 - p.2) *
          Real.exp (-(∫ s in (0 : ℝ)..p.2,
            meanPathFeedback hT M rho m (p.1 - p.2 + s) * hazard s)))
      have hinner : Continuous (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2,
          meanPathFeedback hT M rho m (p.1 - p.2 + s) * hazard s) := by
        have hintegrand : Continuous (Function.uncurry
            (fun birth : ℝ => fun s =>
              meanPathFeedback hT M rho m (birth + s) * hazard s)) :=
          ((continuous_meanPathFeedback hT M rho m).comp
            (continuous_fst.add continuous_snd)).mul (hhazard.comp continuous_snd)
        have hbase : Continuous (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.2,
            meanPathFeedback hT M rho m (q.1 + s) * hazard s) := by
          simpa only using
            (intervalIntegral.continuous_parametric_primitive_of_continuous
              (μ := volume) hintegrand)
        exact hbase.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd)
      exact ((hG.mul ((continuous_meanPathFlux hT M rho m).comp
        (continuous_fst.sub continuous_snd))).mul
        (Real.continuous_exp.comp hinner.neg))
    · exact continuous_id
  have holdEq := oldTestContribution_integral_equation hT initial hazard
    hinitial hinitialCompact hhazard M rho m test test' htest htest'Continuous t ht
  have hnewEq := newbornTestContribution_integral_equation hT hazard hhazard M
    rho m test test' htest htest'Continuous t ht
  have hboundary : Continuous (fun time =>
      test 0 * meanPathFlux hT M rho m time) :=
    continuous_const.mul (continuous_meanPathFlux hT M rho m)
  have hcombine :
      (∫ time in (0 : ℝ)..t,
        (test 0 * meanPathFlux hT M rho m time + (oldG time + newG time))) =
        test 0 * (∫ time in (0 : ℝ)..t, meanPathFlux hT M rho m time) +
          ((∫ time in (0 : ℝ)..t, oldG time) +
            ∫ time in (0 : ℝ)..t, newG time) := by
    have hbInt : IntervalIntegrable (fun time =>
        test 0 * meanPathFlux hT M rho m time) volume 0 t :=
      hboundary.intervalIntegrable 0 t
    have holdInt : IntervalIntegrable oldG volume 0 t :=
      holdG.intervalIntegrable 0 t
    have hnewInt : IntervalIntegrable newG volume 0 t :=
      hnewG.intervalIntegrable 0 t
    have hsumInt : IntervalIntegrable (oldG + newG) volume 0 t :=
      (holdG.add hnewG).intervalIntegrable 0 t
    have houter := intervalIntegral.integral_add
      hbInt hsumInt
    have hinner := intervalIntegral.integral_add
      holdInt hnewInt
    calc
      (∫ time in (0 : ℝ)..t,
          (test 0 * meanPathFlux hT M rho m time +
            (oldG time + newG time))) =
          (∫ time in (0 : ℝ)..t,
            test 0 * meanPathFlux hT M rho m time) +
            ∫ time in (0 : ℝ)..t, (oldG time + newG time) := by
        simpa only [Pi.add_apply] using houter
      _ = test 0 * (∫ time in (0 : ℝ)..t,
            meanPathFlux hT M rho m time) +
          ((∫ time in (0 : ℝ)..t, oldG time) +
            ∫ time in (0 : ℝ)..t, newG time) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
  unfold characteristicTestMoment
  rw [holdEq, hnewEq]
  change ((∫ x : ℝ, test x * initial x) + ∫ time in (0 : ℝ)..t, oldG time) +
      (test 0 * (∫ birth in (0 : ℝ)..t, meanPathFlux hT M rho m birth) +
        ∫ time in (0 : ℝ)..t, newG time) = _
  rw [hcombine]
  ring

/-- Weak characteristic moment equation for an integrable restart density. -/
theorem characteristicTestMoment_integral_equation_of_integrable {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test')
    (t : ℝ) (ht : 0 ≤ t) :
    characteristicTestMoment hT initial hazard M rho m test t =
      (∫ x : ℝ, test x * initial x) +
        ∫ time in (0 : ℝ)..t,
          (test 0 * meanPathFlux hT M rho m time +
            characteristicTestMoment hT initial hazard M rho m
              (fun age => test' age - meanPathFeedback hT M rho m time *
                hazard age * test age) time) := by
  have htestContinuous : Continuous test :=
    continuous_iff_continuousAt.mpr fun age => (htest age).continuousAt
  let G : ℝ → ℝ → ℝ := fun time age =>
    test' age - meanPathFeedback hT M rho m time * hazard age * test age
  have hG : Continuous (Function.uncurry G) := by
    exact (htest'Continuous.comp continuous_snd).sub
      ((((continuous_meanPathFeedback hT M rho m).comp continuous_fst).mul
        (hhazard.comp continuous_snd)).mul (htestContinuous.comp continuous_snd))
  let oldG : ℝ → ℝ := fun time =>
    oldTestContribution hT initial hazard M rho m (G time) time
  let newG : ℝ → ℝ := fun time =>
    newbornTestContribution hT hazard M rho m (G time) time
  have hnewG : Continuous newG := by
    unfold newG newbornTestContribution
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · change Continuous (fun p : ℝ × ℝ =>
        G p.1 p.2 * meanPathFlux hT M rho m (p.1 - p.2) *
          Real.exp (-(∫ s in (0 : ℝ)..p.2,
            meanPathFeedback hT M rho m (p.1 - p.2 + s) * hazard s)))
      have hinner : Continuous (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2,
          meanPathFeedback hT M rho m (p.1 - p.2 + s) * hazard s) := by
        have hintegrand : Continuous (Function.uncurry
            (fun birth : ℝ => fun s =>
              meanPathFeedback hT M rho m (birth + s) * hazard s)) :=
          ((continuous_meanPathFeedback hT M rho m).comp
            (continuous_fst.add continuous_snd)).mul (hhazard.comp continuous_snd)
        have hbase : Continuous (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.2,
            meanPathFeedback hT M rho m (q.1 + s) * hazard s) := by
          simpa only using
            (intervalIntegral.continuous_parametric_primitive_of_continuous
              (μ := volume) hintegrand)
        exact hbase.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd)
      exact ((hG.mul ((continuous_meanPathFlux hT M rho m).comp
        (continuous_fst.sub continuous_snd))).mul
        (Real.continuous_exp.comp hinner.neg))
    · exact continuous_id
  have holdEq := oldTestContribution_integral_equation_of_integrable hT
    initial hazard hinitial hinitialNegative hhazard M B rho H m hrho hM
    hhazardBound test test' htest htestCompact htest'Continuous htest'Compact t ht
  have hnewEq := newbornTestContribution_integral_equation hT hazard hhazard M
    rho m test test' htest htest'Continuous t ht
  have hboundary : Continuous (fun time =>
      test 0 * meanPathFlux hT M rho m time) :=
    continuous_const.mul (continuous_meanPathFlux hT M rho m)
  have holdInt : IntervalIntegrable oldG volume 0 t := by
    simpa [oldG, G] using intervalIntegrable_oldTestGenerator_of_integrable hT
      initial hazard hinitial hinitialNegative hhazard M B rho H m hrho hM
      hhazardBound test test' htest htestCompact htest'Continuous htest'Compact t ht
  have hnewInt : IntervalIntegrable newG volume 0 t :=
    hnewG.intervalIntegrable 0 t
  have hcombine :
      (∫ time in (0 : ℝ)..t,
        (test 0 * meanPathFlux hT M rho m time + (oldG time + newG time))) =
        test 0 * (∫ time in (0 : ℝ)..t, meanPathFlux hT M rho m time) +
          ((∫ time in (0 : ℝ)..t, oldG time) +
            ∫ time in (0 : ℝ)..t, newG time) := by
    have hbInt : IntervalIntegrable (fun time =>
        test 0 * meanPathFlux hT M rho m time) volume 0 t :=
      hboundary.intervalIntegrable 0 t
    have hsumInt : IntervalIntegrable (oldG + newG) volume 0 t :=
      holdInt.add hnewInt
    have houter := intervalIntegral.integral_add hbInt hsumInt
    have hinner := intervalIntegral.integral_add holdInt hnewInt
    calc
      (∫ time in (0 : ℝ)..t,
          (test 0 * meanPathFlux hT M rho m time +
            (oldG time + newG time))) =
          (∫ time in (0 : ℝ)..t,
            test 0 * meanPathFlux hT M rho m time) +
            ∫ time in (0 : ℝ)..t, (oldG time + newG time) := by
        simpa only [Pi.add_apply] using houter
      _ = test 0 * (∫ time in (0 : ℝ)..t,
            meanPathFlux hT M rho m time) +
          ((∫ time in (0 : ℝ)..t, oldG time) +
            ∫ time in (0 : ℝ)..t, newG time) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
  unfold characteristicTestMoment
  rw [holdEq, hnewEq]
  change ((∫ x : ℝ, test x * initial x) + ∫ time in (0 : ℝ)..t, oldG time) +
      (test 0 * (∫ birth in (0 : ℝ)..t, meanPathFlux hT M rho m birth) +
        ∫ time in (0 : ℝ)..t, newG time) = _
  rw [hcombine]
  ring

/-- Smooth compact-test weak formulation with the renewal-boundary flux
displayed explicitly. -/
theorem densityFromMeanPath_weak_boundary_identity {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test') (t : ℝ) (ht : 0 ≤ t) :
    (∫ age in Set.Ici (0 : ℝ), test age *
      densityFromMeanPath hT initial hazard M rho m age t) =
      (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
        ∫ time in (0 : ℝ)..t,
          (test 0 * meanPathFlux hT M rho m time +
            ∫ age in Set.Ici (0 : ℝ),
              (test' age - meanPathFeedback hT M rho m time *
                hazard age * test age) *
                densityFromMeanPath hT initial hazard M rho m age time) := by
  have htestContinuous : Continuous test :=
    continuous_iff_continuousAt.mpr fun age => (htest age).continuousAt
  have hmoment := integral_test_densityFromMeanPath_eq_characteristicTestMoment
    hT initial hazard test hinitial hinitialCompact hinitialNegative hhazard
    htestContinuous htestCompact M rho m ht
  have hchar := characteristicTestMoment_integral_equation hT initial hazard
    hinitial hinitialCompact hhazard M rho m test test' htest htest'Continuous t ht
  have hinitialIntegral : (∫ x : ℝ, test x * initial x) =
      ∫ x in Set.Ici (0 : ℝ), test x * initial x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxneg : x < 0 := lt_of_not_ge (fun hx0 => hx (Set.mem_Ici.mpr hx0))
    simp [hinitialNegative x hxneg]
  rw [hmoment, hchar, hinitialIntegral]
  congr 1
  apply intervalIntegral.integral_congr
  intro time htime
  have htime' : 0 ≤ time := by
    rw [Set.uIcc_of_le ht] at htime
    exact htime.1
  let G : ℝ → ℝ := fun age => test' age -
    meanPathFeedback hT M rho m time * hazard age * test age
  have hGContinuous : Continuous G := by
    exact htest'Continuous.sub
      (((continuous_const.mul hhazard).mul htestContinuous))
  have hGCompact : HasCompactSupport G := by
    apply htest'Compact.sub
    exact htestCompact.mul_left
  have hGmoment := integral_test_densityFromMeanPath_eq_characteristicTestMoment
    hT initial hazard G hinitial hinitialCompact hinitialNegative hhazard
    hGContinuous hGCompact M rho m htime'
  change test 0 * meanPathFlux hT M rho m time +
      characteristicTestMoment hT initial hazard M rho m G time =
    test 0 * meanPathFlux hT M rho m time +
      ∫ age in Set.Ici (0 : ℝ), G age *
        densityFromMeanPath hT initial hazard M rho m age time
  rw [← hGmoment]

/-- Smooth compact-test weak formulation for an integrable restart density,
with the renewal-boundary flux displayed explicitly. -/
theorem densityFromMeanPath_weak_boundary_identity_of_integrable {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test')
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ age in Set.Ici (0 : ℝ), test age *
      densityFromMeanPath hT initial hazard M rho m age t) =
      (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
        ∫ time in (0 : ℝ)..t,
          (test 0 * meanPathFlux hT M rho m time +
            ∫ age in Set.Ici (0 : ℝ),
              (test' age - meanPathFeedback hT M rho m time *
                hazard age * test age) *
                densityFromMeanPath hT initial hazard M rho m age time) := by
  have htestContinuous : Continuous test :=
    continuous_iff_continuousAt.mpr fun age => (htest age).continuousAt
  have hmoment :=
    integral_test_densityFromMeanPath_eq_characteristicTestMoment_of_integrable
      hT initial hazard test hinitial hinitialNegative hhazard htestContinuous
      htestCompact M B rho H m hrho hM hhazardBound ht
  have hchar := characteristicTestMoment_integral_equation_of_integrable hT
    initial hazard hinitial hinitialNegative hhazard M B rho H m hrho hM
    hhazardBound test test' htest htestCompact htest'Continuous htest'Compact t ht
  have hinitialIntegral : (∫ x : ℝ, test x * initial x) =
      ∫ x in Set.Ici (0 : ℝ), test x * initial x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxneg : x < 0 := lt_of_not_ge (fun hx0 => hx (Set.mem_Ici.mpr hx0))
    simp [hinitialNegative x hxneg]
  rw [hmoment, hchar, hinitialIntegral]
  congr 1
  apply intervalIntegral.integral_congr
  intro time htime
  have htime' : 0 ≤ time := by
    rw [Set.uIcc_of_le ht] at htime
    exact htime.1
  let G : ℝ → ℝ := fun age => test' age -
    meanPathFeedback hT M rho m time * hazard age * test age
  have hGContinuous : Continuous G := by
    exact htest'Continuous.sub (((continuous_const.mul hhazard).mul htestContinuous))
  have hGCompact : HasCompactSupport G := by
    apply htest'Compact.sub
    exact htestCompact.mul_left
  have hGmoment :=
    integral_test_densityFromMeanPath_eq_characteristicTestMoment_of_integrable
      hT initial hazard G hinitial hinitialNegative hhazard hGContinuous
      hGCompact M B rho H m hrho hM hhazardBound htime'
  change test 0 * meanPathFlux hT M rho m time +
      characteristicTestMoment hT initial hazard M rho m G time =
    test 0 * meanPathFlux hT M rho m time +
      ∫ age in Set.Ici (0 : ℝ), G age *
        densityFromMeanPath hT initial hazard M rho m age time
  rw [← hGmoment]

/-- Smooth compact-test weak generator identity for the closed nonlinear age
equation.  The renewal boundary has been absorbed into the reset term
`f(0)-f(a)`. -/
theorem densityFromMeanPath_weak_generator_identity {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (rho H : ℝ) (m : ℕ)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    (test test' : ℝ → ℝ) (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test')
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ age in Set.Ici (0 : ℝ), test age *
      densityFromMeanPath hT initial hazard M rho m age t) =
      (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
        ∫ time in (0 : ℝ)..t, ∫ age in Set.Ici (0 : ℝ),
          (test' age + meanPathFeedback hT M rho m time * hazard age *
            (test 0 - test age)) *
            densityFromMeanPath hT initial hazard M rho m age time := by
  have hboundary := densityFromMeanPath_weak_boundary_identity hT initial hazard
    hinitial hinitialCompact hinitialNegative hhazard M rho m test test' htest
    htestCompact htest'Continuous htest'Compact t ht.1
  calc
    (∫ age in Set.Ici (0 : ℝ), test age *
        densityFromMeanPath hT initial hazard M rho m age t) =
        (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
          ∫ time in (0 : ℝ)..t,
            (test 0 * meanPathFlux hT M rho m time +
              ∫ age in Set.Ici (0 : ℝ),
                (test' age - meanPathFeedback hT M rho m time *
                  hazard age * test age) *
                  densityFromMeanPath hT initial hazard M rho m age time) := hboundary
    _ = (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
        ∫ time in (0 : ℝ)..t, ∫ age in Set.Ici (0 : ℝ),
          (test' age + meanPathFeedback hT M rho m time * hazard age *
            (test 0 - test age)) *
            densityFromMeanPath hT initial hazard M rho m age time := by
      congr 1
      apply intervalIntegral.integral_congr
      intro time htime
      have htime' : time ∈ Set.Icc (0 : ℝ) t := by
        simpa [Set.uIcc_of_le ht.1] using htime
      have htimeT : time ∈ Set.Icc (0 : ℝ) T :=
        ⟨htime'.1, htime'.2.trans ht.2⟩
      let density := densityFromMeanPath hT initial hazard M rho m
      let c := meanPathFeedback hT M rho m time
      let μ := volume.restrict (Set.Ici (0 : ℝ))
      have hp : Integrable (fun age => density age time) μ :=
        integrableOn_densityFromMeanPath hT initial hazard hinitial hinitialCompact
          hhazard M rho m htime'.1
      have hHazP : Integrable (fun age => hazard age * density age time) μ := by
        apply hp.bdd_mul hhazard.aestronglyMeasurable
        filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
        rw [Real.norm_eq_abs, abs_of_nonneg (hhazardBound age hage).1]
        exact (hhazardBound age hage).2
      have htestContinuous : Continuous test :=
        continuous_iff_continuousAt.mpr fun age => (htest age).continuousAt
      obtain ⟨K, hK⟩ :=
        htestContinuous.bounded_above_of_compact_support htestCompact
      obtain ⟨K', hK'⟩ :=
        htest'Continuous.bounded_above_of_compact_support htest'Compact
      have hD : Integrable (fun age => test' age * density age time) μ :=
        hp.bdd_mul htest'Continuous.aestronglyMeasurable
          (ae_of_all _ fun age => hK' age)
      have hTestHaz : Integrable
          (fun age => test age * (hazard age * density age time)) μ :=
        hHazP.bdd_mul
          htestContinuous.aestronglyMeasurable
          (ae_of_all _ fun age => hK age)
      have hKilling : Integrable
          (fun age => c * hazard age * test age * density age time) μ := by
        have hc := hTestHaz.const_mul c
        apply hc.congr
        filter_upwards with age
        dsimp [c]
        ring
      have hBirth : Integrable
          (fun age => (test 0 * c) * (hazard age * density age time)) μ :=
        hHazP.const_mul (test 0 * c)
      have hmean := bareMean_densityFromMeanPath_eq_fixedPoint hT initial hazard
        hinitial hinitialCompact hinitialNegative hhazard M rho m hfixed htimeT
      have hboundaryFlux : test 0 * meanPathFlux hT M rho m time =
          ∫ age, (test 0 * c) * (hazard age * density age time) ∂μ := by
        unfold meanPathFlux
        rw [← hmean]
        unfold bareMean
        dsimp [density, c, μ]
        rw [integral_const_mul]
        ring
      have hLoss :
          (∫ age,
            (test' age - c * hazard age * test age) * density age time ∂μ) =
            (∫ age, test' age * density age time ∂μ) -
              ∫ age, c * hazard age * test age * density age time ∂μ := by
        rw [← integral_sub hD hKilling]
        apply integral_congr_ae
        filter_upwards with age
        ring
      have hGenerator :
          (∫ age,
            (test' age + c * hazard age * (test 0 - test age)) *
              density age time ∂μ) =
            ((∫ age, test' age * density age time ∂μ) +
              ∫ age, (test 0 * c) * (hazard age * density age time) ∂μ) -
              ∫ age, c * hazard age * test age * density age time ∂μ := by
        have hadd := integral_add hD hBirth
        have hsub := integral_sub (hD.add hBirth) hKilling
        calc
          (∫ age,
              (test' age + c * hazard age * (test 0 - test age)) *
                density age time ∂μ) =
              ∫ age,
                (test' age * density age time +
                  (test 0 * c) * (hazard age * density age time)) -
                  c * hazard age * test age * density age time ∂μ := by
            apply integral_congr_ae
            filter_upwards with age
            ring
          _ = (∫ age,
                test' age * density age time +
                  (test 0 * c) * (hazard age * density age time) ∂μ) -
                ∫ age, c * hazard age * test age * density age time ∂μ := hsub
          _ = ((∫ age, test' age * density age time ∂μ) +
                ∫ age, (test 0 * c) * (hazard age * density age time) ∂μ) -
                ∫ age, c * hazard age * test age * density age time ∂μ := by
            rw [hadd]
      change test 0 * meanPathFlux hT M rho m time +
          (∫ age,
            (test' age - c * hazard age * test age) * density age time ∂μ) =
        ∫ age,
          (test' age + c * hazard age * (test 0 - test age)) *
            density age time ∂μ
      rw [hboundaryFlux, hLoss, hGenerator]
      ring

/-- Bare-mean closure for restart data, placed next to the weak generator
argument so the latter does not depend on the later probability-slice API. -/
theorem bareMean_densityFromMeanPath_eq_equation_for_weak {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    bareMean hazard (densityFromMeanPath hT initial hazard M rho m) t =
      extendMeanPath hT M t := by
  have hint : IntegrableOn
      (fun age => densityFromMeanPath hT initial hazard M rho m age t)
      (Set.Ici (0 : ℝ)) :=
    integrableOn_densityFromMeanPath_of_integrable hT initial hazard hinitial
      hhazard M B rho H m hrho hM hhazardBound ht.1
  have hnonneg : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ densityFromMeanPath hT initial hazard M rho m age t := by
    intro age hage
    exact characteristicDensity_nonneg initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard hinitialNonneg
      (meanPathFlux_nonneg hT m hrho hM) age t
  let f : ℝ → ℝ := fun age =>
    hazard age * densityFromMeanPath hT initial hazard M rho m age t
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Set.Ici (0 : ℝ))) :=
    hhazard.aestronglyMeasurable.restrict.mul hint.1
  have hfint : IntegrableOn f (Set.Ici (0 : ℝ)) := by
    apply Integrable.mono (μ := volume.restrict (Set.Ici (0 : ℝ)))
      (hint.const_mul H) hfmeas
    filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
    have hh0 := (hhazardBound age hage).1
    have hhH := (hhazardBound age hage).2
    have hd0 := hnonneg age hage
    dsimp [f]
    rw [abs_of_nonneg (mul_nonneg hh0 hd0),
      abs_of_nonneg (mul_nonneg hH hd0)]
    exact mul_le_mul_of_nonneg_right hhH hd0
  have hupdate :
      bareMean hazard (densityFromMeanPath hT initial hazard M rho m) t =
        meanCharacteristicUpdate hT initial hazard M rho m t := by
    by_cases ht0 : t = 0
    · subst t
      rw [bareMean,
        old_bareMean_branch_eq hT initial hazard hinitialNegative M rho m
          (le_refl 0)]
      simp [meanCharacteristicUpdate, newbornMeanContribution]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rw [bareMean, integral_Ici_eq_integral_Ioi,
        ← Set.Ioo_union_Ici_eq_Ioi htpos, setIntegral_union]
      · rw [← integral_Ioc_eq_integral_Ioo,
          newborn_bareMean_branch_eq hT initial hazard M rho m ht.1,
          old_bareMean_branch_eq hT initial hazard hinitialNegative M rho m ht.1]
        simp only [meanCharacteristicUpdate]
        ring
      · rw [Set.disjoint_left]
        intro age hage htAge
        exact not_lt_of_ge htAge hage.2
      · exact measurableSet_Ici
      · exact hfint.mono_set (fun age hage => Set.mem_Ici.mpr hage.1.le)
      · exact hfint.mono_set (fun age hage => Set.mem_Ici.mpr (ht.1.trans hage))
  rw [hupdate, extendMeanPath_apply_of_mem hT M ht]
  exact hfixed ⟨t, ht⟩

/-- Smooth compact-test weak generator identity for the closed nonlinear age
equation started from an integrable restart density. -/
theorem densityFromMeanPath_weak_generator_identity_of_integrable {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test')
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ age in Set.Ici (0 : ℝ), test age *
      densityFromMeanPath hT initial hazard M rho m age t) =
      (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
        ∫ time in (0 : ℝ)..t, ∫ age in Set.Ici (0 : ℝ),
          (test' age + meanPathFeedback hT M rho m time * hazard age *
            (test 0 - test age)) *
            densityFromMeanPath hT initial hazard M rho m age time := by
  have hboundary := densityFromMeanPath_weak_boundary_identity_of_integrable
    hT initial hazard hinitial hinitialNegative hhazard M B rho H m hrho hM
    hhazardBound test test' htest htestCompact htest'Continuous htest'Compact
    t ht.1
  calc
    (∫ age in Set.Ici (0 : ℝ), test age *
        densityFromMeanPath hT initial hazard M rho m age t) =
        (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
          ∫ time in (0 : ℝ)..t,
            (test 0 * meanPathFlux hT M rho m time +
              ∫ age in Set.Ici (0 : ℝ),
                (test' age - meanPathFeedback hT M rho m time *
                  hazard age * test age) *
                  densityFromMeanPath hT initial hazard M rho m age time) := hboundary
    _ = (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
        ∫ time in (0 : ℝ)..t, ∫ age in Set.Ici (0 : ℝ),
          (test' age + meanPathFeedback hT M rho m time * hazard age *
            (test 0 - test age)) *
            densityFromMeanPath hT initial hazard M rho m age time := by
      congr 1
      apply intervalIntegral.integral_congr
      intro time htime
      have htime' : time ∈ Set.Icc (0 : ℝ) t := by
        simpa [Set.uIcc_of_le ht.1] using htime
      have htimeT : time ∈ Set.Icc (0 : ℝ) T :=
        ⟨htime'.1, htime'.2.trans ht.2⟩
      let density := densityFromMeanPath hT initial hazard M rho m
      let c := meanPathFeedback hT M rho m time
      let μ := volume.restrict (Set.Ici (0 : ℝ))
      have hp : Integrable (fun age => density age time) μ :=
        integrableOn_densityFromMeanPath_of_integrable hT initial hazard hinitial
          hhazard M B rho H m hrho hM hhazardBound htime'.1
      have hHazP : Integrable (fun age => hazard age * density age time) μ := by
        apply hp.bdd_mul hhazard.aestronglyMeasurable
        filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
        rw [Real.norm_eq_abs, abs_of_nonneg (hhazardBound age hage).1]
        exact (hhazardBound age hage).2
      have htestContinuous : Continuous test :=
        continuous_iff_continuousAt.mpr fun age => (htest age).continuousAt
      obtain ⟨K, hK⟩ :=
        htestContinuous.bounded_above_of_compact_support htestCompact
      obtain ⟨K', hK'⟩ :=
        htest'Continuous.bounded_above_of_compact_support htest'Compact
      have hD : Integrable (fun age => test' age * density age time) μ :=
        hp.bdd_mul htest'Continuous.aestronglyMeasurable
          (ae_of_all _ fun age => hK' age)
      have hTestHaz : Integrable
          (fun age => test age * (hazard age * density age time)) μ :=
        hHazP.bdd_mul htestContinuous.aestronglyMeasurable
          (ae_of_all _ fun age => hK age)
      have hKilling : Integrable
          (fun age => c * hazard age * test age * density age time) μ := by
        have hc := hTestHaz.const_mul c
        apply hc.congr
        filter_upwards with age
        dsimp [c]
        ring
      have hBirth : Integrable
          (fun age => (test 0 * c) * (hazard age * density age time)) μ :=
        hHazP.const_mul (test 0 * c)
      have hmean := bareMean_densityFromMeanPath_eq_equation_for_weak hT
        initial hazard hinitial hinitialNonneg hinitialNegative hhazard M B rho H m
        hrho hM hhazardBound hfixed htimeT
      have hboundaryFlux : test 0 * meanPathFlux hT M rho m time =
          ∫ age, (test 0 * c) * (hazard age * density age time) ∂μ := by
        unfold meanPathFlux
        rw [← hmean]
        unfold bareMean
        dsimp [density, c, μ]
        rw [integral_const_mul]
        ring
      have hLoss :
          (∫ age,
            (test' age - c * hazard age * test age) * density age time ∂μ) =
            (∫ age, test' age * density age time ∂μ) -
              ∫ age, c * hazard age * test age * density age time ∂μ := by
        rw [← integral_sub hD hKilling]
        apply integral_congr_ae
        filter_upwards with age
        ring
      have hGenerator :
          (∫ age,
            (test' age + c * hazard age * (test 0 - test age)) *
              density age time ∂μ) =
            ((∫ age, test' age * density age time ∂μ) +
              ∫ age, (test 0 * c) * (hazard age * density age time) ∂μ) -
              ∫ age, c * hazard age * test age * density age time ∂μ := by
        have hadd := integral_add hD hBirth
        have hsub := integral_sub (hD.add hBirth) hKilling
        calc
          (∫ age,
              (test' age + c * hazard age * (test 0 - test age)) *
                density age time ∂μ) =
              ∫ age,
                (test' age * density age time +
                  (test 0 * c) * (hazard age * density age time)) -
                  c * hazard age * test age * density age time ∂μ := by
            apply integral_congr_ae
            filter_upwards with age
            ring
          _ = (∫ age,
                test' age * density age time +
                  (test 0 * c) * (hazard age * density age time) ∂μ) -
                ∫ age, c * hazard age * test age * density age time ∂μ := hsub
          _ = ((∫ age, test' age * density age time ∂μ) +
                ∫ age, (test 0 * c) * (hazard age * density age time) ∂μ) -
                ∫ age, c * hazard age * test age * density age time ∂μ := by
            rw [hadd]
      change test 0 * meanPathFlux hT M rho m time +
          (∫ age,
            (test' age - c * hazard age * test age) * density age time ∂μ) =
        ∫ age,
          (test' age + c * hazard age * (test 0 - test age)) *
            density age time ∂μ
      rw [hboundaryFlux, hLoss, hGenerator]
      ring

/-- Balance law for the reset-born mass: accumulated reset flux minus
accumulated killing of the reset-born population. -/
theorem newbornMassContribution_integral_equation {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    newbornMassContribution hT hazard M rho m t =
      (∫ birth in (0 : ℝ)..t, meanPathFlux hT M rho m birth) -
        ∫ time in (0 : ℝ)..t,
          meanPathFeedback hT M rho m time *
            newbornMeanContribution hT hazard M rho m time := by
  let loss : ℝ → ℝ → ℝ := fun birth time =>
    meanPathFlux hT M rho m birth *
      meanPathFeedback hT M rho m time * hazard (time - birth) *
        newbornSurvivalFromBirth hT hazard M rho m birth time
  have hloss : Continuous (Function.uncurry loss) := by
    exact (((((continuous_meanPathFlux hT M rho m).comp continuous_fst).mul
      ((continuous_meanPathFeedback hT M rho m).comp continuous_snd)).mul
      (hhazard.comp (continuous_snd.sub continuous_fst))).mul
      (continuous_newbornSurvivalFromBirth_uncurry hT hazard hhazard M rho m))
  have hinner : Continuous (fun birth : ℝ => ∫ time in birth..t, loss birth time) := by
    have hzeroToT : Continuous (fun birth : ℝ =>
        ∫ time in (0 : ℝ)..t, loss birth time) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hloss continuous_const
    have hzeroToBirth : Continuous (fun birth : ℝ =>
        ∫ time in (0 : ℝ)..birth, loss birth time) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hloss continuous_id
    have heq : (fun birth : ℝ => ∫ time in birth..t, loss birth time) =
        fun birth => (∫ time in (0 : ℝ)..t, loss birth time) -
          ∫ time in (0 : ℝ)..birth, loss birth time := by
      funext birth
      exact (intervalIntegral.integral_interval_sub_left
        ((hloss.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t)
        ((hloss.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 birth)).symm
    rw [heq]
    exact hzeroToT.sub hzeroToBirth
  rw [newbornMassContribution_eq_birthIntegral hT hazard M rho m t]
  calc
    (∫ birth in (0 : ℝ)..t,
        meanPathFlux hT M rho m birth *
          newbornSurvivalFromBirth hT hazard M rho m birth t) =
        ∫ birth in (0 : ℝ)..t,
          (meanPathFlux hT M rho m birth -
            ∫ time in birth..t, loss birth time) := by
      apply intervalIntegral.integral_congr
      intro birth hbirth
      change meanPathFlux hT M rho m birth *
          newbornSurvivalFromBirth hT hazard M rho m birth t =
        meanPathFlux hT M rho m birth -
          ∫ time in birth..t, loss birth time
      rw [newbornSurvivalFromBirth_integral_equation
        hT hazard hhazard M rho m birth t]
      rw [mul_sub, mul_one, ← intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro time htime
      dsimp [loss]
      ring
    _ = (∫ birth in (0 : ℝ)..t, meanPathFlux hT M rho m birth) -
        ∫ birth in (0 : ℝ)..t, ∫ time in birth..t, loss birth time := by
      rw [intervalIntegral.integral_sub
        ((continuous_meanPathFlux hT M rho m).intervalIntegrable 0 t)
        (hinner.intervalIntegrable 0 t)]
    _ = (∫ birth in (0 : ℝ)..t, meanPathFlux hT M rho m birth) -
        ∫ time in (0 : ℝ)..t, ∫ birth in (0 : ℝ)..time, loss birth time := by
      rw [continuous_triangle_integral_swap loss hloss t ht]
    _ = (∫ birth in (0 : ℝ)..t, meanPathFlux hT M rho m birth) -
        ∫ time in (0 : ℝ)..t,
          meanPathFeedback hT M rho m time *
            newbornMeanContribution hT hazard M rho m time := by
      congr 1
      apply intervalIntegral.integral_congr
      intro time htime
      change (∫ birth in (0 : ℝ)..time, loss birth time) =
        meanPathFeedback hT M rho m time *
          newbornMeanContribution hT hazard M rho m time
      rw [newbornMeanContribution_eq_birthIntegral hT hazard M rho m time,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro birth hbirth
      dsimp [loss]
      ring

/-- Exact conservation of physical mass for a self-consistent bounded
characteristic solution. -/
theorem characteristicTotalMass_eq_one {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    characteristicTotalMass hT initial hazard M rho m t = 1 := by
  have hold := oldMassContribution_integral_equation hT initial hazard hinitial
    hinitialCompact hinitialNegative hhazard M B rho H m hrho hM
    hhazardBound t ht.1
  have hnew := newbornMassContribution_integral_equation hT hazard hhazard
    M rho m t ht.1
  have hflux :
      (∫ time in (0 : ℝ)..t, meanPathFlux hT M rho m time) =
        (∫ time in (0 : ℝ)..t,
          meanPathFeedback hT M rho m time *
            oldMeanContribution hT initial hazard M rho m time) +
        ∫ time in (0 : ℝ)..t,
          meanPathFeedback hT M rho m time *
            newbornMeanContribution hT hazard M rho m time := by
    have holdInt : IntervalIntegrable (fun time =>
        meanPathFeedback hT M rho m time *
          oldMeanContribution hT initial hazard M rho m time) volume 0 t :=
      ((continuous_meanPathFeedback hT M rho m).mul
        (continuous_oldMeanContribution hT initial hazard hinitial hinitialCompact
          hhazard M rho m)).intervalIntegrable 0 t
    have hnewInt : IntervalIntegrable (fun time =>
        meanPathFeedback hT M rho m time *
          newbornMeanContribution hT hazard M rho m time) volume 0 t :=
      ((continuous_meanPathFeedback hT M rho m).mul
        (continuous_newbornMeanContribution hT hazard hhazard M rho m)).intervalIntegrable 0 t
    rw [← intervalIntegral.integral_add holdInt hnewInt]
    apply intervalIntegral.integral_congr
    intro time htime
    have htime' : time ∈ Set.Icc (0 : ℝ) t := by
      simpa [Set.uIcc_of_le ht.1] using htime
    have htimeT : time ∈ Set.Icc (0 : ℝ) T :=
      ⟨htime'.1, htime'.2.trans ht.2⟩
    have heval := congrArg
      (fun N : FiniteHorizonMeanPath T => N ⟨time, htimeT⟩) hfixed
    have hmean : extendMeanPath hT M time =
        meanCharacteristicUpdate hT initial hazard M rho m time := by
      rw [extendMeanPath_apply_of_mem hT M htimeT]
      exact heval.symm
    unfold meanPathFlux
    rw [hmean]
    unfold meanCharacteristicUpdate
    ring
  rw [characteristicTotalMass, hold, hnew, hinitialMass, hflux]
  ring

/-- Exact mass conservation for the restart-compatible integrable-data
Volterra solution. -/
theorem characteristicTotalMass_eq_one_of_integrable {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    characteristicTotalMass hT initial hazard M rho m t = 1 := by
  have hold := oldMassContribution_integral_equation_of_integrable hT
    initial hazard hinitial hinitialNegative hhazard M B rho H m hrho hM
    hhazardBound t ht.1
  have hnew := newbornMassContribution_integral_equation hT hazard hhazard
    M rho m t ht.1
  have hmeancont := continuousOn_oldMeanContribution_of_integrable hT
    initial hazard hinitial hinitialNegative hhazard M B rho H m hrho hM
    hhazardBound
  have hflux :
      (∫ time in (0 : ℝ)..t, meanPathFlux hT M rho m time) =
        (∫ time in (0 : ℝ)..t,
          meanPathFeedback hT M rho m time *
            oldMeanContribution hT initial hazard M rho m time) +
        ∫ time in (0 : ℝ)..t,
          meanPathFeedback hT M rho m time *
            newbornMeanContribution hT hazard M rho m time := by
    have huIccIci : Set.uIcc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) := by
      rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Ici_self
    have holdInt : IntervalIntegrable (fun time =>
        meanPathFeedback hT M rho m time *
          oldMeanContribution hT initial hazard M rho m time) volume 0 t :=
      (((continuous_meanPathFeedback hT M rho m).continuousOn.mul hmeancont).mono
        huIccIci).intervalIntegrable
    have hnewInt : IntervalIntegrable (fun time =>
        meanPathFeedback hT M rho m time *
          newbornMeanContribution hT hazard M rho m time) volume 0 t :=
      ((continuous_meanPathFeedback hT M rho m).mul
        (continuous_newbornMeanContribution hT hazard hhazard M rho m)).intervalIntegrable 0 t
    rw [← intervalIntegral.integral_add holdInt hnewInt]
    apply intervalIntegral.integral_congr
    intro time htime
    have htime' : time ∈ Set.Icc (0 : ℝ) t := by
      simpa [Set.uIcc_of_le ht.1] using htime
    have htimeT : time ∈ Set.Icc (0 : ℝ) T :=
      ⟨htime'.1, htime'.2.trans ht.2⟩
    have hmean : extendMeanPath hT M time =
        meanCharacteristicUpdate hT initial hazard M rho m time := by
      rw [extendMeanPath_apply_of_mem hT M htimeT]
      exact (hfixed ⟨time, htimeT⟩).symm
    unfold meanPathFlux
    rw [hmean]
    unfold meanCharacteristicUpdate
    ring
  rw [characteristicTotalMass, hold, hnew, hinitialMass, hflux]
  ring

theorem integral_densityFromMeanPath_eq_one_of_integrable {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ age in Set.Ici (0 : ℝ),
      densityFromMeanPath hT initial hazard M rho m age t) = 1 := by
  rw [integral_densityFromMeanPath_eq_characteristicTotalMass_of_integrable
    hT initial hazard hinitial hinitialNegative hhazard M B rho H m hrho hM
    hhazardBound ht.1]
  exact characteristicTotalMass_eq_one_of_integrable hT initial hazard hinitial
    hinitialNegative hinitialMass hhazard M B rho H m hrho hM hhazardBound
    hfixed ht

/-- Every slice of the restart-compatible local solution is again an
integrable probability density, so it can serve as data for the next slab. -/
theorem densityFromMeanPath_isProbabilityDensitySlice_of_integrable {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsProbabilityDensitySlice
      (densityFromMeanPath hT initial hazard M rho m) t := by
  refine ⟨integrableOn_densityFromMeanPath_of_integrable hT initial hazard
    hinitial hhazard M B rho H m hrho hM hhazardBound ht.1, ?_, ?_⟩
  · intro age hage
    exact characteristicDensity_nonneg initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard hinitialNonneg
      (meanPathFlux_nonneg hT m hrho hM) age t
  · exact integral_densityFromMeanPath_eq_one_of_integrable hT initial hazard
      hinitial hinitialNegative hinitialMass hhazard M B rho H m hrho hM
      hhazardBound hfixed ht

/-- For integrable restart data, the bare hazard mean of the characteristic
density is the scalar Volterra update. -/
theorem bareMean_densityFromMeanPath_eq_update_of_integrable {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    bareMean hazard (densityFromMeanPath hT initial hazard M rho m) t =
      meanCharacteristicUpdate hT initial hazard M rho m t := by
  have hint : IntegrableOn
      (fun age => densityFromMeanPath hT initial hazard M rho m age t)
      (Set.Ici (0 : ℝ)) :=
    integrableOn_densityFromMeanPath_of_integrable hT initial hazard hinitial
      hhazard M B rho H m hrho hM hhazardBound ht.1
  have hnonneg : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ densityFromMeanPath hT initial hazard M rho m age t := by
    intro age hage
    exact characteristicDensity_nonneg initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard hinitialNonneg
      (meanPathFlux_nonneg hT m hrho hM) age t
  let f : ℝ → ℝ := fun age =>
    hazard age * densityFromMeanPath hT initial hazard M rho m age t
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Set.Ici (0 : ℝ))) :=
    hhazard.aestronglyMeasurable.restrict.mul hint.1
  have hfint : IntegrableOn f (Set.Ici (0 : ℝ)) := by
    apply Integrable.mono (μ := volume.restrict (Set.Ici (0 : ℝ)))
      (hint.const_mul H) hfmeas
    filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
    have hh0 := (hhazardBound age hage).1
    have hhH := (hhazardBound age hage).2
    have hd0 := hnonneg age hage
    dsimp [f]
    rw [abs_of_nonneg (mul_nonneg hh0 hd0),
      abs_of_nonneg (mul_nonneg hH hd0)]
    exact mul_le_mul_of_nonneg_right hhH hd0
  by_cases ht0 : t = 0
  · subst t
    rw [bareMean,
      old_bareMean_branch_eq hT initial hazard hinitialNegative M rho m (le_refl 0)]
    simp [meanCharacteristicUpdate, newbornMeanContribution]
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    rw [bareMean, integral_Ici_eq_integral_Ioi,
      ← Set.Ioo_union_Ici_eq_Ioi htpos, setIntegral_union]
    · rw [← integral_Ioc_eq_integral_Ioo,
        newborn_bareMean_branch_eq hT initial hazard M rho m ht.1,
        old_bareMean_branch_eq hT initial hazard hinitialNegative M rho m ht.1]
      simp only [meanCharacteristicUpdate]
      ring
    · rw [Set.disjoint_left]
      intro age hage htAge
      exact (not_lt_of_ge htAge hage.2)
    · exact measurableSet_Ici
    · exact hfint.mono_set (fun age hage => Set.mem_Ici.mpr hage.1.le)
    · exact hfint.mono_set (fun age hage => Set.mem_Ici.mpr (ht.1.trans hage))

theorem bareMean_densityFromMeanPath_eq_equation_of_integrable {T : ℝ}
    (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    bareMean hazard (densityFromMeanPath hT initial hazard M rho m) t =
      extendMeanPath hT M t := by
  rw [bareMean_densityFromMeanPath_eq_update_of_integrable hT initial hazard
    hinitial hinitialNonneg hinitialNegative hhazard M B rho H m
    hrho hM hhazardBound ht]
  rw [extendMeanPath_apply_of_mem hT M ht]
  exact hfixed ⟨t, ht⟩

/-- The self-consistent characteristic density has unit physical mass at
every time of its construction interval. -/
theorem integral_densityFromMeanPath_eq_one {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ age in Set.Ici (0 : ℝ),
      densityFromMeanPath hT initial hazard M rho m age t) = 1 := by
  rw [integral_densityFromMeanPath_eq_characteristicTotalMass hT initial hazard
    hinitial hinitialCompact hinitialNegative hhazard M rho m ht.1]
  exact characteristicTotalMass_eq_one hT initial hazard hinitial hinitialCompact
    hinitialNegative hinitialMass hhazard M B rho H m hrho hM hhazardBound
    hfixed ht

/-- A self-consistent characteristic slice is a genuine probability density,
not merely a formal unit-mass expression. -/
theorem densityFromMeanPath_isProbabilityDensitySlice {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsProbabilityDensitySlice
      (densityFromMeanPath hT initial hazard M rho m) t := by
  refine ⟨integrableOn_densityFromMeanPath hT initial hazard hinitial
    hinitialCompact hhazard M rho m ht.1, ?_, ?_⟩
  · intro age hage
    exact characteristicDensity_nonneg initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard hinitialNonneg
      (meanPathFlux_nonneg hT m hrho hM) age t
  · exact integral_densityFromMeanPath_eq_one hT initial hazard hinitial
      hinitialCompact hinitialNegative hinitialMass hhazard M B rho H m hrho
      hM hhazardBound hfixed ht

/-- Compact-test identity along a characteristic issued from the initial
line.  This is the pointwise building block of the weak generator formula. -/
theorem old_ray_test_integral_equation {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest'Continuous : Continuous test')
    (x t : ℝ) (hx : 0 ≤ x) :
    test (x + t) * densityFromMeanPath hT initial hazard M rho m (x + t) t =
      test x * initial x +
        ∫ s in (0 : ℝ)..t,
          (test' (x + s) - meanPathFeedback hT M rho m s *
            hazard (x + s) * test (x + s)) *
            densityFromMeanPath hT initial hazard M rho m (x + s) s := by
  let density := densityFromMeanPath hT initial hazard M rho m
  let integrand : ℝ → ℝ := fun s =>
    (test' (x + s) - meanPathFeedback hT M rho m s *
      hazard (x + s) * test (x + s)) * density (x + s) s
  have hdensity : ∀ s, HasDerivAt (fun u => density (x + u) u)
      (-meanPathFeedback hT M rho m s * hazard (x + s) *
        density (x + s) s) s := by
    intro s
    exact characteristicDensity_old_ray_hasDerivAt initial
      (meanPathFlux hT M rho m) (meanPathFeedback hT M rho m) hazard
      x s hx (continuous_meanPathFeedback hT M rho m) hhazard
  have hprod : ∀ s, HasDerivAt
      (fun u => test (x + u) * density (x + u) u) (integrand s) s := by
    intro s
    have htcomp : HasDerivAt (fun u => test (x + u)) (test' (x + s)) s := by
      have hadd : HasDerivAt (fun u : ℝ => x + u) 1 s := by
        simpa using (hasDerivAt_const s x).add (hasDerivAt_id s)
      simpa [Function.comp_def] using (htest (x + s)).comp s hadd
    convert htcomp.mul (hdensity s) using 1
    dsimp [integrand]
    ring
  have hintCont : Continuous integrand := by
    have htestContinuous : Continuous test :=
      continuous_iff_continuousAt.mpr fun a => (htest a).continuousAt
    have hdensityContinuous : Continuous (fun s => density (x + s) s) :=
      continuous_iff_continuousAt.mpr fun s => (hdensity s).continuousAt
    exact ((htest'Continuous.comp (continuous_const.add continuous_id)).sub
      ((((continuous_meanPathFeedback hT M rho m).mul
        (hhazard.comp (continuous_const.add continuous_id))).mul
          (htestContinuous.comp (continuous_const.add continuous_id))))).mul
      hdensityContinuous
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hprod s) (hintCont.intervalIntegrable 0 t)
  have hinitialRay : density x 0 = initial x := by
    exact characteristicDensity_initial initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard x hx
  dsimp [density] at hinitialRay
  dsimp [integrand, density] at hfund ⊢
  rw [show x + 0 = x by ring, hinitialRay] at hfund
  linarith

/-- Compact-test identity along a characteristic issued from the renewal
boundary. -/
theorem newborn_ray_test_integral_equation {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest'Continuous : Continuous test')
    (birth age : ℝ) (hbirth : 0 < birth) :
    test age * densityFromMeanPath hT initial hazard M rho m age (birth + age) =
      test 0 * meanPathFlux hT M rho m birth +
        ∫ s in (0 : ℝ)..age,
          (test' s - meanPathFeedback hT M rho m (birth + s) *
            hazard s * test s) *
            densityFromMeanPath hT initial hazard M rho m s (birth + s) := by
  let density := densityFromMeanPath hT initial hazard M rho m
  let integrand : ℝ → ℝ := fun s =>
    (test' s - meanPathFeedback hT M rho m (birth + s) *
      hazard s * test s) * density s (birth + s)
  have hdensity : ∀ s, HasDerivAt (fun u => density u (birth + u))
      (-meanPathFeedback hT M rho m (birth + s) * hazard s *
        density s (birth + s)) s := by
    intro s
    exact characteristicDensity_newborn_ray_hasDerivAt initial
      (meanPathFlux hT M rho m) (meanPathFeedback hT M rho m) hazard
      birth s hbirth (continuous_meanPathFeedback hT M rho m) hhazard
  have hprod : ∀ s, HasDerivAt
      (fun u => test u * density u (birth + u)) (integrand s) s := by
    intro s
    convert (htest s).mul (hdensity s) using 1
    dsimp [integrand]
    ring
  have hintCont : Continuous integrand := by
    have htestContinuous : Continuous test :=
      continuous_iff_continuousAt.mpr fun a => (htest a).continuousAt
    have hdensityContinuous : Continuous (fun s => density s (birth + s)) :=
      continuous_iff_continuousAt.mpr fun s => (hdensity s).continuousAt
    exact (htest'Continuous.sub
      (((((continuous_meanPathFeedback hT M rho m).comp
        (continuous_const.add continuous_id)).mul hhazard).mul
          htestContinuous))).mul hdensityContinuous
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hprod s) (hintCont.intervalIntegrable 0 age)
  have hboundary : density 0 birth = meanPathFlux hT M rho m birth := by
    exact characteristicDensity_boundary initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard birth hbirth
  dsimp [density] at hboundary
  dsimp [integrand, density] at hfund ⊢
  rw [add_zero, hboundary] at hfund
  linarith

/-- Every bounded-hazard nonlinear mild solution produced by the
characteristic fixed point is a probability density at each physical time. -/
theorem finiteHorizonNonlinearMildSolution_isProbabilityDensitySlice
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard) (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
      hinitialCompact hhazard B rho m density)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsProbabilityDensitySlice density t := by
  obtain ⟨M, hM, hfixed, rfl, _⟩ := hsolution
  exact densityFromMeanPath_isProbabilityDensitySlice hT initial hazard hinitial
    hinitialCompact hinitialNonneg hinitialNegative hinitialMass hhazard M B rho H
    m hrho hM hhazardBound hfixed ht

/-- Smooth compact-test weak generator identity for any finite-horizon
nonlinear mild solution.  This is the weak age-PDE formulation at the
solution-predicate level, with the renewal boundary encoded by reset to age
zero. -/
theorem finiteHorizonNonlinearMildSolution_weak_generator_identity
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (B rho H : ℝ) (m : ℕ)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
      hinitialCompact hhazard B rho m density)
    (test test' : ℝ → ℝ) (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test')
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ age in Set.Ici (0 : ℝ), test age * density age t) =
      (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
        ∫ time in (0 : ℝ)..t, ∫ age in Set.Ici (0 : ℝ),
          (test' age + feedback hazard density rho m time * hazard age *
            (test 0 - test age)) * density age time := by
  obtain ⟨M, _, hfixed, rfl, hmean⟩ := hsolution
  have hweak := densityFromMeanPath_weak_generator_identity hT initial hazard
    hinitial hinitialCompact hinitialNegative hhazard M rho H m hhazardBound
    hfixed test test' htest htestCompact htest'Continuous htest'Compact ht
  convert hweak using 1
  congr 1
  apply intervalIntegral.integral_congr
  intro time htime
  have htime' : time ∈ Set.Icc (0 : ℝ) T := by
    rw [Set.uIcc_of_le ht.1] at htime
    exact ⟨htime.1, htime.2.trans ht.2⟩
  have hfeedback :
      feedback hazard (densityFromMeanPath hT initial hazard M rho m) rho m time =
        meanPathFeedback hT M rho m time := by
    unfold feedback meanPathFeedback
    rw [hmean time htime']
  apply integral_congr_ae
  filter_upwards with age
  rw [hfeedback]

end

end Renewal.AgePDE
