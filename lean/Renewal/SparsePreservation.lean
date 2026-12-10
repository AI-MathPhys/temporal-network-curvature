import Mathlib

/-!
# Sparse preservation from a uniform local defect

This module isolates the deterministic estimate in the sparse-preservation
argument and transports it through convergence in measure (convergence in
probability on a probability space).
-/

open Filter Set Topology
open MeasureTheory
open scoped ENNReal

namespace Renewal.SparsePreservation

noncomputable def uniformPathError
    {Ω : Type*} (path : ℕ → Ω → ℝ → ℝ) (target : ℝ → ℝ) (T : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun t => |path n ω t - target t|) '' Icc 0 T)

theorem le_uniformPathError
    {Ω : Type*} (path : ℕ → Ω → ℝ → ℝ) (target : ℝ → ℝ) (T : ℝ)
    (n : ℕ) (ω : Ω)
    (hbounded : BddAbove ((fun t => |path n ω t - target t|) '' Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |path n ω t - target t| ≤ uniformPathError path target T n ω := by
  apply le_csSup hbounded
  exact ⟨t, ht, rfl⟩

theorem uniformPathError_nonneg
    {Ω : Type*} (path : ℕ → Ω → ℝ → ℝ) (target : ℝ → ℝ) (T : ℝ)
    (n : ℕ) (ω : Ω) (hT : 0 ≤ T)
    (hbounded : BddAbove ((fun t => |path n ω t - target t|) '' Icc 0 T)) :
    0 ≤ uniformPathError path target T n ω := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  exact (abs_nonneg (path n ω 0 - target 0)).trans
    (le_uniformPathError path target T n ω hbounded hzero)

/-- The manuscript's deterministic integral estimate.  A uniform multiplier
error controls the integrated-intensity error by the cumulative target hazard.
-/
theorem integrated_intensity_error_bound
    (hazard multiplier : ℝ → ℝ) (T t error : ℝ)
    (hT : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) T) (herror : 0 ≤ error)
    (hhazard : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ hazard s)
    (hhazardInt : ∀ u ∈ Icc (0 : ℝ) T,
      IntervalIntegrable hazard volume 0 u)
    (hrealizedInt : IntervalIntegrable (fun s => hazard s * multiplier s) volume 0 t)
    (hmultiplier : ∀ s ∈ Icc (0 : ℝ) t, |multiplier s - 1| ≤ error) :
    |(∫ s in 0..t, hazard s * multiplier s) - (∫ s in 0..t, hazard s)| ≤
      error * ∫ s in 0..T, hazard s := by
  have htargetInt := hhazardInt t ht
  rw [← intervalIntegral.integral_sub hrealizedInt htargetInt,
    ← Real.norm_eq_abs]
  calc
    ‖∫ s in 0..t, hazard s * multiplier s - hazard s‖
        ≤ ∫ s in 0..t, error * hazard s := by
          apply intervalIntegral.norm_integral_le_of_norm_le ht.1
          · filter_upwards with s hs
            have hst : s ∈ Icc (0 : ℝ) t := ⟨hs.1.le, hs.2⟩
            have hsT : s ∈ Icc (0 : ℝ) T := ⟨hst.1, hst.2.trans ht.2⟩
            rw [show hazard s * multiplier s - hazard s =
                hazard s * (multiplier s - 1) by ring,
              norm_mul, Real.norm_eq_abs, abs_of_nonneg (hhazard s hsT)]
            rw [mul_comm error]
            exact mul_le_mul_of_nonneg_left (hmultiplier s hst) (hhazard s hsT)
          · exact htargetInt.const_mul error
    _ = error * ∫ s in 0..t, hazard s := by
          rw [intervalIntegral.integral_const_mul]
    _ ≤ error * ∫ s in 0..T, hazard s := by
          apply mul_le_mul_of_nonneg_left _ herror
          exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              simpa using hhazard s ⟨hs.1.le, hs.2⟩)
            (hhazardInt T ⟨hT, le_rfl⟩)

/-- Convergence in measure is preserved by a pointwise absolute-value
domination with a fixed positive constant. -/
theorem tendstoInMeasure_zero_of_abs_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : ℕ → Ω → ℝ) (C : ℝ) (hC : 0 < C)
    (hfg : ∀ n ω, |g n ω| ≤ C * |f n ω|)
    (hf : TendstoInMeasure μ f atTop (fun _ => 0)) :
    TendstoInMeasure μ g atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  have hεC : 0 < ε / C := div_pos hε hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hf (ε / C) hεC) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hω
  simp only [sub_zero, Real.norm_eq_abs] at hω ⊢
  have := hfg n ω
  apply (div_le_iff₀ hC).2
  simpa [mul_comm] using hω.trans this

/-- A vanishing deterministic remainder may be added to the fixed multiple
in the domination lemma. -/
theorem tendstoInMeasure_zero_of_abs_le_add
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : ℕ → Ω → ℝ) (remainder : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hrem : Tendsto remainder atTop (𝓝 0))
    (hfg : ∀ n ω, |g n ω| ≤ C * |f n ω| + remainder n)
    (hf : TendstoInMeasure μ f atTop (fun _ => 0)) :
    TendstoInMeasure μ g atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  have hthreshold : 0 < ε / (2 * C) := div_pos hε (mul_pos two_pos hC)
  have hevent : ∀ᶠ n in atTop, remainder n < ε / 2 := by
    exact (tendsto_order.1 hrem).2 _ (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hf (ε / (2 * C)) hthreshold) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hevent] with n hn
  apply measure_mono
  intro ω hω
  simp only [sub_zero, Real.norm_eq_abs] at hω ⊢
  change ε ≤ |g n ω| at hω
  have hdom := hfg n ω
  apply (div_le_iff₀ (mul_pos two_pos hC)).2
  have hhalf : ε / 2 < C * |f n ω| := by linarith
  calc
    ε ≤ 2 * (C * |f n ω|) := by linarith
    _ = |f n ω| * (2 * C) := by ring

/-- The uniform integrated-intensity defect converges in probability whenever
it is bounded by the integrated target hazard times the uniform multiplier
defect.  The variable `integratedError` can be instantiated by the supremum
over `0 ≤ t ≤ T`; keeping it explicit avoids any measurability assumption on
an uncountable supremum. -/
theorem uniform_integrated_intensity_convergence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (multiplierError integratedError : ℕ → Ω → ℝ) (hazardIntegral : ℝ)
    (hH : 0 < hazardIntegral)
    (hbound : ∀ n ω,
      |integratedError n ω| ≤ hazardIntegral * |multiplierError n ω|)
    (hlocal : TendstoInMeasure μ multiplierError atTop (fun _ => 0)) :
    TendstoInMeasure μ integratedError atTop (fun _ => 0) :=
  tendstoInMeasure_zero_of_abs_le μ multiplierError integratedError
    hazardIntegral hH hbound hlocal

/-- On nonnegative integrated intensities, `x ↦ exp (-x)` is one-Lipschitz. -/
theorem abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have hdiff : ∀ z ∈ Ici (0 : ℝ), DifferentiableAt ℝ (fun w : ℝ => Real.exp (-w)) z := by
    intro z _
    fun_prop
  have hderiv : ∀ z ∈ Ici (0 : ℝ),
      ‖deriv (fun w : ℝ => Real.exp (-w)) z‖ ≤ (1 : ℝ) := by
    intro z hz
    have hz0 : 0 ≤ z := hz
    have hd : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-z)) z := by
      simpa using (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
    rw [hd.deriv]
    simp only [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr hz0)
  simpa [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv
      (convex_Ici (0 : ℝ)) hy hx)

/-- Uniform convergence in probability of nonnegative integrated intensities
implies uniform convergence in probability of their conditional survival
functionals.  Both random variables represent the corresponding suprema on a
fixed compact time interval. -/
theorem uniform_conditional_survival_convergence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (integratedError survivalError : ℕ → Ω → ℝ)
    (hbound : ∀ n ω, |survivalError n ω| ≤ |integratedError n ω|)
    (hint : TendstoInMeasure μ integratedError atTop (fun _ => 0)) :
    TendstoInMeasure μ survivalError atTop (fun _ => 0) :=
  tendstoInMeasure_zero_of_abs_le μ integratedError survivalError 1 zero_lt_one
    (by simpa using hbound) hint

/-- The uniform-integrability upgrade used for averaged survival: convergence
in probability of the uniform error implies convergence of its `L¹` norm.
For a nonnegative error this norm is its expected uniform error. -/
theorem uniform_integrability_upgrades_to_L1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (error : ℕ → Ω → ℝ)
    (hmeas : ∀ n, AEStronglyMeasurable (error n) μ)
    (hmem : ∀ n, MemLp (error n) 1 μ)
    (hui : UnifIntegrable error 1 μ)
    (hprob : TendstoInMeasure μ error atTop (fun _ => 0)) :
    Tendsto (fun n => (eLpNorm (error n) 1 μ).toReal) atTop (𝓝 0) := by
  have hzero : MemLp (fun _ : Ω => (0 : ℝ)) 1 μ := by
    exact MemLp.zero'
  have hLp : Tendsto (fun n => eLpNorm (error n - fun _ => 0) 1 μ)
      atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendstoInMeasure (p := (1 : ℝ≥0∞)) le_rfl ENNReal.one_ne_top
      hmeas hzero hui hprob
  have hsub (n : ℕ) : error n - (fun _ : Ω => (0 : ℝ)) = error n := by
    funext ω
    simp
  have hLp' : Tendsto (fun n => eLpNorm (error n) 1 μ) atTop (𝓝 0) := by
    simpa only [hsub] using hLp
  rw [ENNReal.tendsto_toReal_zero_iff (fun n => (hmem n).eLpNorm_ne_top)]
  exact hLp'

noncomputable def targetIntegratedIntensity (hazard : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in 0..t, hazard s

noncomputable def realizedIntegratedIntensity
    {Ω : Type*} (hazard : ℝ → ℝ) (multiplier : ℕ → Ω → ℝ → ℝ)
    (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  ∫ s in 0..t, hazard s * multiplier n ω s

noncomputable def uniformMultiplierError
    {Ω : Type*} (multiplier : ℕ → Ω → ℝ → ℝ) (T : ℝ) : ℕ → Ω → ℝ :=
  uniformPathError multiplier (fun _ => 1) T

noncomputable def uniformIntegratedError
    {Ω : Type*} (hazard : ℝ → ℝ) (multiplier : ℕ → Ω → ℝ → ℝ) (T : ℝ) :
    ℕ → Ω → ℝ :=
  uniformPathError (realizedIntegratedIntensity hazard multiplier)
    (targetIntegratedIntensity hazard) T

noncomputable def uniformSurvivalError
    {Ω : Type*} (hazard : ℝ → ℝ) (multiplier : ℕ → Ω → ℝ → ℝ) (T : ℝ) :
    ℕ → Ω → ℝ :=
  uniformPathError
    (fun n ω t => Real.exp (-realizedIntegratedIntensity hazard multiplier n ω t))
    (fun t => Real.exp (-targetIntegratedIntensity hazard t)) T

/-- Sparse preservation stated with the actual compact-time suprema from the
manuscript.  The first conclusion is uniform integrated-intensity convergence
in probability, the second is uniform conditional-survival convergence in
probability, and the third is the uniform-integrability upgrade to `L¹`.
-/
theorem sparse_preservation_from_local_self_averaging
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hazard : ℝ → ℝ) (multiplier : ℕ → Ω → ℝ → ℝ) (T : ℝ)
    (hT : 0 ≤ T)
    (hhazard : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ hazard s)
    (hhazardInt : ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable hazard volume 0 t)
    (hmultiplier0 : ∀ n ω s, s ∈ Icc (0 : ℝ) T → 0 ≤ multiplier n ω s)
    (hrealizedInt : ∀ n ω t, t ∈ Icc (0 : ℝ) T →
      IntervalIntegrable (fun s => hazard s * multiplier n ω s) volume 0 t)
    (hMultiplierBound : ∀ n ω,
      BddAbove ((fun t => |multiplier n ω t - 1|) '' Icc 0 T))
    (hLocal : TendstoInMeasure μ (uniformMultiplierError multiplier T)
      atTop (fun _ => 0))
    (hSurvivalMeas : ∀ n,
      AEStronglyMeasurable (uniformSurvivalError hazard multiplier T n) μ)
    (hSurvivalMem : ∀ n,
      MemLp (uniformSurvivalError hazard multiplier T n) 1 μ)
    (hSurvivalUI : UnifIntegrable (uniformSurvivalError hazard multiplier T) 1 μ) :
    TendstoInMeasure μ (uniformIntegratedError hazard multiplier T)
        atTop (fun _ => 0) ∧
      TendstoInMeasure μ (uniformSurvivalError hazard multiplier T)
        atTop (fun _ => 0) ∧
      Tendsto (fun n =>
        (eLpNorm (uniformSurvivalError hazard multiplier T n) 1 μ).toReal)
        atTop (𝓝 0) := by
  let H := targetIntegratedIntensity hazard T
  have hH : 0 ≤ H := by
    exact intervalIntegral.integral_nonneg hT hhazard
  have hU0 (n : ℕ) (ω : Ω) : 0 ≤ uniformMultiplierError multiplier T n ω := by
    exact uniformPathError_nonneg multiplier (fun _ => 1) T n ω hT
      (hMultiplierBound n ω)
  have hIntPoint (n : ℕ) (ω : Ω) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      |realizedIntegratedIntensity hazard multiplier n ω t -
          targetIntegratedIntensity hazard t| ≤
        uniformMultiplierError multiplier T n ω * H := by
    exact integrated_intensity_error_bound hazard (multiplier n ω) T t
      (uniformMultiplierError multiplier T n ω) hT ht (hU0 n ω) hhazard
      hhazardInt (hrealizedInt n ω t ht)
      (fun s hs => le_uniformPathError multiplier (fun _ => 1) T n ω
        (hMultiplierBound n ω) ⟨hs.1, hs.2.trans ht.2⟩)
  have hIntBound (n : ℕ) (ω : Ω) :
      BddAbove ((fun t =>
        |realizedIntegratedIntensity hazard multiplier n ω t -
          targetIntegratedIntensity hazard t|) '' Icc 0 T) := by
    refine ⟨uniformMultiplierError multiplier T n ω * H, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact hIntPoint n ω t ht
  have hIntDom (n : ℕ) (ω : Ω) :
      uniformIntegratedError hazard multiplier T n ω ≤
        uniformMultiplierError multiplier T n ω * H := by
    unfold uniformIntegratedError uniformPathError
    apply csSup_le
    · exact ⟨|realizedIntegratedIntensity hazard multiplier n ω 0 -
          targetIntegratedIntensity hazard 0|, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
    · rintro y ⟨t, ht, rfl⟩
      exact hIntPoint n ω t ht
  have hInt0 (n : ℕ) (ω : Ω) :
      0 ≤ uniformIntegratedError hazard multiplier T n ω := by
    exact uniformPathError_nonneg _ _ T n ω hT (hIntBound n ω)
  have hIntConv : TendstoInMeasure μ (uniformIntegratedError hazard multiplier T)
      atTop (fun _ => 0) := by
    apply tendstoInMeasure_zero_of_abs_le μ
      (uniformMultiplierError multiplier T)
      (uniformIntegratedError hazard multiplier T) (H + 1) (by linarith)
    · intro n ω
      rw [abs_of_nonneg (hInt0 n ω), abs_of_nonneg (hU0 n ω)]
      calc
        uniformIntegratedError hazard multiplier T n ω
            ≤ uniformMultiplierError multiplier T n ω * H := hIntDom n ω
        _ ≤ (H + 1) * uniformMultiplierError multiplier T n ω := by
              nlinarith [hU0 n ω]
    · exact hLocal
  have hTarget0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      0 ≤ targetIntegratedIntensity hazard t :=
    intervalIntegral.integral_nonneg ht.1
      (fun s hs => hhazard s ⟨hs.1, hs.2.trans ht.2⟩)
  have hRealized0 (n : ℕ) (ω : Ω) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      0 ≤ realizedIntegratedIntensity hazard multiplier n ω t :=
    intervalIntegral.integral_nonneg ht.1 (fun s hs =>
      mul_nonneg (hhazard s ⟨hs.1, hs.2.trans ht.2⟩)
        (hmultiplier0 n ω s ⟨hs.1, hs.2.trans ht.2⟩))
  have hSurvPoint (n : ℕ) (ω : Ω) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      |Real.exp (-realizedIntegratedIntensity hazard multiplier n ω t) -
          Real.exp (-targetIntegratedIntensity hazard t)| ≤
        uniformIntegratedError hazard multiplier T n ω := by
    exact (abs_exp_neg_sub_exp_neg_le (hRealized0 n ω t ht) (hTarget0 t ht)).trans
      (le_uniformPathError (realizedIntegratedIntensity hazard multiplier)
        (targetIntegratedIntensity hazard) T n ω (hIntBound n ω) ht)
  have hSurvBound (n : ℕ) (ω : Ω) :
      BddAbove ((fun t =>
        |Real.exp (-realizedIntegratedIntensity hazard multiplier n ω t) -
          Real.exp (-targetIntegratedIntensity hazard t)|) '' Icc 0 T) := by
    refine ⟨uniformIntegratedError hazard multiplier T n ω, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact hSurvPoint n ω t ht
  have hSurvDom (n : ℕ) (ω : Ω) :
      uniformSurvivalError hazard multiplier T n ω ≤
        uniformIntegratedError hazard multiplier T n ω := by
    unfold uniformSurvivalError uniformPathError
    apply csSup_le
    · exact ⟨|Real.exp (-realizedIntegratedIntensity hazard multiplier n ω 0) -
          Real.exp (-targetIntegratedIntensity hazard 0)|,
        ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
    · rintro y ⟨t, ht, rfl⟩
      exact hSurvPoint n ω t ht
  have hSurv0 (n : ℕ) (ω : Ω) :
      0 ≤ uniformSurvivalError hazard multiplier T n ω :=
    uniformPathError_nonneg _ _ T n ω hT (hSurvBound n ω)
  have hSurvConv : TendstoInMeasure μ (uniformSurvivalError hazard multiplier T)
      atTop (fun _ => 0) := by
    apply tendstoInMeasure_zero_of_abs_le μ
      (uniformIntegratedError hazard multiplier T)
      (uniformSurvivalError hazard multiplier T) 1 zero_lt_one
    · intro n ω
      rw [abs_of_nonneg (hSurv0 n ω), abs_of_nonneg (hInt0 n ω), one_mul]
      exact hSurvDom n ω
    · exact hIntConv
  exact ⟨hIntConv, hSurvConv,
    uniform_integrability_upgrades_to_L1 μ
      (uniformSurvivalError hazard multiplier T) hSurvivalMeas hSurvivalMem
      hSurvivalUI hSurvConv⟩

end Renewal.SparsePreservation
