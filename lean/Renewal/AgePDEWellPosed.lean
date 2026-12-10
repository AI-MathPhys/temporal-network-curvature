import Renewal.AgePDE

/-! # Bounded-hazard estimates for nonlinear age well-posedness

This module develops the quantitative estimates used by the finite-horizon
characteristic fixed-point construction.  The natural distance between two
age densities at a fixed time is their `L¹` distance on the nonnegative age
half-line.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Renewal.AgePDE

noncomputable section

/-- Integrable age slices on the nonnegative half-line, modulo almost-everywhere
equality. -/
abbrev AgeL1 := MeasureTheory.Lp ℝ (1 : ENNReal)
  (volume.restrict (Set.Ici (0 : ℝ)))

/-- Continuous finite-horizon paths with values in the complete age `L¹`
space.  Compactness of the time interval supplies the uniform norm. -/
abbrev FiniteHorizonDensityPath (T : ℝ) :=
  C(Set.Icc (0 : ℝ) T, AgeL1)

noncomputable instance finiteHorizonDensityPathComplete (T : ℝ) :
    CompleteSpace (FiniteHorizonDensityPath T) := inferInstance

/-- `L¹` distance between two time slices of age densities. -/
noncomputable def ageL1Distance
    (density₁ density₂ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Set.Ici (0 : ℝ), |density₁ a t - density₂ a t| ∂volume

theorem ageL1Distance_nonneg
    (density₁ density₂ : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ ageL1Distance density₁ density₂ t := by
  unfold ageL1Distance
  exact integral_nonneg_of_ae (ae_of_all _ fun _ ↦ abs_nonneg _)

theorem ageL1Distance_self
    (density : ℝ → ℝ → ℝ) (t : ℝ) :
    ageL1Distance density density t = 0 := by
  simp [ageL1Distance]

theorem ageL1Distance_comm
    (density₁ density₂ : ℝ → ℝ → ℝ) (t : ℝ) :
    ageL1Distance density₁ density₂ t =
      ageL1Distance density₂ density₁ t := by
  unfold ageL1Distance
  congr 1
  funext a
  rw [abs_sub_comm]

theorem ageL1Distance_triangle
    (density₁ density₂ density₃ : ℝ → ℝ → ℝ) (t : ℝ)
    (h₁₂ : Integrable (fun a ↦ |density₁ a t - density₂ a t|)
      (volume.restrict (Set.Ici (0 : ℝ))))
    (h₂₃ : Integrable (fun a ↦ |density₂ a t - density₃ a t|)
      (volume.restrict (Set.Ici (0 : ℝ))))
    (h₁₃ : Integrable (fun a ↦ |density₁ a t - density₃ a t|)
      (volume.restrict (Set.Ici (0 : ℝ)))) :
    ageL1Distance density₁ density₃ t ≤
      ageL1Distance density₁ density₂ t + ageL1Distance density₂ density₃ t := by
  unfold ageL1Distance
  rw [← integral_add h₁₂ h₂₃]
  apply integral_mono_ae
  · exact h₁₃
  · exact h₁₂.add h₂₃
  · exact ae_of_all _ fun a ↦ by
      calc
        |density₁ a t - density₃ a t| =
            |(density₁ a t - density₂ a t) +
              (density₂ a t - density₃ a t)| := by ring_nf
        _ ≤ |density₁ a t - density₂ a t| +
              |density₂ a t - density₃ a t| := abs_add_le _ _

private theorem integrable_hazard_mul_slice
    (hazard : ℝ → ℝ) (density : ℝ → ℝ → ℝ) (H t : ℝ)
    (hhazardMeasurable : Measurable hazard)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ), |hazard a| ≤ H)
    (hdensity : Integrable (fun a ↦ density a t)
      (volume.restrict (Set.Ici (0 : ℝ)))) :
    Integrable (fun a ↦ hazard a * density a t)
      (volume.restrict (Set.Ici (0 : ℝ))) := by
  apply hdensity.bdd_mul
  · exact hhazardMeasurable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
    simpa [Real.norm_eq_abs] using hhazardBound a ha

/-- A bounded hazard makes the bare-mean functional Lipschitz in `L¹`. -/
theorem abs_bareMean_sub_bareMean_le
    (hazard : ℝ → ℝ) (density₁ density₂ : ℝ → ℝ → ℝ)
    (H t : ℝ)
    (hhazardMeasurable : Measurable hazard)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ), |hazard a| ≤ H)
    (h₁ : Integrable (fun a ↦ density₁ a t)
      (volume.restrict (Set.Ici (0 : ℝ))))
    (h₂ : Integrable (fun a ↦ density₂ a t)
      (volume.restrict (Set.Ici (0 : ℝ)))) :
    |bareMean hazard density₁ t - bareMean hazard density₂ t| ≤
      H * ageL1Distance density₁ density₂ t := by
  have hh₁ := integrable_hazard_mul_slice hazard density₁ H t
    hhazardMeasurable hhazardBound h₁
  have hh₂ := integrable_hazard_mul_slice hazard density₂ H t
    hhazardMeasurable hhazardBound h₂
  have hdiff : Integrable (fun a ↦ |density₁ a t - density₂ a t|)
      (volume.restrict (Set.Ici (0 : ℝ))) := (h₁.sub h₂).abs
  rw [bareMean, bareMean, ← integral_sub hh₁ hh₂]
  rw [show (fun a ↦ hazard a * density₁ a t - hazard a * density₂ a t) =
      fun a ↦ hazard a * (density₁ a t - density₂ a t) by
    funext a
    ring]
  calc
    |∫ a in Set.Ici (0 : ℝ),
        hazard a * (density₁ a t - density₂ a t) ∂volume| ≤
        ∫ a in Set.Ici (0 : ℝ),
          |hazard a * (density₁ a t - density₂ a t)| ∂volume :=
      abs_integral_le_integral_abs
    _ ≤ ∫ a in Set.Ici (0 : ℝ),
          H * |density₁ a t - density₂ a t| ∂volume := by
      apply integral_mono_ae
      · simpa [mul_sub] using (hh₁.sub hh₂).abs
      · exact hdiff.const_mul H
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hhazardBound a ha) (abs_nonneg _)
    _ = H * ageL1Distance density₁ density₂ t := by
      rw [integral_const_mul]
      rfl

/-- Power maps are Lipschitz on a nonnegative bounded interval. -/
theorem abs_pow_sub_pow_le_on_Icc
    (x y B : ℝ) (n : ℕ)
    (hx : x ∈ Set.Icc (0 : ℝ) B) (hy : y ∈ Set.Icc (0 : ℝ) B) :
    |x ^ n - y ^ n| ≤ |x - y| * n * B ^ (n - 1) := by
  calc
    |x ^ n - y ^ n| ≤ |x - y| * n * max |x| |y| ^ (n - 1) :=
      abs_pow_sub_pow_le x y n
    _ ≤ |x - y| * n * B ^ (n - 1) := by
      have hxB : |x| ≤ B := by simpa [abs_of_nonneg hx.1] using hx.2
      have hyB : |y| ≤ B := by simpa [abs_of_nonneg hy.1] using hy.2
      gcongr
      exact max_le hxB hyB

/-- Quantitative Lipschitz estimate for the polynomial feedback closure. -/
theorem abs_feedbackValue_sub_feedbackValue_le
    (M₁ M₂ rho B : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM₁ : M₁ ∈ Set.Icc (0 : ℝ) B)
    (hM₂ : M₂ ∈ Set.Icc (0 : ℝ) B) :
    |(M₁ / rho) ^ (m - 1) - (M₂ / rho) ^ (m - 1)| ≤
      ((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho * |M₁ - M₂| := by
  have hB : 0 ≤ B := hM₁.1.trans hM₁.2
  have hBrho : 0 ≤ B / rho := div_nonneg hB hrho.le
  have hx : M₁ / rho ∈ Set.Icc (0 : ℝ) (B / rho) :=
    ⟨div_nonneg hM₁.1 hrho.le, div_le_div_of_nonneg_right hM₁.2 hrho.le⟩
  have hy : M₂ / rho ∈ Set.Icc (0 : ℝ) (B / rho) :=
    ⟨div_nonneg hM₂.1 hrho.le, div_le_div_of_nonneg_right hM₂.2 hrho.le⟩
  have hpow := abs_pow_sub_pow_le_on_Icc (M₁ / rho) (M₂ / rho)
    (B / rho) (m - 1) hx hy
  have hdiv : M₁ / rho - M₂ / rho = (M₁ - M₂) / rho := by ring
  rw [hdiv, abs_div, abs_of_pos hrho] at hpow
  calc
    |(M₁ / rho) ^ (m - 1) - (M₂ / rho) ^ (m - 1)| ≤
        (|M₁ - M₂| / rho) * (m - 1 : ℕ) *
          (B / rho) ^ (m - 1 - 1) := hpow
    _ = ((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho *
          |M₁ - M₂| := by
      have hn : m - 1 - 1 = m - 2 := by omega
      rw [hn]
      ring

/-- A nonnegative, normalized, integrable time slice. -/
def IsProbabilityDensitySlice
    (density : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  Integrable (fun a ↦ density a t) (volume.restrict (Set.Ici (0 : ℝ))) ∧
  (∀ a ∈ Set.Ici (0 : ℝ), 0 ≤ density a t) ∧
  (∫ a in Set.Ici (0 : ℝ), density a t ∂volume) = 1

/-- Under a nonnegative hazard bound, every probability-density slice has
bare mean in `[0,H]`. -/
theorem bareMean_mem_Icc
    (hazard : ℝ → ℝ) (density : ℝ → ℝ → ℝ) (H t : ℝ)
    (hhazardMeasurable : Measurable hazard)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hdensity : IsProbabilityDensitySlice density t) :
    bareMean hazard density t ∈ Set.Icc (0 : ℝ) H := by
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hprod := integrable_hazard_mul_slice hazard density H t
    hhazardMeasurable (fun a ha ↦ by
      rw [abs_of_nonneg (hhazardBound a ha).1]
      exact (hhazardBound a ha).2) hdensity.1
  constructor
  · unfold bareMean
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
    exact mul_nonneg (hhazardBound a ha).1 (hdensity.2.1 a ha)
  · unfold bareMean
    calc
      (∫ a in Set.Ici (0 : ℝ), hazard a * density a t ∂volume) ≤
          ∫ a in Set.Ici (0 : ℝ), H * density a t ∂volume := by
        apply integral_mono_ae hprod (hdensity.1.const_mul H)
        filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
        exact mul_le_mul_of_nonneg_right (hhazardBound a ha).2
          (hdensity.2.1 a ha)
      _ = H := by rw [integral_const_mul, hdensity.2.2, mul_one]

/-- The nonlinear feedback is Lipschitz in the age-slice `L¹` distance on
the invariant probability-density region. -/
theorem abs_feedback_sub_feedback_le
    (hazard : ℝ → ℝ) (density₁ density₂ : ℝ → ℝ → ℝ)
    (rho H t : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardMeasurable : Measurable hazard)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (h₁ : IsProbabilityDensitySlice density₁ t)
    (h₂ : IsProbabilityDensitySlice density₂ t) :
    |feedback hazard density₁ rho m t - feedback hazard density₂ rho m t| ≤
      (((m - 1 : ℕ) : ℝ) * (H / rho) ^ (m - 2) / rho * H) *
        ageL1Distance density₁ density₂ t := by
  have hmean₁ := bareMean_mem_Icc hazard density₁ H t
    hhazardMeasurable hhazardBound h₁
  have hmean₂ := bareMean_mem_Icc hazard density₂ H t
    hhazardMeasurable hhazardBound h₂
  have hpower := abs_feedbackValue_sub_feedbackValue_le
    (bareMean hazard density₁ t) (bareMean hazard density₂ t)
    rho H m hrho hmean₁ hmean₂
  have hmeanDiff := abs_bareMean_sub_bareMean_le hazard density₁ density₂ H t
    hhazardMeasurable (fun a ha ↦ by
      rw [abs_of_nonneg (hhazardBound a ha).1]
      exact (hhazardBound a ha).2) h₁.1 h₂.1
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hcoef : 0 ≤ ((m - 1 : ℕ) : ℝ) * (H / rho) ^ (m - 2) / rho := by
    positivity
  unfold feedback
  calc
    |(bareMean hazard density₁ t / rho) ^ (m - 1) -
        (bareMean hazard density₂ t / rho) ^ (m - 1)| ≤
        ((m - 1 : ℕ) : ℝ) * (H / rho) ^ (m - 2) / rho *
          |bareMean hazard density₁ t - bareMean hazard density₂ t| := hpower
    _ ≤ ((m - 1 : ℕ) : ℝ) * (H / rho) ^ (m - 2) / rho *
          (H * ageL1Distance density₁ density₂ t) := by
      exact mul_le_mul_of_nonneg_left hmeanDiff hcoef
    _ = (((m - 1 : ℕ) : ℝ) * (H / rho) ^ (m - 2) / rho * H) *
          ageL1Distance density₁ density₂ t := by ring

theorem renewalFlux_eq_bareMean_pow
    (hazard : ℝ → ℝ) (density : ℝ → ℝ → ℝ)
    (rho : ℝ) (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    renewalFlux hazard density rho m t =
      (bareMean hazard density t) ^ m / rho ^ (m - 1) := by
  unfold renewalFlux feedback
  have hpow : bareMean hazard density t ^ m =
      bareMean hazard density t ^ (m - 1) * bareMean hazard density t := by
    nth_rewrite 1 [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
  rw [div_pow, hpow]
  ring

/-- The self-consistent renewal flux is Lipschitz in `L¹` on probability
density slices. -/
theorem abs_renewalFlux_sub_renewalFlux_le
    (hazard : ℝ → ℝ) (density₁ density₂ : ℝ → ℝ → ℝ)
    (rho H t : ℝ) (m : ℕ) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardMeasurable : Measurable hazard)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (h₁ : IsProbabilityDensitySlice density₁ t)
    (h₂ : IsProbabilityDensitySlice density₂ t) :
    |renewalFlux hazard density₁ rho m t -
        renewalFlux hazard density₂ rho m t| ≤
      ((m : ℝ) * H ^ (m - 1) / rho ^ (m - 1) * H) *
        ageL1Distance density₁ density₂ t := by
  have hmean₁ := bareMean_mem_Icc hazard density₁ H t
    hhazardMeasurable hhazardBound h₁
  have hmean₂ := bareMean_mem_Icc hazard density₂ H t
    hhazardMeasurable hhazardBound h₂
  have hpow := abs_pow_sub_pow_le_on_Icc
    (bareMean hazard density₁ t) (bareMean hazard density₂ t) H m hmean₁ hmean₂
  have hmeanDiff := abs_bareMean_sub_bareMean_le hazard density₁ density₂ H t
    hhazardMeasurable (fun a ha ↦ by
      rw [abs_of_nonneg (hhazardBound a ha).1]
      exact (hhazardBound a ha).2) h₁.1 h₂.1
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hdenom : 0 ≤ rho ^ (m - 1) := pow_nonneg hrho.le _
  rw [renewalFlux_eq_bareMean_pow hazard density₁ rho m hm,
    renewalFlux_eq_bareMean_pow hazard density₂ rho m hm,
    ← sub_div, abs_div, abs_pow, abs_of_pos hrho]
  calc
    |bareMean hazard density₁ t ^ m - bareMean hazard density₂ t ^ m| /
          rho ^ (m - 1) ≤
        (|bareMean hazard density₁ t - bareMean hazard density₂ t| *
          (m : ℝ) * H ^ (m - 1)) / rho ^ (m - 1) := by
      exact div_le_div_of_nonneg_right hpow hdenom
    _ ≤ ((H * ageL1Distance density₁ density₂ t) *
          (m : ℝ) * H ^ (m - 1)) / rho ^ (m - 1) := by
      apply div_le_div_of_nonneg_right _ hdenom
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmeanDiff (Nat.cast_nonneg m))
        (pow_nonneg hH _)
    _ = ((m : ℝ) * H ^ (m - 1) / rho ^ (m - 1) * H) *
          ageL1Distance density₁ density₂ t := by ring

/-! ## Scalar Volterra reduction

The characteristic update only sees a candidate density through its bare-mean
path.  We therefore carry out the fixed-point construction on continuous
scalar paths.  This also makes the construction independent of representatives
of `L¹` equivalence classes.
-/

/-- Continuous candidate paths for the bare mean hazard on `[0,T]`. -/
abbrev FiniteHorizonMeanPath (T : ℝ) := C(Set.Icc (0 : ℝ) T, ℝ)

noncomputable instance finiteHorizonMeanPathComplete (T : ℝ) :
    CompleteSpace (FiniteHorizonMeanPath T) := inferInstance

/-- Extend a finite-horizon path to the real line by projection onto its time
interval.  Only values on the interval enter the Volterra equation. -/
noncomputable def extendMeanPath {T : ℝ} (hT : 0 ≤ T)
    (M : FiniteHorizonMeanPath T) (t : ℝ) : ℝ :=
  M (Set.projIcc 0 T hT t)

theorem continuous_extendMeanPath {T : ℝ} (hT : 0 ≤ T)
    (M : FiniteHorizonMeanPath T) : Continuous (extendMeanPath hT M) := by
  exact M.continuous.comp continuous_projIcc

@[simp] theorem extendMeanPath_apply_of_mem {T : ℝ} (hT : 0 ≤ T)
    (M : FiniteHorizonMeanPath T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    extendMeanPath hT M t = M ⟨t, ht⟩ := by
  simp [extendMeanPath, Set.projIcc_of_mem hT ht]

/-- Feedback multiplier expressed directly in terms of a candidate mean path. -/
noncomputable def meanPathFeedback {T : ℝ} (hT : 0 ≤ T)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (extendMeanPath hT M t / rho) ^ (m - 1)

/-- Renewal flux expressed directly in terms of a candidate mean path. -/
noncomputable def meanPathFlux {T : ℝ} (hT : 0 ≤ T)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  meanPathFeedback hT M rho m t * extendMeanPath hT M t

theorem continuous_meanPathFeedback {T : ℝ} (hT : 0 ≤ T)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) :
    Continuous (meanPathFeedback hT M rho m) := by
  unfold meanPathFeedback
  exact ((continuous_extendMeanPath hT M).div_const rho).pow _

theorem continuous_meanPathFlux {T : ℝ} (hT : 0 ≤ T)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) :
    Continuous (meanPathFlux hT M rho m) := by
  unfold meanPathFlux
  exact (continuous_meanPathFeedback hT M rho m).mul
    (continuous_extendMeanPath hT M)

/-- Old-data contribution to the bare mean at time `t`, written after the
translation `a = x+t`. -/
noncomputable def oldMeanContribution {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, hazard (x + t) * initial x *
    Real.exp (-(∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (x + s)))

/-- Reset-born contribution to the bare mean at time `t`. -/
noncomputable def newbornMeanContribution {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..t, hazard a * meanPathFlux hT M rho m (t - a) *
    Real.exp (-(∫ s in (0 : ℝ)..a,
      meanPathFeedback hT M rho m (t - a + s) * hazard s))

/-- The scalar Volterra update obtained by taking the bare mean of the two
characteristic branches. -/
noncomputable def meanCharacteristicUpdate {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  oldMeanContribution hT initial hazard M rho m t +
    newbornMeanContribution hT hazard M rho m t

theorem continuous_oldKillingKernel {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2,
      meanPathFeedback hT M rho m s * hazard (p.1 + s)) := by
  have hintegrand : Continuous (Function.uncurry
      (fun x s ↦ meanPathFeedback hT M rho m s * hazard (x + s))) := by
    exact ((continuous_meanPathFeedback hT M rho m).comp continuous_snd).mul
      (hhazard.comp (continuous_fst.add continuous_snd))
  simpa only using
    (intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) hintegrand)

theorem continuous_oldMeanContribution {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) :
    Continuous (oldMeanContribution hT initial hazard M rho m) := by
  let f : ℝ → ℝ → ℝ := fun t x ↦ hazard (x + t) * initial x *
    Real.exp (-(∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (x + s)))
  have hf : Continuous f.uncurry := by
    change Continuous (fun p : ℝ × ℝ ↦ hazard (p.2 + p.1) * initial p.2 *
      Real.exp (-(∫ s in (0 : ℝ)..p.1,
        meanPathFeedback hT M rho m s * hazard (p.2 + s))))
    have hk := continuous_oldKillingKernel hT hazard hhazard M rho m
    exact ((hhazard.comp (continuous_snd.add continuous_fst)).mul
      (hinitial.comp continuous_snd)).mul
      (Real.continuous_exp.comp (hk.comp continuous_swap).neg)
  have hsupp : ∀ t x, x ∉ tsupport initial → f t x = 0 := by
    intro t x hx
    have hzero : initial x = 0 := by
      by_contra hne
      exact hx (subset_closure (Function.mem_support.mpr hne))
    simp [f, hzero]
  have hcont : ContinuousOn (fun t ↦ ∫ x, f t x) Set.univ :=
    continuousOn_integral_of_compact_support (s := Set.univ)
      hinitialCompact hf.continuousOn (fun t x _ hx ↦ hsupp t x hx)
  simpa [oldMeanContribution, f, continuousOn_univ] using hcont

theorem continuous_newbornMeanContribution {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) :
    Continuous (newbornMeanContribution hT hazard M rho m) := by
  unfold newbornMeanContribution
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · change Continuous (fun p : ℝ × ℝ ↦ hazard p.2 *
      meanPathFlux hT M rho m (p.1 - p.2) *
      Real.exp (-(∫ s in (0 : ℝ)..p.2,
        meanPathFeedback hT M rho m (p.1 - p.2 + s) * hazard s)))
    have hinner : Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2,
        meanPathFeedback hT M rho m (p.1 - p.2 + s) * hazard s) := by
      have hintegrand : Continuous (Function.uncurry
          (fun birth : ℝ ↦ fun s ↦
            meanPathFeedback hT M rho m (birth + s) * hazard s)) := by
        exact ((continuous_meanPathFeedback hT M rho m).comp
          (continuous_fst.add continuous_snd)).mul
          (hhazard.comp continuous_snd)
      have hbase : Continuous (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.2,
          meanPathFeedback hT M rho m (q.1 + s) * hazard s) := by
        simpa only using
          (intervalIntegral.continuous_parametric_primitive_of_continuous
            (μ := volume) hintegrand)
      exact hbase.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd)
    exact ((hhazard.comp continuous_snd).mul
      ((continuous_meanPathFlux hT M rho m).comp
        (continuous_fst.sub continuous_snd))).mul
      (Real.continuous_exp.comp hinner.neg)
  · exact continuous_id

theorem continuous_meanCharacteristicUpdate {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) :
    Continuous (meanCharacteristicUpdate hT initial hazard M rho m) := by
  exact (continuous_oldMeanContribution hT initial hazard hinitial hinitialCompact
    hhazard M rho m).add
    (continuous_newbornMeanContribution hT hazard hhazard M rho m)

/-- Pointwise nonnegativity and an upper bound for a candidate mean path. -/
def IsBoundedNonnegativeMeanPath {T : ℝ}
    (M : FiniteHorizonMeanPath T) (B : ℝ) : Prop :=
  ∀ t, 0 ≤ M t ∧ M t ≤ B

theorem extendMeanPath_mem_Icc {T : ℝ} (hT : 0 ≤ T)
    {M : FiniteHorizonMeanPath T} {B : ℝ}
    (hM : IsBoundedNonnegativeMeanPath M B) (t : ℝ) :
    extendMeanPath hT M t ∈ Set.Icc (0 : ℝ) B := by
  exact hM (Set.projIcc 0 T hT t)

theorem abs_extendMeanPath_sub_le_dist {T : ℝ} (hT : 0 ≤ T)
    (M N : FiniteHorizonMeanPath T) (t : ℝ) :
    |extendMeanPath hT M t - extendMeanPath hT N t| ≤ dist M N := by
  simpa [extendMeanPath, Real.dist_eq] using
    (ContinuousMap.dist_apply_le_dist (f := M) (g := N)
      (Set.projIcc 0 T hT t))

theorem meanPathFeedback_nonneg {T : ℝ} (hT : 0 ≤ T)
    {M : FiniteHorizonMeanPath T} {B rho : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B) (t : ℝ) :
    0 ≤ meanPathFeedback hT M rho m t := by
  unfold meanPathFeedback
  exact pow_nonneg (div_nonneg (extendMeanPath_mem_Icc hT hM t).1 hrho.le) _

theorem meanPathFeedback_le {T : ℝ} (hT : 0 ≤ T)
    {M : FiniteHorizonMeanPath T} {B rho : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B) (t : ℝ) :
    meanPathFeedback hT M rho m t ≤ (B / rho) ^ (m - 1) := by
  unfold meanPathFeedback
  exact pow_le_pow_left₀
    (div_nonneg (extendMeanPath_mem_Icc hT hM t).1 hrho.le)
    (div_le_div_of_nonneg_right (extendMeanPath_mem_Icc hT hM t).2 hrho.le) _

theorem abs_meanPathFeedback_sub_le_dist {T : ℝ} (hT : 0 ≤ T)
    {M N : FiniteHorizonMeanPath T} {B rho : ℝ} (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hN : IsBoundedNonnegativeMeanPath N B) (t : ℝ) :
    |meanPathFeedback hT M rho m t - meanPathFeedback hT N rho m t| ≤
      (((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho) * dist M N := by
  have hpower := abs_feedbackValue_sub_feedbackValue_le
    (extendMeanPath hT M t) (extendMeanPath hT N t) rho B m hrho
    (extendMeanPath_mem_Icc hT hM t) (extendMeanPath_mem_Icc hT hN t)
  have hcoef : 0 ≤ ((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho := by
    have hB : 0 ≤ B := (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
    positivity
  unfold meanPathFeedback
  exact hpower.trans (mul_le_mul_of_nonneg_left
    (abs_extendMeanPath_sub_le_dist hT M N t) hcoef)

theorem meanPathFlux_eq_pow {T : ℝ} (hT : 0 ≤ T)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    meanPathFlux hT M rho m t =
      (extendMeanPath hT M t) ^ m / rho ^ (m - 1) := by
  unfold meanPathFlux meanPathFeedback
  have hpow : extendMeanPath hT M t ^ m =
      extendMeanPath hT M t ^ (m - 1) * extendMeanPath hT M t := by
    nth_rewrite 1 [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
  rw [div_pow, hpow]
  ring

theorem meanPathFlux_nonneg {T : ℝ} (hT : 0 ≤ T)
    {M : FiniteHorizonMeanPath T} {B rho : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B) (t : ℝ) :
    0 ≤ meanPathFlux hT M rho m t := by
  unfold meanPathFlux
  exact mul_nonneg (meanPathFeedback_nonneg hT m hrho hM t)
    (extendMeanPath_mem_Icc hT hM t).1

theorem meanPathFlux_le {T : ℝ} (hT : 0 ≤ T)
    {M : FiniteHorizonMeanPath T} {B rho : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hm : 1 ≤ m)
    (hM : IsBoundedNonnegativeMeanPath M B) (t : ℝ) :
    meanPathFlux hT M rho m t ≤ B ^ m / rho ^ (m - 1) := by
  rw [meanPathFlux_eq_pow hT M rho m hm]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hrho.le _)
  exact pow_le_pow_left₀ (extendMeanPath_mem_Icc hT hM t).1
    (extendMeanPath_mem_Icc hT hM t).2 m

theorem abs_meanPathFlux_sub_le_dist {T : ℝ} (hT : 0 ≤ T)
    {M N : FiniteHorizonMeanPath T} {B rho : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hm : 1 ≤ m)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hN : IsBoundedNonnegativeMeanPath N B) (t : ℝ) :
    |meanPathFlux hT M rho m t - meanPathFlux hT N rho m t| ≤
      ((m : ℝ) * B ^ (m - 1) / rho ^ (m - 1)) * dist M N := by
  have hpower := abs_pow_sub_pow_le_on_Icc
    (extendMeanPath hT M t) (extendMeanPath hT N t) B m
    (extendMeanPath_mem_Icc hT hM t) (extendMeanPath_mem_Icc hT hN t)
  rw [meanPathFlux_eq_pow hT M rho m hm,
    meanPathFlux_eq_pow hT N rho m hm, ← sub_div, abs_div,
    abs_pow, abs_of_pos hrho]
  have hdenom : 0 ≤ rho ^ (m - 1) := pow_nonneg hrho.le _
  calc
    |extendMeanPath hT M t ^ m - extendMeanPath hT N t ^ m| /
        rho ^ (m - 1) ≤
      (|extendMeanPath hT M t - extendMeanPath hT N t| *
        (m : ℝ) * B ^ (m - 1)) / rho ^ (m - 1) :=
          div_le_div_of_nonneg_right hpower hdenom
    _ ≤ (dist M N * (m : ℝ) * B ^ (m - 1)) / rho ^ (m - 1) := by
      apply div_le_div_of_nonneg_right _ hdenom
      have hB : 0 ≤ B := (hM (Set.projIcc 0 T hT t)).1.trans
        (hM (Set.projIcc 0 T hT t)).2
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (abs_extendMeanPath_sub_le_dist hT M N t) (Nat.cast_nonneg m))
        (pow_nonneg hB _)
    _ = ((m : ℝ) * B ^ (m - 1) / rho ^ (m - 1)) * dist M N := by ring

/-- On the nonnegative half-line, `x ↦ exp (-x)` is one-Lipschitz. -/
theorem abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have hexpOrder : Real.exp (-y) ≤ Real.exp (-x) := by
    exact Real.exp_le_exp.mpr (neg_le_neg hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr hexpOrder), abs_of_nonpos (sub_nonpos.mpr hxy)]
  rw [show -(x - y) = y - x by ring]
  have hone : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hgap : 1 - Real.exp (-(y - x)) ≤ y - x := by
    have h := Real.add_one_le_exp (-(y - x))
    linarith
  calc
    Real.exp (-x) - Real.exp (-y) =
        Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      rw [show -y = -x + -(y - x) by ring, Real.exp_add]
      ring
    _ ≤ 1 * (1 - Real.exp (-(y - x))) := by
      apply mul_le_mul_of_nonneg_right hone
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    _ ≤ y - x := by simpa using hgap

/-- Killing exponent on a characteristic emanating from the initial line,
parameterized by its initial age. -/
noncomputable def oldMeanPathKilling {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, meanPathFeedback hT M rho m s * hazard (x + s)

/-- Killing exponent on a characteristic born at the reset boundary. -/
noncomputable def newbornMeanPathKilling {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (birth age : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..age,
    meanPathFeedback hT M rho m (birth + s) * hazard s

theorem oldMeanPathKilling_nonneg {T : ℝ} (hT : 0 ≤ T)
    {hazard : ℝ → ℝ} {M : FiniteHorizonMeanPath T} {B rho : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazard : ∀ a ∈ Set.Ici (0 : ℝ), 0 ≤ hazard a)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oldMeanPathKilling hT hazard M rho m x t := by
  unfold oldMeanPathKilling
  apply intervalIntegral.integral_nonneg ht
  intro s hs
  exact mul_nonneg (meanPathFeedback_nonneg hT m hrho hM s)
    (hhazard (x + s) (Set.mem_Ici.mpr (add_nonneg hx hs.1)))

theorem newbornMeanPathKilling_nonneg {T : ℝ} (hT : 0 ≤ T)
    {hazard : ℝ → ℝ} {M : FiniteHorizonMeanPath T} {B rho : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazard : ∀ a ∈ Set.Ici (0 : ℝ), 0 ≤ hazard a)
    {birth age : ℝ} (hage : 0 ≤ age) :
    0 ≤ newbornMeanPathKilling hT hazard M rho m birth age := by
  unfold newbornMeanPathKilling
  apply intervalIntegral.integral_nonneg hage
  intro s hs
  exact mul_nonneg (meanPathFeedback_nonneg hT m hrho hM (birth + s))
    (hhazard s (Set.mem_Ici.mpr hs.1))

/-- The old-data contribution remains continuous for merely integrable
initial densities on physical nonnegative times.  This dominated-convergence
version is the key estimate needed to restart the nonlinear construction
from a later age slice, whose zero-extension generally has a jump at age
zero and therefore is not globally continuous. -/
theorem continuousOn_oldMeanContribution_of_integrable {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H) :
    ContinuousOn (oldMeanContribution hT initial hazard M rho m)
      (Set.Ici (0 : ℝ)) := by
  let F : ℝ → ℝ → ℝ := fun t x =>
    hazard (x + t) * initial x *
      Real.exp (-oldMeanPathKilling hT hazard M rho m x t)
  let bound : ℝ → ℝ := fun x => H * |initial x|
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hboundInt : Integrable bound := hinitial.abs.const_mul H
  have hFcontinuous (x : ℝ) : Continuous (fun t => F t x) := by
    dsimp [F]
    exact ((hhazard.comp (continuous_const.add continuous_id)).mul
      continuous_const).mul
      (Real.continuous_exp.comp
        ((continuous_oldKillingKernel hT hazard hhazard M rho m).comp
          (continuous_const.prodMk continuous_id)).neg)
  intro t ht
  change Tendsto (fun s => ∫ x, F s x) (𝓝[Set.Ici (0 : ℝ)] t)
    (𝓝 (∫ x, F t x))
  apply tendsto_integral_filter_of_dominated_convergence bound
  · filter_upwards with s
    have hk : Measurable (fun x =>
        oldMeanPathKilling hT hazard M rho m x s) := by
      exact (continuous_oldKillingKernel hT hazard hhazard M rho m).measurable.comp
        (measurable_id.prodMk measurable_const)
    have hh : AEStronglyMeasurable (fun x => hazard (x + s)) :=
      (hhazard.measurable.comp
        (measurable_id.add measurable_const)).aestronglyMeasurable
    have he : AEStronglyMeasurable (fun x =>
        Real.exp (-oldMeanPathKilling hT hazard M rho m x s)) :=
      (Real.continuous_exp.measurable.comp hk.neg).aestronglyMeasurable
    exact (hh.mul hinitial.aestronglyMeasurable).mul he
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with x
    by_cases hx : x < 0
    · simp [F, hinitialNegative x hx, bound]
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hxs0 : 0 ≤ x + s := add_nonneg hx0 hs
      have hk0 : 0 ≤ oldMeanPathKilling hT hazard M rho m x s :=
        oldMeanPathKilling_nonneg hT m hrho hM
          (fun a ha => (hhazardBound a ha).1) hx0 hs
      have hexp : Real.exp (-oldMeanPathKilling hT hazard M rho m x s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
      have hh0 := (hhazardBound (x + s) (Set.mem_Ici.mpr hxs0)).1
      have hhH := (hhazardBound (x + s) (Set.mem_Ici.mpr hxs0)).2
      dsimp [F, bound]
      rw [abs_mul, abs_mul, abs_of_nonneg hh0,
        abs_of_pos (Real.exp_pos _)]
      calc
        hazard (x + s) * |initial x| *
            Real.exp (-oldMeanPathKilling hT hazard M rho m x s) ≤
          H * |initial x| *
            Real.exp (-oldMeanPathKilling hT hazard M rho m x s) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hhH (abs_nonneg _))
                (Real.exp_pos _).le
        _ ≤ H * |initial x| * 1 :=
          mul_le_mul_of_nonneg_left hexp
            (mul_nonneg hH (abs_nonneg _))
        _ = H * |initial x| := by ring
  · exact hboundInt
  · filter_upwards with x
    exact (hFcontinuous x).continuousAt.mono_left inf_le_left

theorem abs_oldMeanPathKilling_sub_le {T : ℝ} (hT : 0 ≤ T)
    {hazard : ℝ → ℝ} (hhazardContinuous : Continuous hazard)
    {M N : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hN : IsBoundedNonnegativeMeanPath N B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ), |hazard a| ≤ H)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    |oldMeanPathKilling hT hazard M rho m x t -
        oldMeanPathKilling hT hazard N rho m x t| ≤
      t * ((((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho) *
        H * dist M N) := by
  let fM : ℝ → ℝ := fun s ↦ meanPathFeedback hT M rho m s * hazard (x + s)
  let fN : ℝ → ℝ := fun s ↦ meanPathFeedback hT N rho m s * hazard (x + s)
  have hfM : Continuous fM := (continuous_meanPathFeedback hT M rho m).mul
    (hhazardContinuous.comp (continuous_const.add continuous_id))
  have hfN : Continuous fN := (continuous_meanPathFeedback hT N rho m).mul
    (hhazardContinuous.comp (continuous_const.add continuous_id))
  have hB : 0 ≤ B := (hM (Set.projIcc 0 T hT 0)).1.trans
    (hM (Set.projIcc 0 T hT 0)).2
  have hcoefdist : 0 ≤
      (((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho) * dist M N := by
    positivity
  rw [oldMeanPathKilling, oldMeanPathKilling,
    ← intervalIntegral.integral_sub (hfM.intervalIntegrable 0 t)
      (hfN.intervalIntegrable 0 t)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s ↦ fM s - fN s)
    (C := (((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho) * H * dist M N)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs]
      dsimp [fM, fN]
      rw [← sub_mul]
      rw [abs_mul]
      calc
        |meanPathFeedback hT M rho m s - meanPathFeedback hT N rho m s| *
            |hazard (x + s)| ≤
          ((((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho) * dist M N) * H :=
            mul_le_mul (abs_meanPathFeedback_sub_le_dist hT m hrho hM hN s)
              (hhazardBound (x + s) (Set.mem_Ici.mpr (by
                rw [Set.uIoc_of_le ht] at hs
                exact add_nonneg hx hs.1.le))) (abs_nonneg _) hcoefdist
        _ = (((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho) * H *
            dist M N := by ring)
  simpa [fM, fN, Real.norm_eq_abs, abs_of_nonneg ht, mul_assoc, mul_left_comm,
    mul_comm] using hnorm

theorem abs_newbornMeanPathKilling_sub_le {T : ℝ} (hT : 0 ≤ T)
    {hazard : ℝ → ℝ} (hhazardContinuous : Continuous hazard)
    {M N : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hN : IsBoundedNonnegativeMeanPath N B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ), |hazard a| ≤ H)
    {birth age : ℝ} (hage : 0 ≤ age) :
    |newbornMeanPathKilling hT hazard M rho m birth age -
        newbornMeanPathKilling hT hazard N rho m birth age| ≤
      age * ((((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho) *
        H * dist M N) := by
  let fM : ℝ → ℝ := fun s ↦
    meanPathFeedback hT M rho m (birth + s) * hazard s
  let fN : ℝ → ℝ := fun s ↦
    meanPathFeedback hT N rho m (birth + s) * hazard s
  have hfM : Continuous fM :=
    ((continuous_meanPathFeedback hT M rho m).comp
      (continuous_const.add continuous_id)).mul hhazardContinuous
  have hfN : Continuous fN :=
    ((continuous_meanPathFeedback hT N rho m).comp
      (continuous_const.add continuous_id)).mul hhazardContinuous
  have hB : 0 ≤ B := (hM (Set.projIcc 0 T hT 0)).1.trans
    (hM (Set.projIcc 0 T hT 0)).2
  have hcoefdist : 0 ≤
      (((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho) * dist M N := by
    positivity
  rw [newbornMeanPathKilling, newbornMeanPathKilling,
    ← intervalIntegral.integral_sub (hfM.intervalIntegrable 0 age)
      (hfN.intervalIntegrable 0 age)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s ↦ fM s - fN s)
    (C := (((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho) * H * dist M N)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs]
      dsimp [fM, fN]
      rw [← sub_mul, abs_mul]
      calc
        |meanPathFeedback hT M rho m (birth + s) -
            meanPathFeedback hT N rho m (birth + s)| * |hazard s| ≤
          ((((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho) * dist M N) * H :=
            mul_le_mul
              (abs_meanPathFeedback_sub_le_dist hT m hrho hM hN (birth + s))
              (hhazardBound s (Set.mem_Ici.mpr (by
                rw [Set.uIoc_of_le hage] at hs
                exact hs.1.le))) (abs_nonneg _) hcoefdist
        _ = (((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho) * H *
            dist M N := by ring)
  simpa [fM, fN, Real.norm_eq_abs, abs_of_nonneg hage, mul_assoc, mul_left_comm,
    mul_comm] using hnorm

/-- Lipschitz coefficient of the polynomial feedback on `[0,B]`. -/
noncomputable def feedbackLipschitzCoefficient
    (B rho : ℝ) (m : ℕ) : ℝ :=
  ((m - 1 : ℕ) : ℝ) * (B / rho) ^ (m - 2) / rho

/-- Lipschitz coefficient of the renewal flux on `[0,B]`. -/
noncomputable def fluxLipschitzCoefficient
    (B rho : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * B ^ (m - 1) / rho ^ (m - 1)

/-- Uniform upper bound for the renewal flux on `[0,B]`. -/
noncomputable def maxRenewalFlux (B rho : ℝ) (m : ℕ) : ℝ :=
  B ^ m / rho ^ (m - 1)

/-- The continuous self-map on mean-hazard paths induced by the characteristic
formula. -/
noncomputable def finiteHorizonMeanUpdate {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (rho : ℝ) (m : ℕ) :
    FiniteHorizonMeanPath T → FiniteHorizonMeanPath T := fun M ↦
  ⟨fun t ↦ meanCharacteristicUpdate hT initial hazard M rho m t.1,
    (continuous_meanCharacteristicUpdate hT initial hazard hinitial
      hinitialCompact hhazard M rho m).comp continuous_subtype_val⟩

@[simp] theorem finiteHorizonMeanUpdate_apply {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (rho : ℝ) (m : ℕ) (M : FiniteHorizonMeanPath T) (t : Set.Icc (0 : ℝ) T) :
    finiteHorizonMeanUpdate hT initial hazard hinitial hinitialCompact hhazard
      rho m M t = meanCharacteristicUpdate hT initial hazard M rho m t.1 := rfl

/-- Scalar fixed-point semantics for the nonlinear characteristic equation. -/
def IsMeanCharacteristicFixedPoint {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (rho : ℝ) (m : ℕ) (M : FiniteHorizonMeanPath T) : Prop :=
  finiteHorizonMeanUpdate hT initial hazard hinitial hinitialCompact hhazard
    rho m M = M

theorem abs_oldMeanContribution_sub_le {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ}
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    {M N : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hN : IsBoundedNonnegativeMeanPath N B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |oldMeanContribution hT initial hazard M rho m t -
        oldMeanContribution hT initial hazard N rho m t| ≤
      H * t * feedbackLipschitzCoefficient B rho m * H * dist M N := by
  let kM : ℝ → ℝ := fun x ↦ oldMeanPathKilling hT hazard M rho m x t
  let kN : ℝ → ℝ := fun x ↦ oldMeanPathKilling hT hazard N rho m x t
  let fM : ℝ → ℝ := fun x ↦ hazard (x + t) * initial x * Real.exp (-kM x)
  let fN : ℝ → ℝ := fun x ↦ hazard (x + t) * initial x * Real.exp (-kN x)
  have hkM : Continuous kM := by
    exact (continuous_oldKillingKernel hT hazard hhazardContinuous M rho m).comp
      (continuous_id.prodMk continuous_const)
  have hkN : Continuous kN := by
    exact (continuous_oldKillingKernel hT hazard hhazardContinuous N rho m).comp
      (continuous_id.prodMk continuous_const)
  have hfM : Continuous fM :=
    ((hhazardContinuous.comp (continuous_id.add continuous_const)).mul hinitial).mul
      (Real.continuous_exp.comp hkM.neg)
  have hfN : Continuous fN :=
    ((hhazardContinuous.comp (continuous_id.add continuous_const)).mul hinitial).mul
      (Real.continuous_exp.comp hkN.neg)
  have hcfM : HasCompactSupport fM := by
    apply hinitialCompact.mono
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro hzero
    exact hx (by simp [fM, hzero])
  have hcfN : HasCompactSupport fN := by
    apply hinitialCompact.mono
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro hzero
    exact hx (by simp [fN, hzero])
  have hfMint : Integrable fM := hfM.integrable_of_hasCompactSupport hcfM
  have hfNint : Integrable fN := hfN.integrable_of_hasCompactSupport hcfN
  have hinitialInt : Integrable initial :=
    hinitial.integrable_of_hasCompactSupport hinitialCompact
  rw [oldMeanContribution, oldMeanContribution]
  change |(∫ x : ℝ, fM x) - ∫ x : ℝ, fN x| ≤ _
  rw [← integral_sub hfMint hfNint]
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ x : ℝ, fM x - fN x‖ ≤
        ∫ x : ℝ, (H * t * feedbackLipschitzCoefficient B rho m * H *
          dist M N) * initial x := by
      apply norm_integral_le_of_norm_le
        (hinitialInt.const_mul
          (H * t * feedbackLipschitzCoefficient B rho m * H * dist M N))
      exact ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        by_cases hx : x < 0
        · simp [fM, fN, hinitialNegative x hx]
        · have hx0 : 0 ≤ x := le_of_not_gt hx
          have hxt0 : 0 ≤ x + t := add_nonneg hx0 ht.1
          have hkM0 : 0 ≤ kM x := by
            exact oldMeanPathKilling_nonneg hT m hrho hM
              (fun a ha ↦ (hhazardBound a ha).1) hx0 ht.1
          have hkN0 : 0 ≤ kN x := by
            exact oldMeanPathKilling_nonneg hT m hrho hN
              (fun a ha ↦ (hhazardBound a ha).1) hx0 ht.1
          have hkdiff : |kM x - kN x| ≤
              t * (feedbackLipschitzCoefficient B rho m * H * dist M N) := by
            simpa [kM, kN, feedbackLipschitzCoefficient, mul_assoc] using
              (abs_oldMeanPathKilling_sub_le hT hhazardContinuous m hrho hM hN
                (fun a ha ↦ by
                  rw [abs_of_nonneg (hhazardBound a ha).1]
                  exact (hhazardBound a ha).2) hx0 ht.1)
          dsimp [fM, fN]
          rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hinitialNonneg x)]
          have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
            (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
          have hhabs : |hazard (x + t)| ≤ H := by
            rw [abs_of_nonneg (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).1]
            exact (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).2
          have hexpdiff := abs_exp_neg_sub_exp_neg_le hkM0 hkN0
          calc
            |hazard (x + t)| * initial x *
                |Real.exp (-kM x) - Real.exp (-kN x)| ≤
              H * initial x *
                |Real.exp (-kM x) - Real.exp (-kN x)| := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hhabs (hinitialNonneg x)) (abs_nonneg _)
            _ ≤ H * initial x * |kM x - kN x| := by
              exact mul_le_mul_of_nonneg_left hexpdiff
                (mul_nonneg hH (hinitialNonneg x))
            _ ≤ H * initial x *
                (t * (feedbackLipschitzCoefficient B rho m * H * dist M N)) := by
              exact mul_le_mul_of_nonneg_left hkdiff
                (mul_nonneg hH (hinitialNonneg x))
            _ = (H * t * feedbackLipschitzCoefficient B rho m * H *
                dist M N) * initial x := by ring
    _ = H * t * feedbackLipschitzCoefficient B rho m * H * dist M N := by
      rw [integral_const_mul, hinitialMass, mul_one]

/-- The old-data Lipschitz estimate only needs an integrable initial density.
This is the restart-compatible form: a positive boundary trace at age zero may
make the zero extension discontinuous, but does not affect the estimate. -/
theorem abs_oldMeanContribution_sub_le_of_integrable {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ}
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    {M N : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hN : IsBoundedNonnegativeMeanPath N B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |oldMeanContribution hT initial hazard M rho m t -
        oldMeanContribution hT initial hazard N rho m t| ≤
      H * t * feedbackLipschitzCoefficient B rho m * H * dist M N := by
  let kM : ℝ → ℝ := fun x ↦ oldMeanPathKilling hT hazard M rho m x t
  let kN : ℝ → ℝ := fun x ↦ oldMeanPathKilling hT hazard N rho m x t
  let fM : ℝ → ℝ := fun x ↦ hazard (x + t) * initial x * Real.exp (-kM x)
  let fN : ℝ → ℝ := fun x ↦ hazard (x + t) * initial x * Real.exp (-kN x)
  have hkM : Continuous kM := by
    exact (continuous_oldKillingKernel hT hazard hhazardContinuous M rho m).comp
      (continuous_id.prodMk continuous_const)
  have hkN : Continuous kN := by
    exact (continuous_oldKillingKernel hT hazard hhazardContinuous N rho m).comp
      (continuous_id.prodMk continuous_const)
  have hfMmeas : AEStronglyMeasurable fM := by
    have hh : AEStronglyMeasurable (fun x => hazard (x + t)) :=
      (hhazardContinuous.measurable.comp
        (measurable_id.add measurable_const)).aestronglyMeasurable
    have he : AEStronglyMeasurable (fun x => Real.exp (-kM x)) :=
      (Real.continuous_exp.measurable.comp hkM.measurable.neg).aestronglyMeasurable
    exact (hh.mul hinitial.aestronglyMeasurable).mul he
  have hfNmeas : AEStronglyMeasurable fN := by
    have hh : AEStronglyMeasurable (fun x => hazard (x + t)) :=
      (hhazardContinuous.measurable.comp
        (measurable_id.add measurable_const)).aestronglyMeasurable
    have he : AEStronglyMeasurable (fun x => Real.exp (-kN x)) :=
      (Real.continuous_exp.measurable.comp hkN.measurable.neg).aestronglyMeasurable
    exact (hh.mul hinitial.aestronglyMeasurable).mul he
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hfMbound : ∀ x, ‖fM x‖ ≤ H * |initial x| := by
    intro x
    by_cases hx : x < 0
    · simp [fM, hinitialNegative x hx]
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hxt0 : 0 ≤ x + t := add_nonneg hx0 ht.1
      have hk0 : 0 ≤ kM x := oldMeanPathKilling_nonneg hT m hrho hM
        (fun a ha => (hhazardBound a ha).1) hx0 ht.1
      have hexp : Real.exp (-kM x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
      have hh0 := (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).1
      have hhH := (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).2
      dsimp [fM]
      rw [abs_mul, abs_mul, abs_of_nonneg hh0,
        abs_of_pos (Real.exp_pos _)]
      calc
        hazard (x + t) * |initial x| * Real.exp (-kM x) ≤
            H * |initial x| * Real.exp (-kM x) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hhH (abs_nonneg _))
            (Real.exp_pos _).le
        _ ≤ H * |initial x| * 1 :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hH (abs_nonneg _))
        _ = H * |initial x| := by ring
  have hfNbound : ∀ x, ‖fN x‖ ≤ H * |initial x| := by
    intro x
    by_cases hx : x < 0
    · simp [fN, hinitialNegative x hx]
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hxt0 : 0 ≤ x + t := add_nonneg hx0 ht.1
      have hk0 : 0 ≤ kN x := oldMeanPathKilling_nonneg hT m hrho hN
        (fun a ha => (hhazardBound a ha).1) hx0 ht.1
      have hexp : Real.exp (-kN x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
      have hh0 := (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).1
      have hhH := (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).2
      dsimp [fN]
      rw [abs_mul, abs_mul, abs_of_nonneg hh0,
        abs_of_pos (Real.exp_pos _)]
      calc
        hazard (x + t) * |initial x| * Real.exp (-kN x) ≤
            H * |initial x| * Real.exp (-kN x) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hhH (abs_nonneg _))
            (Real.exp_pos _).le
        _ ≤ H * |initial x| * 1 :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hH (abs_nonneg _))
        _ = H * |initial x| := by ring
  have hfMint : Integrable fM :=
    (hinitial.abs.const_mul H).mono hfMmeas (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs, abs_of_nonneg hH,
        abs_of_nonneg (mul_nonneg hH (abs_nonneg _))] using hfMbound x)
  have hfNint : Integrable fN :=
    (hinitial.abs.const_mul H).mono hfNmeas (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs, abs_of_nonneg hH,
        abs_of_nonneg (mul_nonneg hH (abs_nonneg _))] using hfNbound x)
  rw [oldMeanContribution, oldMeanContribution]
  change |(∫ x : ℝ, fM x) - ∫ x : ℝ, fN x| ≤ _
  rw [← integral_sub hfMint hfNint]
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ x : ℝ, fM x - fN x‖ ≤
        ∫ x : ℝ, (H * t * feedbackLipschitzCoefficient B rho m * H *
          dist M N) * initial x := by
      apply norm_integral_le_of_norm_le
        (hinitial.const_mul
          (H * t * feedbackLipschitzCoefficient B rho m * H * dist M N))
      exact ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        by_cases hx : x < 0
        · simp [fM, fN, hinitialNegative x hx]
        · have hx0 : 0 ≤ x := le_of_not_gt hx
          have hxt0 : 0 ≤ x + t := add_nonneg hx0 ht.1
          have hkM0 : 0 ≤ kM x := oldMeanPathKilling_nonneg hT m hrho hM
            (fun a ha ↦ (hhazardBound a ha).1) hx0 ht.1
          have hkN0 : 0 ≤ kN x := oldMeanPathKilling_nonneg hT m hrho hN
            (fun a ha ↦ (hhazardBound a ha).1) hx0 ht.1
          have hkdiff : |kM x - kN x| ≤
              t * (feedbackLipschitzCoefficient B rho m * H * dist M N) := by
            simpa [kM, kN, feedbackLipschitzCoefficient, mul_assoc] using
              (abs_oldMeanPathKilling_sub_le hT hhazardContinuous m hrho hM hN
                (fun a ha ↦ by
                  rw [abs_of_nonneg (hhazardBound a ha).1]
                  exact (hhazardBound a ha).2) hx0 ht.1)
          dsimp [fM, fN]
          rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hinitialNonneg x)]
          have hhabs : |hazard (x + t)| ≤ H := by
            rw [abs_of_nonneg (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).1]
            exact (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).2
          have hexpdiff := abs_exp_neg_sub_exp_neg_le hkM0 hkN0
          calc
            |hazard (x + t)| * initial x *
                |Real.exp (-kM x) - Real.exp (-kN x)| ≤
              H * initial x * |Real.exp (-kM x) - Real.exp (-kN x)| := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hhabs (hinitialNonneg x))
                    (abs_nonneg _)
            _ ≤ H * initial x * |kM x - kN x| := by
              exact mul_le_mul_of_nonneg_left hexpdiff
                (mul_nonneg hH (hinitialNonneg x))
            _ ≤ H * initial x *
                (t * (feedbackLipschitzCoefficient B rho m * H * dist M N)) := by
              exact mul_le_mul_of_nonneg_left hkdiff
                (mul_nonneg hH (hinitialNonneg x))
            _ = (H * t * feedbackLipschitzCoefficient B rho m * H *
                dist M N) * initial x := by ring
    _ = H * t * feedbackLipschitzCoefficient B rho m * H * dist M N := by
      rw [integral_const_mul, hinitialMass, mul_one]

set_option maxHeartbeats 800000 in
theorem abs_newbornMeanContribution_sub_le {T : ℝ} (hT : 0 ≤ T)
    {hazard : ℝ → ℝ} (hhazardContinuous : Continuous hazard)
    {M N : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hm : 1 ≤ m)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hN : IsBoundedNonnegativeMeanPath N B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |newbornMeanContribution hT hazard M rho m t -
        newbornMeanContribution hT hazard N rho m t| ≤
      t * H * (fluxLipschitzCoefficient B rho m +
        maxRenewalFlux B rho m * T * feedbackLipschitzCoefficient B rho m * H) *
        dist M N := by
  let kM : ℝ → ℝ := fun a ↦
    newbornMeanPathKilling hT hazard M rho m (t - a) a
  let kN : ℝ → ℝ := fun a ↦
    newbornMeanPathKilling hT hazard N rho m (t - a) a
  let fM : ℝ → ℝ := fun a ↦ hazard a * meanPathFlux hT M rho m (t - a) *
    Real.exp (-kM a)
  let fN : ℝ → ℝ := fun a ↦ hazard a * meanPathFlux hT N rho m (t - a) *
    Real.exp (-kN a)
  have hkM : Continuous kM := by
    have hbase : Continuous (fun p : ℝ × ℝ ↦
        newbornMeanPathKilling hT hazard M rho m p.1 p.2) := by
      unfold newbornMeanPathKilling
      have hintegrand : Continuous (Function.uncurry
          (fun birth : ℝ ↦ fun s ↦
            meanPathFeedback hT M rho m (birth + s) * hazard s)) := by
        exact ((continuous_meanPathFeedback hT M rho m).comp
          (continuous_fst.add continuous_snd)).mul
          (hhazardContinuous.comp continuous_snd)
      simpa only using
        (intervalIntegral.continuous_parametric_primitive_of_continuous
          (μ := volume) hintegrand)
    have hmap : Continuous (fun a : ℝ ↦ (t - a, a)) :=
      (continuous_const.sub continuous_id).prodMk continuous_id
    exact hbase.comp hmap
  have hkN : Continuous kN := by
    have hbase : Continuous (fun p : ℝ × ℝ ↦
        newbornMeanPathKilling hT hazard N rho m p.1 p.2) := by
      unfold newbornMeanPathKilling
      have hintegrand : Continuous (Function.uncurry
          (fun birth : ℝ ↦ fun s ↦
            meanPathFeedback hT N rho m (birth + s) * hazard s)) := by
        exact ((continuous_meanPathFeedback hT N rho m).comp
          (continuous_fst.add continuous_snd)).mul
          (hhazardContinuous.comp continuous_snd)
      simpa only using
        (intervalIntegral.continuous_parametric_primitive_of_continuous
          (μ := volume) hintegrand)
    have hmap : Continuous (fun a : ℝ ↦ (t - a, a)) :=
      (continuous_const.sub continuous_id).prodMk continuous_id
    exact hbase.comp hmap
  have htimeSub : Continuous (fun a : ℝ ↦ t - a) :=
    continuous_const.sub continuous_id
  have hfluxM : Continuous (fun a : ℝ ↦ meanPathFlux hT M rho m (t - a)) :=
    (continuous_meanPathFlux hT M rho m).comp htimeSub
  have hfluxN : Continuous (fun a : ℝ ↦ meanPathFlux hT N rho m (t - a)) :=
    (continuous_meanPathFlux hT N rho m).comp htimeSub
  have hfM : Continuous fM := by
    exact (hhazardContinuous.mul hfluxM).mul (Real.continuous_exp.comp hkM.neg)
  have hfN : Continuous fN := by
    exact (hhazardContinuous.mul hfluxN).mul (Real.continuous_exp.comp hkN.neg)
  rw [newbornMeanContribution, newbornMeanContribution]
  change |(∫ a in (0 : ℝ)..t, fM a) - ∫ a in (0 : ℝ)..t, fN a| ≤ _
  rw [← intervalIntegral.integral_sub (hfM.intervalIntegrable 0 t)
    (hfN.intervalIntegrable 0 t)]
  rw [← Real.norm_eq_abs]
  have hB : 0 ≤ B := (hM (Set.projIcc 0 T hT 0)).1.trans
    (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hFL : 0 ≤ fluxLipschitzCoefficient B rho m := by
    unfold fluxLipschitzCoefficient
    positivity
  have hRF : 0 ≤ maxRenewalFlux B rho m := by
    unfold maxRenewalFlux
    positivity
  have hCL : 0 ≤ feedbackLipschitzCoefficient B rho m := by
    unfold feedbackLipschitzCoefficient
    positivity
  have hpoint : ∀ a ∈ Set.uIoc (0 : ℝ) t,
      ‖fM a - fN a‖ ≤
        H * (fluxLipschitzCoefficient B rho m +
          maxRenewalFlux B rho m * T * feedbackLipschitzCoefficient B rho m * H) *
          dist M N := by
    intro a ha
    rw [Set.uIoc_of_le ht.1] at ha
    have ha0 : 0 ≤ a := ha.1.le
    have haT : a ≤ T := ha.2.trans ht.2
    have hkM0 : 0 ≤ kM a := by
      exact newbornMeanPathKilling_nonneg hT m hrho hM
        (fun x hx ↦ (hhazardBound x hx).1) ha0
    have hkN0 : 0 ≤ kN a := by
      exact newbornMeanPathKilling_nonneg hT m hrho hN
        (fun x hx ↦ (hhazardBound x hx).1) ha0
    have hkdiff : |kM a - kN a| ≤
        a * (feedbackLipschitzCoefficient B rho m * H * dist M N) := by
      simpa [kM, kN, feedbackLipschitzCoefficient, mul_assoc] using
        (abs_newbornMeanPathKilling_sub_le hT hhazardContinuous m hrho hM hN
          (fun x hx ↦ by
            rw [abs_of_nonneg (hhazardBound x hx).1]
            exact (hhazardBound x hx).2) (birth := t - a) ha0)
    have hexpdiff := abs_exp_neg_sub_exp_neg_le hkM0 hkN0
    have hexpM : Real.exp (-kM a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hkM0)
    have hfluxDiff : |meanPathFlux hT M rho m (t - a) -
        meanPathFlux hT N rho m (t - a)| ≤
        fluxLipschitzCoefficient B rho m * dist M N := by
      simpa [fluxLipschitzCoefficient] using
        (abs_meanPathFlux_sub_le_dist hT m hrho hm hM hN (t - a))
    have hfluxN0 := meanPathFlux_nonneg hT m hrho hN (t - a)
    have hfluxNLe : meanPathFlux hT N rho m (t - a) ≤
        maxRenewalFlux B rho m := by
      simpa [maxRenewalFlux] using
        (meanPathFlux_le hT m hrho hm hN (t - a))
    have hhabs : |hazard a| ≤ H := by
      rw [abs_of_nonneg (hhazardBound a (Set.mem_Ici.mpr ha0)).1]
      exact (hhazardBound a (Set.mem_Ici.mpr ha0)).2
    rw [Real.norm_eq_abs]
    dsimp [fM, fN]
    rw [show hazard a * meanPathFlux hT M rho m (t - a) * Real.exp (-kM a) -
        hazard a * meanPathFlux hT N rho m (t - a) * Real.exp (-kN a) =
      hazard a * (meanPathFlux hT M rho m (t - a) * Real.exp (-kM a) -
        meanPathFlux hT N rho m (t - a) * Real.exp (-kN a)) by ring, abs_mul]
    have hinside : |meanPathFlux hT M rho m (t - a) * Real.exp (-kM a) -
        meanPathFlux hT N rho m (t - a) * Real.exp (-kN a)| ≤
        (fluxLipschitzCoefficient B rho m +
          maxRenewalFlux B rho m * T * feedbackLipschitzCoefficient B rho m * H) *
          dist M N := by
      have hfirst :
          |meanPathFlux hT M rho m (t - a) -
              meanPathFlux hT N rho m (t - a)| * Real.exp (-kM a) ≤
            fluxLipschitzCoefficient B rho m * dist M N := by
        calc
          |meanPathFlux hT M rho m (t - a) -
              meanPathFlux hT N rho m (t - a)| * Real.exp (-kM a) ≤
            (fluxLipschitzCoefficient B rho m * dist M N) * 1 :=
              mul_le_mul hfluxDiff hexpM (Real.exp_pos _).le
                (mul_nonneg hFL dist_nonneg)
          _ = fluxLipschitzCoefficient B rho m * dist M N := by ring
      rw [show meanPathFlux hT M rho m (t - a) * Real.exp (-kM a) -
          meanPathFlux hT N rho m (t - a) * Real.exp (-kN a) =
        (meanPathFlux hT M rho m (t - a) -
          meanPathFlux hT N rho m (t - a)) * Real.exp (-kM a) +
        meanPathFlux hT N rho m (t - a) *
          (Real.exp (-kM a) - Real.exp (-kN a)) by ring]
      calc
        |(meanPathFlux hT M rho m (t - a) -
            meanPathFlux hT N rho m (t - a)) * Real.exp (-kM a) +
            meanPathFlux hT N rho m (t - a) *
              (Real.exp (-kM a) - Real.exp (-kN a))| ≤
          |(meanPathFlux hT M rho m (t - a) -
            meanPathFlux hT N rho m (t - a)) * Real.exp (-kM a)| +
            |meanPathFlux hT N rho m (t - a) *
              (Real.exp (-kM a) - Real.exp (-kN a))| := abs_add_le _ _
        _ =
          |meanPathFlux hT M rho m (t - a) -
            meanPathFlux hT N rho m (t - a)| * Real.exp (-kM a) +
            meanPathFlux hT N rho m (t - a) *
              |Real.exp (-kM a) - Real.exp (-kN a)| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg hfluxN0]
        _ ≤ fluxLipschitzCoefficient B rho m * dist M N +
            maxRenewalFlux B rho m *
              (a * (feedbackLipschitzCoefficient B rho m * H * dist M N)) := by
          exact add_le_add
            hfirst
            (mul_le_mul hfluxNLe (hexpdiff.trans hkdiff) (abs_nonneg _)
              hRF)
        _ ≤ fluxLipschitzCoefficient B rho m * dist M N +
            maxRenewalFlux B rho m *
              (T * (feedbackLipschitzCoefficient B rho m * H * dist M N)) := by
          gcongr
        _ = (fluxLipschitzCoefficient B rho m +
            maxRenewalFlux B rho m * T * feedbackLipschitzCoefficient B rho m * H) *
              dist M N := by ring
    calc
      |hazard a| *
          |meanPathFlux hT M rho m (t - a) * Real.exp (-kM a) -
            meanPathFlux hT N rho m (t - a) * Real.exp (-kN a)| ≤
        H * |meanPathFlux hT M rho m (t - a) * Real.exp (-kM a) -
            meanPathFlux hT N rho m (t - a) * Real.exp (-kN a)| :=
              mul_le_mul_of_nonneg_right hhabs (abs_nonneg _)
      _ ≤ H * ((fluxLipschitzCoefficient B rho m +
          maxRenewalFlux B rho m * T * feedbackLipschitzCoefficient B rho m * H) *
            dist M N) := mul_le_mul_of_nonneg_left hinside hH
      _ = H * (fluxLipschitzCoefficient B rho m +
          maxRenewalFlux B rho m * T * feedbackLipschitzCoefficient B rho m * H) *
            dist M N := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simpa [abs_of_nonneg ht.1, mul_assoc, mul_left_comm, mul_comm] using hnorm

/-- Uniform Lipschitz coefficient of the scalar characteristic update on a
finite horizon and on mean paths bounded by `B`. -/
noncomputable def meanUpdateContractionCoefficient
    (T B rho H : ℝ) (m : ℕ) : ℝ :=
  H * T * feedbackLipschitzCoefficient B rho m * H +
    T * H * (fluxLipschitzCoefficient B rho m +
      maxRenewalFlux B rho m * T * feedbackLipschitzCoefficient B rho m * H)

theorem meanUpdateContractionCoefficient_nonneg
    {T B rho H : ℝ} (m : ℕ)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hrho : 0 < rho) (hH : 0 ≤ H) :
    0 ≤ meanUpdateContractionCoefficient T B rho H m := by
  unfold meanUpdateContractionCoefficient feedbackLipschitzCoefficient
    fluxLipschitzCoefficient maxRenewalFlux
  positivity

theorem abs_meanCharacteristicUpdate_sub_le {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ}
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    {M N : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hm : 1 ≤ m)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hN : IsBoundedNonnegativeMeanPath N B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |meanCharacteristicUpdate hT initial hazard M rho m t -
        meanCharacteristicUpdate hT initial hazard N rho m t| ≤
      meanUpdateContractionCoefficient T B rho H m * dist M N := by
  have hB : 0 ≤ B := (hM (Set.projIcc 0 T hT 0)).1.trans
    (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hCL : 0 ≤ feedbackLipschitzCoefficient B rho m := by
    unfold feedbackLipschitzCoefficient
    positivity
  have hFL : 0 ≤ fluxLipschitzCoefficient B rho m := by
    unfold fluxLipschitzCoefficient
    positivity
  have hRF : 0 ≤ maxRenewalFlux B rho m := by
    unfold maxRenewalFlux
    positivity
  have hold := abs_oldMeanContribution_sub_le hT hinitial hinitialCompact
    hinitialNonneg hinitialNegative hinitialMass hhazardContinuous m hrho hM hN
    hhazardBound ht
  have hnew := abs_newbornMeanContribution_sub_le hT hhazardContinuous m hrho hm
    hM hN hhazardBound ht
  unfold meanCharacteristicUpdate
  calc
    |oldMeanContribution hT initial hazard M rho m t +
        newbornMeanContribution hT hazard M rho m t -
      (oldMeanContribution hT initial hazard N rho m t +
        newbornMeanContribution hT hazard N rho m t)| =
      |(oldMeanContribution hT initial hazard M rho m t -
        oldMeanContribution hT initial hazard N rho m t) +
      (newbornMeanContribution hT hazard M rho m t -
        newbornMeanContribution hT hazard N rho m t)| := by congr 1; ring
    _ ≤
      |oldMeanContribution hT initial hazard M rho m t -
        oldMeanContribution hT initial hazard N rho m t| +
      |newbornMeanContribution hT hazard M rho m t -
        newbornMeanContribution hT hazard N rho m t| := abs_add_le _ _
    _ ≤ (H * t * feedbackLipschitzCoefficient B rho m * H * dist M N) +
      (t * H * (fluxLipschitzCoefficient B rho m +
        maxRenewalFlux B rho m * T * feedbackLipschitzCoefficient B rho m * H) *
        dist M N) := add_le_add hold hnew
    _ ≤ (H * T * feedbackLipschitzCoefficient B rho m * H * dist M N) +
      (T * H * (fluxLipschitzCoefficient B rho m +
        maxRenewalFlux B rho m * T * feedbackLipschitzCoefficient B rho m * H) *
        dist M N) := by
      gcongr <;> exact ht.2
    _ = meanUpdateContractionCoefficient T B rho H m * dist M N := by
      unfold meanUpdateContractionCoefficient
      ring

/-- Restart-compatible contraction estimate for the full characteristic
mean update. -/
theorem abs_meanCharacteristicUpdate_sub_le_of_integrable {T : ℝ}
    (hT : 0 ≤ T) {initial hazard : ℝ → ℝ}
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    {M N : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hm : 1 ≤ m)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hN : IsBoundedNonnegativeMeanPath N B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |meanCharacteristicUpdate hT initial hazard M rho m t -
        meanCharacteristicUpdate hT initial hazard N rho m t| ≤
      meanUpdateContractionCoefficient T B rho H m * dist M N := by
  have hB : 0 ≤ B := (hM (Set.projIcc 0 T hT 0)).1.trans
    (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hCL : 0 ≤ feedbackLipschitzCoefficient B rho m := by
    unfold feedbackLipschitzCoefficient
    positivity
  have hFL : 0 ≤ fluxLipschitzCoefficient B rho m := by
    unfold fluxLipschitzCoefficient
    positivity
  have hRF : 0 ≤ maxRenewalFlux B rho m := by
    unfold maxRenewalFlux
    positivity
  have hold := abs_oldMeanContribution_sub_le_of_integrable hT hinitial
    hinitialNonneg hinitialNegative hinitialMass hhazardContinuous m hrho hM hN
    hhazardBound ht
  have hnew := abs_newbornMeanContribution_sub_le hT hhazardContinuous m hrho hm
    hM hN hhazardBound ht
  unfold meanCharacteristicUpdate
  calc
    |oldMeanContribution hT initial hazard M rho m t +
        newbornMeanContribution hT hazard M rho m t -
      (oldMeanContribution hT initial hazard N rho m t +
        newbornMeanContribution hT hazard N rho m t)| =
      |(oldMeanContribution hT initial hazard M rho m t -
        oldMeanContribution hT initial hazard N rho m t) +
      (newbornMeanContribution hT hazard M rho m t -
        newbornMeanContribution hT hazard N rho m t)| := by congr 1; ring
    _ ≤ |oldMeanContribution hT initial hazard M rho m t -
        oldMeanContribution hT initial hazard N rho m t| +
      |newbornMeanContribution hT hazard M rho m t -
        newbornMeanContribution hT hazard N rho m t| := abs_add_le _ _
    _ ≤ (H * t * feedbackLipschitzCoefficient B rho m * H * dist M N) +
      (t * H * (fluxLipschitzCoefficient B rho m +
        maxRenewalFlux B rho m * T * feedbackLipschitzCoefficient B rho m * H) *
        dist M N) := add_le_add hold hnew
    _ ≤ (H * T * feedbackLipschitzCoefficient B rho m * H * dist M N) +
      (T * H * (fluxLipschitzCoefficient B rho m +
        maxRenewalFlux B rho m * T * feedbackLipschitzCoefficient B rho m * H) *
        dist M N) := by
      gcongr <;> exact ht.2
    _ = meanUpdateContractionCoefficient T B rho H m * dist M N := by
      unfold meanUpdateContractionCoefficient
      ring

theorem dist_finiteHorizonMeanUpdate_le {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ}
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    {M N : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hm : 1 ≤ m)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hN : IsBoundedNonnegativeMeanPath N B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H) :
    dist (finiteHorizonMeanUpdate hT initial hazard hinitial hinitialCompact
      hhazardContinuous rho m M)
      (finiteHorizonMeanUpdate hT initial hazard hinitial hinitialCompact
        hhazardContinuous rho m N) ≤
      meanUpdateContractionCoefficient T B rho H m * dist M N := by
  have hB : 0 ≤ B := (hM (Set.projIcc 0 T hT 0)).1.trans
    (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  rw [ContinuousMap.dist_le
    (mul_nonneg (meanUpdateContractionCoefficient_nonneg m hT hB hrho hH) dist_nonneg)]
  intro t
  rw [Real.dist_eq]
  exact abs_meanCharacteristicUpdate_sub_le hT hinitial hinitialCompact
    hinitialNonneg hinitialNegative hinitialMass hhazardContinuous m hrho hm hM hN
    hhazardBound t.property

theorem oldMeanContribution_mem_Icc {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ}
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    {M : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    oldMeanContribution hT initial hazard M rho m t ∈ Set.Icc (0 : ℝ) H := by
  let k : ℝ → ℝ := fun x ↦ oldMeanPathKilling hT hazard M rho m x t
  let f : ℝ → ℝ := fun x ↦ hazard (x + t) * initial x * Real.exp (-k x)
  have hk : Continuous k := by
    exact (continuous_oldKillingKernel hT hazard hhazardContinuous M rho m).comp
      (continuous_id.prodMk continuous_const)
  have hf : Continuous f :=
    ((hhazardContinuous.comp (continuous_id.add continuous_const)).mul hinitial).mul
      (Real.continuous_exp.comp hk.neg)
  have hcf : HasCompactSupport f := by
    apply hinitialCompact.mono
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro hzero
    exact hx (by simp [f, hzero])
  have hfint : Integrable f := hf.integrable_of_hasCompactSupport hcf
  have hint : Integrable initial :=
    hinitial.integrable_of_hasCompactSupport hinitialCompact
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hfnonneg : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x < 0
    · simp [f, hinitialNegative x hx]
    · exact mul_nonneg
        (mul_nonneg (hhazardBound (x + t) (Set.mem_Ici.mpr
          (add_nonneg (le_of_not_gt hx) ht.1))).1 (hinitialNonneg x))
        (Real.exp_pos _).le
  have hfle : ∀ x, f x ≤ H * initial x := by
    intro x
    by_cases hx : x < 0
    · simp [f, hinitialNegative x hx]
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hxt0 : 0 ≤ x + t := add_nonneg hx0 ht.1
      have hk0 : 0 ≤ k x := oldMeanPathKilling_nonneg hT m hrho hM
        (fun a ha ↦ (hhazardBound a ha).1) hx0 ht.1
      have hexp : Real.exp (-k x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
      dsimp [f]
      calc
        hazard (x + t) * initial x * Real.exp (-k x) ≤
            H * initial x * Real.exp (-k x) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).2
              (hinitialNonneg x)) (Real.exp_pos _).le
        _ ≤ H * initial x * 1 :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hH (hinitialNonneg x))
        _ = H * initial x := by ring
  change (∫ x : ℝ, f x) ∈ Set.Icc (0 : ℝ) H
  constructor
  · exact integral_nonneg hfnonneg
  · calc
      (∫ x : ℝ, f x) ≤ ∫ x : ℝ, H * initial x := by
        exact integral_mono hfint (hint.const_mul H) hfle
      _ = H := by rw [integral_const_mul, hinitialMass, mul_one]

/-- The invariant old-mean bound only needs an integrable nonnegative
initial density; global continuity and compact support are unnecessary. -/
theorem oldMeanContribution_mem_Icc_of_integrable {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ}
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    {M : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    oldMeanContribution hT initial hazard M rho m t ∈ Set.Icc (0 : ℝ) H := by
  let k : ℝ → ℝ := fun x => oldMeanPathKilling hT hazard M rho m x t
  let f : ℝ → ℝ := fun x => hazard (x + t) * initial x * Real.exp (-k x)
  let bound : ℝ → ℝ := fun x => H * |initial x|
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hkmeas : Measurable k := by
    exact (continuous_oldKillingKernel hT hazard hhazard M rho m).measurable.comp
      (measurable_id.prodMk measurable_const)
  have hfmeas : AEStronglyMeasurable f := by
    have hh : AEStronglyMeasurable (fun x => hazard (x + t)) :=
      (hhazard.measurable.comp
        (measurable_id.add measurable_const)).aestronglyMeasurable
    have he : AEStronglyMeasurable (fun x => Real.exp (-k x)) :=
      (Real.continuous_exp.measurable.comp hkmeas.neg).aestronglyMeasurable
    exact (hh.mul hinitial.aestronglyMeasurable).mul he
  have hfbound : ∀ x, ‖f x‖ ≤ bound x := by
    intro x
    by_cases hx : x < 0
    · simp [f, bound, hinitialNegative x hx]
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hxt0 : 0 ≤ x + t := add_nonneg hx0 ht.1
      have hk0 : 0 ≤ k x := oldMeanPathKilling_nonneg hT m hrho hM
        (fun a ha => (hhazardBound a ha).1) hx0 ht.1
      have hexp : Real.exp (-k x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
      have hh0 := (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).1
      have hhH := (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).2
      dsimp [f, bound]
      rw [abs_mul, abs_mul, abs_of_nonneg hh0,
        abs_of_pos (Real.exp_pos _)]
      calc
        hazard (x + t) * |initial x| * Real.exp (-k x) ≤
            H * |initial x| * Real.exp (-k x) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hhH (abs_nonneg _))
            (Real.exp_pos _).le
        _ ≤ H * |initial x| * 1 :=
          mul_le_mul_of_nonneg_left hexp
            (mul_nonneg hH (abs_nonneg _))
        _ = H * |initial x| := by ring
  have hfint : Integrable f :=
    (hinitial.abs.const_mul H).mono hfmeas (ae_of_all _ fun x => by
      simpa [bound, Real.norm_eq_abs,
        abs_of_nonneg hH,
        abs_of_nonneg (mul_nonneg hH (abs_nonneg _))] using hfbound x)
  have hfnonneg : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x < 0
    · simp [f, hinitialNegative x hx]
    · exact mul_nonneg
        (mul_nonneg (hhazardBound (x + t) (Set.mem_Ici.mpr
          (add_nonneg (le_of_not_gt hx) ht.1))).1 (hinitialNonneg x))
        (Real.exp_pos _).le
  have hfle : ∀ x, f x ≤ H * initial x := by
    intro x
    by_cases hx : x < 0
    · simp [f, hinitialNegative x hx]
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hxt0 : 0 ≤ x + t := add_nonneg hx0 ht.1
      have hk0 : 0 ≤ k x := oldMeanPathKilling_nonneg hT m hrho hM
        (fun a ha => (hhazardBound a ha).1) hx0 ht.1
      have hexp : Real.exp (-k x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
      dsimp [f]
      calc
        hazard (x + t) * initial x * Real.exp (-k x) ≤
            H * initial x * Real.exp (-k x) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (hhazardBound (x + t) (Set.mem_Ici.mpr hxt0)).2
              (hinitialNonneg x)) (Real.exp_pos _).le
        _ ≤ H * initial x * 1 :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hH (hinitialNonneg x))
        _ = H * initial x := by ring
  change (∫ x : ℝ, f x) ∈ Set.Icc (0 : ℝ) H
  constructor
  · exact integral_nonneg hfnonneg
  · calc
      (∫ x : ℝ, f x) ≤ ∫ x : ℝ, H * initial x := by
        exact integral_mono hfint (hinitial.const_mul H) hfle
      _ = H := by rw [integral_const_mul, hinitialMass, mul_one]

set_option maxHeartbeats 600000 in
theorem newbornMeanContribution_mem_Icc {T : ℝ} (hT : 0 ≤ T)
    {hazard : ℝ → ℝ} (hhazardContinuous : Continuous hazard)
    {M : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hm : 1 ≤ m)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    newbornMeanContribution hT hazard M rho m t ∈
      Set.Icc (0 : ℝ) (t * H * maxRenewalFlux B rho m) := by
  let k : ℝ → ℝ := fun a ↦
    newbornMeanPathKilling hT hazard M rho m (t - a) a
  let f : ℝ → ℝ := fun a ↦ hazard a * meanPathFlux hT M rho m (t - a) *
    Real.exp (-k a)
  have hk : Continuous k := by
    have hbase : Continuous (fun p : ℝ × ℝ ↦
        newbornMeanPathKilling hT hazard M rho m p.1 p.2) := by
      unfold newbornMeanPathKilling
      have hintegrand : Continuous (Function.uncurry
          (fun birth : ℝ ↦ fun s ↦
            meanPathFeedback hT M rho m (birth + s) * hazard s)) := by
        exact ((continuous_meanPathFeedback hT M rho m).comp
          (continuous_fst.add continuous_snd)).mul
          (hhazardContinuous.comp continuous_snd)
      simpa only using
        (intervalIntegral.continuous_parametric_primitive_of_continuous
          (μ := volume) hintegrand)
    have hmap : Continuous (fun a : ℝ ↦ (t - a, a)) :=
      (continuous_const.sub continuous_id).prodMk continuous_id
    exact hbase.comp hmap
  have htimeSub : Continuous (fun a : ℝ ↦ t - a) :=
    continuous_const.sub continuous_id
  have hflux : Continuous (fun a : ℝ ↦ meanPathFlux hT M rho m (t - a)) :=
    (continuous_meanPathFlux hT M rho m).comp htimeSub
  have hf : Continuous f := by
    exact (hhazardContinuous.mul hflux).mul (Real.continuous_exp.comp hk.neg)
  have hB : 0 ≤ B := (hM (Set.projIcc 0 T hT 0)).1.trans
    (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hRF : 0 ≤ maxRenewalFlux B rho m := by
    unfold maxRenewalFlux
    positivity
  have hfnonneg : ∀ a ∈ Set.Icc (0 : ℝ) t, 0 ≤ f a := by
    intro a ha
    exact mul_nonneg
      (mul_nonneg (hhazardBound a (Set.mem_Ici.mpr ha.1)).1
        (meanPathFlux_nonneg hT m hrho hM (t - a)))
      (Real.exp_pos _).le
  have hfle : ∀ a ∈ Set.Icc (0 : ℝ) t,
      f a ≤ H * maxRenewalFlux B rho m := by
    intro a ha
    have hk0 : 0 ≤ k a := newbornMeanPathKilling_nonneg hT m hrho hM
      (fun x hx ↦ (hhazardBound x hx).1) ha.1
    have hexp : Real.exp (-k a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
    have hfluxLe : meanPathFlux hT M rho m (t - a) ≤
        maxRenewalFlux B rho m := by
      simpa [maxRenewalFlux] using
        (meanPathFlux_le hT m hrho hm hM (t - a))
    dsimp [f]
    calc
      hazard a * meanPathFlux hT M rho m (t - a) * Real.exp (-k a) ≤
          H * maxRenewalFlux B rho m * Real.exp (-k a) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hhazardBound a (Set.mem_Ici.mpr ha.1)).2 hfluxLe
            (meanPathFlux_nonneg hT m hrho hM (t - a)) hH)
          (Real.exp_pos _).le
      _ ≤ H * maxRenewalFlux B rho m * 1 :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hH hRF)
      _ = H * maxRenewalFlux B rho m := by ring
  change (∫ a in (0 : ℝ)..t, f a) ∈
    Set.Icc (0 : ℝ) (t * H * maxRenewalFlux B rho m)
  constructor
  · exact intervalIntegral.integral_nonneg ht.1 hfnonneg
  · calc
      (∫ a in (0 : ℝ)..t, f a) ≤ |∫ a in (0 : ℝ)..t, f a| := le_abs_self _
      _ = ‖∫ a in (0 : ℝ)..t, f a‖ := by rw [Real.norm_eq_abs]
      _ ≤ (H * maxRenewalFlux B rho m) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun a ha ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hfnonneg a (by
            rw [Set.uIoc_of_le ht.1] at ha
            exact ⟨ha.1.le, ha.2⟩))]
          exact hfle a (by
            rw [Set.uIoc_of_le ht.1] at ha
            exact ⟨ha.1.le, ha.2⟩))
      _ = t * H * maxRenewalFlux B rho m := by
        rw [sub_zero, abs_of_nonneg ht.1]
        ring

theorem meanCharacteristicUpdate_preserves_bounds {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ}
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    {M : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hm : 1 ≤ m)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    meanCharacteristicUpdate hT initial hazard M rho m t ∈ Set.Icc (0 : ℝ) B := by
  have hold := oldMeanContribution_mem_Icc hT hinitial hinitialCompact
    hinitialNonneg hinitialNegative hinitialMass hhazardContinuous m hrho hM
    hhazardBound ht
  have hnew := newbornMeanContribution_mem_Icc hT hhazardContinuous m hrho hm hM
    hhazardBound ht
  have hB : 0 ≤ B := (hM (Set.projIcc 0 T hT 0)).1.trans
    (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hRF : 0 ≤ maxRenewalFlux B rho m := by
    unfold maxRenewalFlux
    positivity
  unfold meanCharacteristicUpdate
  constructor
  · exact add_nonneg hold.1 hnew.1
  · calc
      oldMeanContribution hT initial hazard M rho m t +
          newbornMeanContribution hT hazard M rho m t ≤
        H + t * H * maxRenewalFlux B rho m := add_le_add hold.2 hnew.2
      _ ≤ H + T * H * maxRenewalFlux B rho m := by
        gcongr
        exact ht.2
      _ ≤ B := hinvariant

/-- Invariance of the bounded mean-path region for an integrable initial
renewal slice. -/
theorem meanCharacteristicUpdate_preserves_bounds_of_integrable {T : ℝ}
    (hT : 0 ≤ T) {initial hazard : ℝ → ℝ}
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    {M : FiniteHorizonMeanPath T} {B rho H : ℝ} (m : ℕ)
    (hrho : 0 < rho) (hm : 1 ≤ m)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    meanCharacteristicUpdate hT initial hazard M rho m t ∈ Set.Icc (0 : ℝ) B := by
  have hold := oldMeanContribution_mem_Icc_of_integrable hT hinitial
    hinitialNonneg hinitialNegative hinitialMass hhazardContinuous m hrho hM
    hhazardBound ht
  have hnew := newbornMeanContribution_mem_Icc hT hhazardContinuous m hrho hm hM
    hhazardBound ht
  have hB : 0 ≤ B := (hM (Set.projIcc 0 T hT 0)).1.trans
    (hM (Set.projIcc 0 T hT 0)).2
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hRF : 0 ≤ maxRenewalFlux B rho m := by
    unfold maxRenewalFlux
    positivity
  unfold meanCharacteristicUpdate
  constructor
  · exact add_nonneg hold.1 hnew.1
  · calc
      oldMeanContribution hT initial hazard M rho m t +
          newbornMeanContribution hT hazard M rho m t ≤
        H + t * H * maxRenewalFlux B rho m := add_le_add hold.2 hnew.2
      _ ≤ H + T * H * maxRenewalFlux B rho m := by
        gcongr
        exact ht.2
      _ ≤ B := hinvariant

/-- Closed complete subspace of nonnegative mean paths bounded by `B`. -/
abbrev BoundedMeanPath (T B : ℝ) :=
  {M : FiniteHorizonMeanPath T // IsBoundedNonnegativeMeanPath M B}

theorem isClosed_boundedNonnegativeMeanPaths (T B : ℝ) :
    IsClosed {M : FiniteHorizonMeanPath T | IsBoundedNonnegativeMeanPath M B} := by
  have hset : {M : FiniteHorizonMeanPath T | IsBoundedNonnegativeMeanPath M B} =
      ⋂ t : Set.Icc (0 : ℝ) T, {M | M t ∈ Set.Icc (0 : ℝ) B} := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rfl
  rw [hset]
  exact isClosed_iInter fun t ↦ isClosed_Icc.preimage (continuous_eval_const t)

noncomputable instance boundedMeanPathComplete (T B : ℝ) :
    CompleteSpace (BoundedMeanPath T B) :=
  (isClosed_boundedNonnegativeMeanPaths T B).completeSpace_coe

/-- Restriction of the characteristic update to the invariant bounded region
for an integrable initial renewal slice. -/
noncomputable def boundedMeanUpdateOfIntegrable {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B) :
    BoundedMeanPath T B → BoundedMeanPath T B := fun M ↦
  ⟨⟨fun t ↦ meanCharacteristicUpdate hT initial hazard M.1 rho m t.1, by
      have hold := continuousOn_oldMeanContribution_of_integrable hT initial hazard
        hinitial hinitialNegative hhazardContinuous M.1 B rho H m hrho M.2
        hhazardBound
      have hnew : ContinuousOn
          (newbornMeanContribution hT hazard M.1 rho m) (Set.Ici (0 : ℝ)) :=
        (continuous_newbornMeanContribution hT hazard hhazardContinuous M.1 rho m).continuousOn
      exact (hold.add hnew).comp_continuous continuous_subtype_val
        (fun t => Set.mem_Ici.mpr t.property.1)⟩,
    fun t ↦ meanCharacteristicUpdate_preserves_bounds_of_integrable hT hinitial
      hinitialNonneg hinitialNegative hinitialMass hhazardContinuous m hrho hm M.2
      hhazardBound hinvariant t.property⟩

@[simp] theorem boundedMeanUpdateOfIntegrable_apply {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    (M : BoundedMeanPath T B) (t : Set.Icc (0 : ℝ) T) :
    (boundedMeanUpdateOfIntegrable hT initial hazard hinitial hinitialNonneg
      hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
      hhazardBound hinvariant M).1 t =
      meanCharacteristicUpdate hT initial hazard M.1 rho m t.1 := rfl

theorem boundedMeanUpdateOfIntegrable_contracting {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ} (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient T B rho H m < 1) :
    ContractingWith
      (⟨meanUpdateContractionCoefficient T B rho H m,
        meanUpdateContractionCoefficient_nonneg m hT hB hrho
          ((hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
            (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2)⟩ : NNReal)
      (boundedMeanUpdateOfIntegrable hT initial hazard hinitial hinitialNonneg
        hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
        hhazardBound hinvariant) := by
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  let q : ℝ := meanUpdateContractionCoefficient T B rho H m
  have hq0 : 0 ≤ q := meanUpdateContractionCoefficient_nonneg m hT hB hrho hH
  let K : NNReal := ⟨q, hq0⟩
  change ContractingWith K _
  constructor
  · exact_mod_cast hcontract
  · apply LipschitzWith.of_dist_le_mul
    intro M N
    change dist
      (boundedMeanUpdateOfIntegrable hT initial hazard hinitial hinitialNonneg
        hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
        hhazardBound hinvariant M).1
      (boundedMeanUpdateOfIntegrable hT initial hazard hinitial hinitialNonneg
        hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
        hhazardBound hinvariant N).1 ≤
      meanUpdateContractionCoefficient T B rho H m * dist M N
    rw [ContinuousMap.dist_le
      (mul_nonneg (meanUpdateContractionCoefficient_nonneg m hT hB hrho hH)
        dist_nonneg)]
    intro t
    rw [Real.dist_eq]
    simpa using
      (abs_meanCharacteristicUpdate_sub_le_of_integrable hT hinitial
        hinitialNonneg hinitialNegative hinitialMass hhazardContinuous m hrho hm
        M.2 N.2 hhazardBound t.property)

theorem exists_unique_boundedMeanUpdateOfIntegrable_fixedPoint {T : ℝ}
    (hT : 0 ≤ T) {initial hazard : ℝ → ℝ} (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient T B rho H m < 1) :
    ∃! M : BoundedMeanPath T B,
      Function.IsFixedPt
        (boundedMeanUpdateOfIntegrable hT initial hazard hinitial hinitialNonneg
          hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
          hhazardBound hinvariant) M := by
  let zeroMean : FiniteHorizonMeanPath T := 0
  have hzero : IsBoundedNonnegativeMeanPath zeroMean B := by
    intro t
    exact ⟨by simp [zeroMean], by simpa [zeroMean] using hB⟩
  let zeroBounded : BoundedMeanPath T B := ⟨zeroMean, hzero⟩
  letI : Nonempty (BoundedMeanPath T B) := ⟨zeroBounded⟩
  have hc := boundedMeanUpdateOfIntegrable_contracting hT hinitial hinitialNonneg
    hinitialNegative hinitialMass hhazardContinuous B rho H m hB hrho hm
    hhazardBound hinvariant hcontract
  let F := boundedMeanUpdateOfIntegrable hT initial hazard hinitial hinitialNonneg
    hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
    hhazardBound hinvariant
  refine ⟨ContractingWith.fixedPoint F hc, hc.fixedPoint_isFixedPt, ?_⟩
  intro M hM
  exact hc.fixedPoint_unique hM

/-- Pointwise Volterra equation, independent of how continuity of the update
was established.  This is the natural fixed-point predicate for integrable
restart slices. -/
def IsMeanCharacteristicEquation {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (M : FiniteHorizonMeanPath T) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T,
    meanCharacteristicUpdate hT initial hazard M rho m t.1 = M t

/-- A bounded, integrable probability-density slice generates a unique
short-horizon Volterra mean path. -/
theorem exists_unique_meanCharacteristicEquation_of_integrable {T : ℝ}
    (hT : 0 ≤ T) {initial hazard : ℝ → ℝ} (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient T B rho H m < 1) :
    ∃! M : FiniteHorizonMeanPath T,
      IsBoundedNonnegativeMeanPath M B ∧
      IsMeanCharacteristicEquation hT initial hazard rho m M := by
  let F := boundedMeanUpdateOfIntegrable hT initial hazard hinitial hinitialNonneg
    hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
    hhazardBound hinvariant
  obtain ⟨M, hMfixed, hMunique⟩ :=
    exists_unique_boundedMeanUpdateOfIntegrable_fixedPoint hT hinitial
      hinitialNonneg hinitialNegative hinitialMass hhazardContinuous
      B rho H m hB hrho hm hhazardBound hinvariant hcontract
  refine ⟨M.1, ⟨M.2, ?_⟩, ?_⟩
  · intro t
    have heval := congrArg (fun N : BoundedMeanPath T B => N.1 t) hMfixed
    exact heval
  · intro N hN
    let N' : BoundedMeanPath T B := ⟨N, hN.1⟩
    have hNfixed : Function.IsFixedPt F N' := by
      apply Subtype.ext
      ext t
      exact hN.2 t
    have heq : N' = M := hMunique N' hNfixed
    exact congrArg Subtype.val heq

/-- Restriction of the characteristic update to its invariant bounded region. -/
noncomputable def boundedMeanUpdate {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B) :
    BoundedMeanPath T B → BoundedMeanPath T B := fun M ↦
  ⟨finiteHorizonMeanUpdate hT initial hazard hinitial hinitialCompact
      hhazardContinuous rho m M.1,
    fun t ↦ meanCharacteristicUpdate_preserves_bounds hT hinitial hinitialCompact
      hinitialNonneg hinitialNegative hinitialMass hhazardContinuous m hrho hm M.2
      hhazardBound hinvariant t.property⟩

@[simp] theorem boundedMeanUpdate_coe {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    (M : BoundedMeanPath T B) :
    (boundedMeanUpdate hT initial hazard hinitial hinitialCompact hinitialNonneg
      hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
      hhazardBound hinvariant M).1 =
      finiteHorizonMeanUpdate hT initial hazard hinitial hinitialCompact
        hhazardContinuous rho m M.1 := rfl

theorem boundedMeanUpdate_contracting {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ}
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient T B rho H m < 1) :
    ContractingWith
      (⟨meanUpdateContractionCoefficient T B rho H m,
        meanUpdateContractionCoefficient_nonneg m hT
          hB
          hrho ((hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
            (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2)⟩ : NNReal)
      (boundedMeanUpdate hT initial hazard hinitial hinitialCompact hinitialNonneg
        hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
        hhazardBound hinvariant) := by
  have hH : 0 ≤ H := (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  let q : ℝ := meanUpdateContractionCoefficient T B rho H m
  have hq0 : 0 ≤ q := meanUpdateContractionCoefficient_nonneg m hT hB hrho hH
  let K : NNReal := ⟨q, hq0⟩
  change ContractingWith K _
  constructor
  · exact_mod_cast hcontract
  · apply LipschitzWith.of_dist_le_mul
    intro M N
    change dist
      (finiteHorizonMeanUpdate hT initial hazard hinitial hinitialCompact
        hhazardContinuous rho m M.1)
      (finiteHorizonMeanUpdate hT initial hazard hinitial hinitialCompact
        hhazardContinuous rho m N.1) ≤ (K : ℝ) * dist M N
    simpa [K, q] using
      (dist_finiteHorizonMeanUpdate_le hT hinitial hinitialCompact
        hinitialNonneg hinitialNegative hinitialMass hhazardContinuous m hrho hm
        M.2 N.2 hhazardBound)

theorem exists_unique_boundedMeanUpdate_fixedPoint {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ}
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient T B rho H m < 1) :
    ∃! M : BoundedMeanPath T B,
      Function.IsFixedPt
        (boundedMeanUpdate hT initial hazard hinitial hinitialCompact hinitialNonneg
          hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
          hhazardBound hinvariant) M := by
  let zeroMean : FiniteHorizonMeanPath T := 0
  have hzero : IsBoundedNonnegativeMeanPath zeroMean B := by
    intro t
    exact ⟨by simp [zeroMean], by simpa [zeroMean] using hB⟩
  let zeroBounded : BoundedMeanPath T B := ⟨zeroMean, hzero⟩
  letI : Nonempty (BoundedMeanPath T B) := ⟨zeroBounded⟩
  have hc := boundedMeanUpdate_contracting hT hinitial hinitialCompact
    hinitialNonneg hinitialNegative hinitialMass hhazardContinuous B rho H m hB hrho hm
    hhazardBound hinvariant hcontract
  let F := boundedMeanUpdate hT initial hazard hinitial hinitialCompact hinitialNonneg
    hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
    hhazardBound hinvariant
  refine ⟨ContractingWith.fixedPoint F hc, hc.fixedPoint_isFixedPt, ?_⟩
  intro M hM
  exact hc.fixedPoint_unique hM

theorem exists_unique_meanCharacteristicFixedPoint {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ}
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient T B rho H m < 1) :
    ∃! M : FiniteHorizonMeanPath T,
      IsBoundedNonnegativeMeanPath M B ∧
      IsMeanCharacteristicFixedPoint hT initial hazard hinitial hinitialCompact
        hhazardContinuous rho m M := by
  let F := boundedMeanUpdate hT initial hazard hinitial hinitialCompact hinitialNonneg
    hinitialNegative hinitialMass hhazardContinuous B rho H m hrho hm
    hhazardBound hinvariant
  obtain ⟨M, hMfixed, hMunique⟩ := exists_unique_boundedMeanUpdate_fixedPoint hT
    hinitial hinitialCompact hinitialNonneg hinitialNegative hinitialMass
    hhazardContinuous B rho H m hB hrho hm hhazardBound hinvariant hcontract
  refine ⟨M.1, ⟨M.2, ?_⟩, ?_⟩
  · exact congrArg Subtype.val hMfixed
  · intro N hN
    let N' : BoundedMeanPath T B := ⟨N, hN.1⟩
    have hNfixed : Function.IsFixedPt F N' := by
      apply Subtype.ext
      exact hN.2
    have heq : N' = M := hMunique N' hNfixed
    exact congrArg Subtype.val heq

/-! ## Identification with the characteristic density -/

/-- Translation of a half-line set integral. -/
theorem integral_Ici_add_right (f : ℝ → ℝ) (t : ℝ) :
    (∫ a in Set.Ici t, f a) = ∫ x in Set.Ici (0 : ℝ), f (x + t) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight t
  have hp : MeasurePreserving e volume volume := by
    simpa [e, MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right volume t)
  have hchange := hp.integral_comp'
    (fun a : ℝ ↦ (Set.Ici t).indicator f a)
  rw [show (e : ℝ → ℝ) = fun x ↦ x + t by
    exact MeasurableEquiv.coe_addRight t] at hchange
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  rw [← hchange]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    by_cases hx : 0 ≤ x
    · simp [Set.indicator_of_mem, hx, show t ≤ x + t by linarith]
    · have hxt : ¬ t ≤ x + t := by linarith
      simp [Set.indicator_of_notMem, hx, hxt]

/-- Characteristic density generated by a continuous candidate mean path. -/
noncomputable def densityFromMeanPath {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) : ℝ → ℝ → ℝ :=
  characteristicDensity initial (meanPathFlux hT M rho m)
    (meanPathFeedback hT M rho m) hazard

theorem old_bareMean_branch_eq {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    {t : ℝ} (_ht : 0 ≤ t) :
    (∫ a in Set.Ici t, hazard a * densityFromMeanPath hT initial hazard M rho m a t) =
      oldMeanContribution hT initial hazard M rho m t := by
  calc
    (∫ a in Set.Ici t, hazard a * densityFromMeanPath hT initial hazard M rho m a t) =
        ∫ x in Set.Ici (0 : ℝ),
          hazard (x + t) * densityFromMeanPath hT initial hazard M rho m (x + t) t :=
      integral_Ici_add_right
        (fun a ↦ hazard a * densityFromMeanPath hT initial hazard M rho m a t) t
    _ = ∫ x in Set.Ici (0 : ℝ), hazard (x + t) * initial x *
          Real.exp (-(∫ s in (0 : ℝ)..t,
            meanPathFeedback hT M rho m s * hazard (x + s))) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rw [densityFromMeanPath,
        characteristicDensity_old_ray initial (meanPathFlux hT M rho m)
          (meanPathFeedback hT M rho m) hazard x t (Set.mem_Ici.mp hx)]
      simp [oldCharacteristic, oldKilling]
      ring
    _ = ∫ x : ℝ, hazard (x + t) * initial x *
          Real.exp (-(∫ s in (0 : ℝ)..t,
            meanPathFeedback hT M rho m s * hazard (x + s))) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxneg : x < 0 := lt_of_not_ge (fun hx0 ↦ hx (Set.mem_Ici.mpr hx0))
      simp [hinitialNegative x hxneg]
    _ = oldMeanContribution hT initial hazard M rho m t := rfl

theorem newborn_bareMean_branch_eq {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ a in Set.Ioc (0 : ℝ) t,
      hazard a * densityFromMeanPath hT initial hazard M rho m a t) =
      newbornMeanContribution hT hazard M rho m t := by
  rw [newbornMeanContribution, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  unfold densityFromMeanPath characteristicDensity newbornCharacteristic newbornKilling
  rw [if_neg (not_le.mpr ha.2)]
  ring

/-- Taking the bare hazard mean of the assembled characteristic density gives
exactly the scalar Volterra update. -/
theorem bareMean_densityFromMeanPath_eq_update {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    bareMean hazard (densityFromMeanPath hT initial hazard M rho m) t =
      meanCharacteristicUpdate hT initial hazard M rho m t := by
  let f : ℝ → ℝ := fun a ↦
    hazard a * densityFromMeanPath hT initial hazard M rho m a t
  let oldf : ℝ → ℝ := fun a ↦ hazard a * initial (a - t) *
    Real.exp (-(∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (a - t + s)))
  have hkold : Continuous (fun a : ℝ ↦ ∫ s in (0 : ℝ)..t,
      meanPathFeedback hT M rho m s * hazard (a - t + s)) := by
    exact (continuous_oldKillingKernel hT hazard hhazard M rho m).comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)
  have holdcont : Continuous oldf := by
    exact ((hhazard.mul (hinitial.comp (continuous_id.sub continuous_const))).mul
      (Real.continuous_exp.comp hkold.neg))
  have holdcompact : HasCompactSupport oldf := by
    apply (hinitialCompact.comp_homeomorph (Homeomorph.subRight t)).mono
    intro a ha
    rw [Function.mem_support] at ha ⊢
    intro hzero
    have hinitialZero : initial (a - t) = 0 := by simpa using hzero
    exact ha (by simp [oldf, hinitialZero])
  have holdint : IntegrableOn f (Set.Ici t) := by
    have hbase : Integrable oldf :=
      holdcont.integrable_of_hasCompactSupport holdcompact
    apply hbase.integrableOn.congr_fun _ measurableSet_Ici
    intro a ha
    simp only [f, oldf]
    unfold densityFromMeanPath characteristicDensity oldCharacteristic oldKilling
    rw [if_pos (Set.mem_Ici.mp ha)]
    ring
  have hinner : Continuous (fun a : ℝ ↦ ∫ s in (0 : ℝ)..a,
      meanPathFeedback hT M rho m (t - a + s) * hazard s) := by
    have hintegrand : Continuous (Function.uncurry
        (fun birth : ℝ ↦ fun s ↦
          meanPathFeedback hT M rho m (birth + s) * hazard s)) := by
      exact ((continuous_meanPathFeedback hT M rho m).comp
        (continuous_fst.add continuous_snd)).mul (hhazard.comp continuous_snd)
    have hbase : Continuous (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.2,
        meanPathFeedback hT M rho m (q.1 + s) * hazard s) := by
      simpa only using
        (intervalIntegral.continuous_parametric_primitive_of_continuous
          (μ := volume) hintegrand)
    exact hbase.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  let newbornf : ℝ → ℝ := fun a ↦ hazard a *
    meanPathFlux hT M rho m (t - a) *
      Real.exp (-(∫ s in (0 : ℝ)..a,
        meanPathFeedback hT M rho m (t - a + s) * hazard s))
  have hnewcont : Continuous newbornf := by
    exact ((hhazard.mul ((continuous_meanPathFlux hT M rho m).comp
      (continuous_const.sub continuous_id))).mul
        (Real.continuous_exp.comp hinner.neg))
  have hnewint : IntegrableOn f (Set.Ioo (0 : ℝ) t) := by
    have hbase : IntegrableOn newbornf (Set.Icc (0 : ℝ) t) :=
      (hnewcont.continuousOn.integrableOn_compact isCompact_Icc)
    apply (hbase.mono_set Set.Ioo_subset_Icc_self).congr_fun _ measurableSet_Ioo
    intro a ha
    simp only [f, newbornf]
    unfold densityFromMeanPath characteristicDensity newbornCharacteristic newbornKilling
    rw [if_neg (not_le.mpr ha.2)]
    ring
  by_cases ht0 : t = 0
  · subst t
    rw [bareMean,
      old_bareMean_branch_eq hT initial hazard hinitialNegative M rho m (le_refl 0)]
    simp [meanCharacteristicUpdate, newbornMeanContribution]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [bareMean, integral_Ici_eq_integral_Ioi,
      ← Set.Ioo_union_Ici_eq_Ioi htpos,
      setIntegral_union]
    · rw [← integral_Ioc_eq_integral_Ioo,
        newborn_bareMean_branch_eq hT initial hazard M rho m ht,
        old_bareMean_branch_eq hT initial hazard hinitialNegative M rho m ht]
      simp only [meanCharacteristicUpdate]
      ring
    · rw [Set.disjoint_left]
      intro a ha hta
      exact (not_lt_of_ge hta ha.2)
    · exact measurableSet_Ici
    · exact hnewint
    · exact holdint

/-- On the fixed-point interval, the scalar fixed point is the actual bare
hazard mean of its characteristic density. -/
theorem bareMean_densityFromMeanPath_eq_fixedPoint {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    bareMean hazard (densityFromMeanPath hT initial hazard M rho m) t =
      extendMeanPath hT M t := by
  rw [bareMean_densityFromMeanPath_eq_update hT initial hazard hinitial
    hinitialCompact hinitialNegative hhazard M rho m ht.1]
  have heval := congrArg (fun N : FiniteHorizonMeanPath T ↦ N ⟨t, ht⟩) hfixed
  simpa [finiteHorizonMeanUpdate_apply, extendMeanPath_apply_of_mem hT M ht] using heval

/-- Finite-horizon characteristic (mild) solution of the closed nonlinear age
equation.  The witness `M` is required to be both the Volterra fixed point and
the actual hazard mean of the displayed density, so this predicate contains no
supplied closure law. -/
def IsFiniteHorizonNonlinearMildSolution {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (B rho : ℝ) (m : ℕ) (density : ℝ → ℝ → ℝ) : Prop :=
  ∃ M : FiniteHorizonMeanPath T,
    IsBoundedNonnegativeMeanPath M B ∧
    IsMeanCharacteristicFixedPoint hT initial hazard hinitial hinitialCompact
      hhazard rho m M ∧
    density = densityFromMeanPath hT initial hazard M rho m ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, bareMean hazard density t = extendMeanPath hT M t

/-- The bounded-hazard characteristic construction gives a unique nonlinear
mild density on a sufficiently short finite horizon. -/
theorem exists_unique_finiteHorizonNonlinearMildSolution {T : ℝ} (hT : 0 ≤ T)
    {initial hazard : ℝ → ℝ}
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient T B rho H m < 1) :
    ∃! density : ℝ → ℝ → ℝ,
      IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
        hinitialCompact hhazardContinuous B rho m density := by
  obtain ⟨M, hM, hMunique⟩ := exists_unique_meanCharacteristicFixedPoint hT
    hinitial hinitialCompact hinitialNonneg hinitialNegative hinitialMass
    hhazardContinuous B rho H m hB hrho hm hhazardBound hinvariant hcontract
  let density := densityFromMeanPath hT initial hazard M rho m
  refine ⟨density, ?_, ?_⟩
  · refine ⟨M, hM.1, hM.2, rfl, ?_⟩
    intro t ht
    exact bareMean_densityFromMeanPath_eq_fixedPoint hT initial hazard hinitial
      hinitialCompact hinitialNegative hhazardContinuous M rho m hM.2 ht
  · intro candidate hcandidate
    obtain ⟨N, hNbound, hNfixed, hdensity, hclosure⟩ := hcandidate
    have hNM : N = M := hMunique N ⟨hNbound, hNfixed⟩
    rw [hdensity, hNM]

/-- For every bounded-hazard parameter set there is a genuinely positive
horizon on which the explicit invariant-ball and contraction inequalities
hold.  Thus the numerical hypotheses of the local Banach theorem are not an
additional model assumption. -/
theorem exists_positive_local_horizon (H rho : ℝ) (m : ℕ) :
    ∃ T : ℝ, 0 < T ∧
      H + T * H * maxRenewalFlux (H + 1) rho m ≤ H + 1 ∧
      meanUpdateContractionCoefficient T (H + 1) rho H m < 1 := by
  let f : ℝ → ℝ := fun T ↦
    H + T * H * maxRenewalFlux (H + 1) rho m
  let g : ℝ → ℝ := fun T ↦
    meanUpdateContractionCoefficient T (H + 1) rho H m
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hg : Continuous g := by
    dsimp [g]
    unfold meanUpdateContractionCoefficient
    fun_prop
  have hf0 : f 0 < H + 1 := by simp [f]
  have hg0 : g 0 < 1 := by simp [g, meanUpdateContractionCoefficient]
  have hev : ∀ᶠ T in 𝓝 (0 : ℝ), f T < H + 1 ∧ g T < 1 :=
    (hf.continuousAt.eventually_lt continuousAt_const hf0).and
      (hg.continuousAt.eventually_lt continuousAt_const hg0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  let T : ℝ := ε / 2
  have hT : 0 < T := by dsimp [T]; linarith
  have hTball : T ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [T]
    rw [sub_zero, abs_of_pos (by linarith : 0 < ε / 2)]
    linarith
  have hfg := hball hTball
  exact ⟨T, hT, hfg.1.le, hfg.2⟩

/-- Unconditional local nonlinear well-posedness for bounded continuous
hazards: Lean constructs a positive horizon and the unique mild solution on
that horizon. -/
theorem exists_local_finiteHorizonNonlinearMildSolution
    {initial hazard : ℝ → ℝ}
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazardContinuous : Continuous hazard)
    (rho H : ℝ) (m : ℕ) (hH : 0 ≤ H) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ a ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard a ∧ hazard a ≤ H) :
    ∃ T : ℝ, ∃ hT0 : 0 ≤ T, 0 < T ∧ ∃! density : ℝ → ℝ → ℝ,
      IsFiniteHorizonNonlinearMildSolution hT0 initial hazard hinitial
        hinitialCompact hhazardContinuous (H + 1) rho m density := by
  obtain ⟨T, hT, hinvariant, hcontract⟩ :=
    exists_positive_local_horizon H rho m
  refine ⟨T, hT.le, hT, ?_⟩
  exact exists_unique_finiteHorizonNonlinearMildSolution hT.le hinitial
    hinitialCompact hinitialNonneg hinitialNegative hinitialMass
    hhazardContinuous (H + 1) rho H m (by linarith) hrho hm
    hhazardBound hinvariant hcontract

/-- The unique mild solution has the exact transport, initial, boundary, and
nonlinear closure semantics on its construction horizon. -/
theorem finiteHorizonNonlinearMildSolution_semantics {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (B rho : ℝ) (m : ℕ) (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
      hinitialCompact hhazard B rho m density) :
    ∃ M : FiniteHorizonMeanPath T,
      IsBoundedNonnegativeMeanPath M B ∧
      SatisfiesCharacteristicTransport density (meanPathFeedback hT M rho m) hazard ∧
      (∀ a, 0 ≤ a → density a 0 = initial a) ∧
      (∀ t, 0 < t → density 0 t = meanPathFlux hT M rho m t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        bareMean hazard density t = extendMeanPath hT M t ∧
        feedback hazard density rho m t = meanPathFeedback hT M rho m t ∧
        renewalFlux hazard density rho m t = meanPathFlux hT M rho m t) := by
  obtain ⟨M, hMbound, hMfixed, hdensity, hmean⟩ := hsolution
  refine ⟨M, hMbound, ?_, ?_, ?_, ?_⟩
  · rw [hdensity]
    exact characteristicDensity_satisfiesCharacteristicTransport initial
      (meanPathFlux hT M rho m) (meanPathFeedback hT M rho m) hazard
      (continuous_meanPathFeedback hT M rho m) hhazard
  · intro a ha
    rw [hdensity]
    exact characteristicDensity_initial initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard a ha
  · intro t ht
    rw [hdensity]
    exact characteristicDensity_boundary initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard t ht
  · intro t ht
    have hmeanAt := hmean t ht
    refine ⟨hmeanAt, ?_, ?_⟩
    · simp only [feedback, meanPathFeedback, hmeanAt]
    · simp only [renewalFlux, meanPathFlux, hmeanAt]
      rw [show feedback hazard density rho m t = meanPathFeedback hT M rho m t by
        simp only [feedback, meanPathFeedback, hmeanAt]]

/-- Integrated transport equation along every characteristic issued from the
initial line.  This is the mild (one-dimensional weak) form of the interior
age equation and requires no derivative of the initial density. -/
theorem finiteHorizonMildSolution_old_integral_equation {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (B rho : ℝ) (m : ℕ) (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
      hinitialCompact hhazard B rho m density)
    (x t : ℝ) (hx : 0 ≤ x) :
    density (x + t) t = initial x -
      ∫ s in (0 : ℝ)..t,
        meanPathFeedback hT hsolution.choose rho m s * hazard (x + s) *
          density (x + s) s := by
  let M := hsolution.choose
  have hdensity : density = densityFromMeanPath hT initial hazard M rho m :=
    hsolution.choose_spec.2.2.1
  have htransport : SatisfiesCharacteristicTransport density
      (meanPathFeedback hT M rho m) hazard := by
    rw [hdensity]
    exact characteristicDensity_satisfiesCharacteristicTransport initial
      (meanPathFlux hT M rho m) (meanPathFeedback hT M rho m) hazard
      (continuous_meanPathFeedback hT M rho m) hhazard
  let g : ℝ → ℝ := fun s ↦ meanPathFeedback hT M rho m s * hazard (x + s) *
    density (x + s) s
  have hderiv : ∀ s, HasDerivAt (fun u ↦ density (x + u) u) (-g s) s := by
    intro s
    change HasDerivAt (fun s ↦ density (x + s) s)
      (-(meanPathFeedback hT M rho m s * hazard (x + s) * density (x + s) s)) s
    convert htransport.1 x s hx using 1
    ring
  have hgcont : Continuous g := by
    have hdensityRay : Continuous (fun s ↦ density (x + s) s) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt
    exact ((continuous_meanPathFeedback hT M rho m).mul
      (hhazard.comp (continuous_const.add continuous_id))).mul hdensityRay
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv s) (hgcont.neg.intervalIntegrable 0 t)
  have hinitialAt : density x 0 = initial x := by
    rw [hdensity]
    exact characteristicDensity_initial initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard x hx
  rw [intervalIntegral.integral_neg] at hfund
  dsimp [g] at hfund ⊢
  rw [show x + 0 = x by ring, hinitialAt] at hfund
  linarith

/-- Integrated transport equation along every reset-born characteristic. -/
theorem finiteHorizonMildSolution_newborn_integral_equation {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (B rho : ℝ) (m : ℕ) (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
      hinitialCompact hhazard B rho m density)
    (birth age : ℝ) (hbirth : 0 < birth) :
    density age (birth + age) = meanPathFlux hT hsolution.choose rho m birth -
      ∫ s in (0 : ℝ)..age,
        meanPathFeedback hT hsolution.choose rho m (birth + s) * hazard s *
          density s (birth + s) := by
  let M := hsolution.choose
  have hdensity : density = densityFromMeanPath hT initial hazard M rho m :=
    hsolution.choose_spec.2.2.1
  have htransport : SatisfiesCharacteristicTransport density
      (meanPathFeedback hT M rho m) hazard := by
    rw [hdensity]
    exact characteristicDensity_satisfiesCharacteristicTransport initial
      (meanPathFlux hT M rho m) (meanPathFeedback hT M rho m) hazard
      (continuous_meanPathFeedback hT M rho m) hhazard
  let g : ℝ → ℝ := fun s ↦ meanPathFeedback hT M rho m (birth + s) * hazard s *
    density s (birth + s)
  have hderiv : ∀ s, HasDerivAt (fun u ↦ density u (birth + u)) (-g s) s := by
    intro s
    change HasDerivAt (fun s ↦ density s (birth + s))
      (-(meanPathFeedback hT M rho m (birth + s) * hazard s *
        density s (birth + s))) s
    convert htransport.2 birth s hbirth using 1
    ring
  have hgcont : Continuous g := by
    have hdensityRay : Continuous (fun s ↦ density s (birth + s)) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt
    exact (((continuous_meanPathFeedback hT M rho m).comp
      (continuous_const.add continuous_id)).mul hhazard).mul hdensityRay
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv s) (hgcont.neg.intervalIntegrable 0 age)
  have hboundary : density 0 birth = meanPathFlux hT M rho m birth := by
    rw [hdensity]
    exact characteristicDensity_boundary initial (meanPathFlux hT M rho m)
      (meanPathFeedback hT M rho m) hazard birth hbirth
  rw [intervalIntegral.integral_neg] at hfund
  dsimp [g] at hfund ⊢
  rw [add_zero, hboundary] at hfund
  linarith

end

end Renewal.AgePDE
