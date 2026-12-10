import Renewal.AgePDEWeak

/-!
# Causality and continuation for the nonlinear age equation

The finite-horizon characteristic map is Volterra: its value at time `t`
depends only on the candidate mean path up to `t`.  This file isolates that
causality property, which is the key input for extending the local fixed point
one time slab at a time.
-/

open Set MeasureTheory

namespace Renewal.AgePDE

noncomputable section

/-- Two finite-horizon mean paths agree through physical time `τ`. -/
def MeanPathsAgreeUpTo {T : ℝ} (hT : 0 ≤ T)
    (M N : FiniteHorizonMeanPath T) (τ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) τ, extendMeanPath hT M t = extendMeanPath hT N t

theorem meanPathFeedback_eq_of_agreeUpTo {T : ℝ} (hT : 0 ≤ T)
    (M N : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) (τ t : ℝ)
    (hagree : MeanPathsAgreeUpTo hT M N τ) (ht : t ∈ Set.Icc (0 : ℝ) τ) :
    meanPathFeedback hT M rho m t = meanPathFeedback hT N rho m t := by
  unfold meanPathFeedback
  rw [hagree t ht]

theorem meanPathFlux_eq_of_agreeUpTo {T : ℝ} (hT : 0 ≤ T)
    (M N : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) (τ t : ℝ)
    (hagree : MeanPathsAgreeUpTo hT M N τ) (ht : t ∈ Set.Icc (0 : ℝ) τ) :
    meanPathFlux hT M rho m t = meanPathFlux hT N rho m t := by
  unfold meanPathFlux
  rw [meanPathFeedback_eq_of_agreeUpTo hT M N rho m τ t hagree ht,
    hagree t ht]

theorem oldMeanPathKilling_eq_of_agreeUpTo {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M N : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (τ x t : ℝ)
    (hagree : MeanPathsAgreeUpTo hT M N τ)
    (ht : t ∈ Set.Icc (0 : ℝ) τ) :
    oldMeanPathKilling hT hazard M rho m x t =
      oldMeanPathKilling hT hazard N rho m x t := by
  unfold oldMeanPathKilling
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht.1] at hs
  change meanPathFeedback hT M rho m s * hazard (x + s) =
    meanPathFeedback hT N rho m s * hazard (x + s)
  rw [meanPathFeedback_eq_of_agreeUpTo hT M N rho m τ s hagree
    ⟨hs.1, hs.2.trans ht.2⟩]

theorem newbornMeanPathKilling_eq_of_agreeUpTo {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M N : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (τ birth age : ℝ)
    (hagree : MeanPathsAgreeUpTo hT M N τ)
    (hbirth : 0 ≤ birth) (hage : 0 ≤ age) (hend : birth + age ≤ τ) :
    newbornMeanPathKilling hT hazard M rho m birth age =
      newbornMeanPathKilling hT hazard N rho m birth age := by
  unfold newbornMeanPathKilling
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le hage] at hs
  change meanPathFeedback hT M rho m (birth + s) * hazard s =
    meanPathFeedback hT N rho m (birth + s) * hazard s
  rw [meanPathFeedback_eq_of_agreeUpTo hT M N rho m τ (birth + s) hagree
    ⟨add_nonneg hbirth hs.1, by linarith [hs.2, hend]⟩]

theorem oldMeanContribution_eq_of_agreeUpTo {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M N : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (τ t : ℝ)
    (hagree : MeanPathsAgreeUpTo hT M N τ)
    (ht : t ∈ Set.Icc (0 : ℝ) τ) :
    oldMeanContribution hT initial hazard M rho m t =
      oldMeanContribution hT initial hazard N rho m t := by
  unfold oldMeanContribution
  apply integral_congr_ae
  filter_upwards with x
  rw [show (∫ s in (0 : ℝ)..t,
        meanPathFeedback hT M rho m s * hazard (x + s)) =
      ∫ s in (0 : ℝ)..t,
        meanPathFeedback hT N rho m s * hazard (x + s) by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    change meanPathFeedback hT M rho m s * hazard (x + s) =
      meanPathFeedback hT N rho m s * hazard (x + s)
    rw [meanPathFeedback_eq_of_agreeUpTo hT M N rho m τ s hagree
      ⟨hs.1, hs.2.trans ht.2⟩]]

theorem newbornMeanContribution_eq_of_agreeUpTo {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M N : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (τ t : ℝ)
    (hagree : MeanPathsAgreeUpTo hT M N τ)
    (ht : t ∈ Set.Icc (0 : ℝ) τ) :
    newbornMeanContribution hT hazard M rho m t =
      newbornMeanContribution hT hazard N rho m t := by
  unfold newbornMeanContribution
  apply intervalIntegral.integral_congr
  intro age hage
  rw [Set.uIcc_of_le ht.1] at hage
  have hbirth : 0 ≤ t - age := sub_nonneg.mpr hage.2
  have hbirthLe : t - age ≤ τ := (sub_le_self t hage.1).trans ht.2
  have hflux := meanPathFlux_eq_of_agreeUpTo hT M N rho m τ (t - age)
    hagree ⟨hbirth, hbirthLe⟩
  have hkilling := newbornMeanPathKilling_eq_of_agreeUpTo hT hazard M N rho m τ
    (t - age) age hagree hbirth hage.1 (by linarith [ht.2])
  change hazard age * meanPathFlux hT M rho m (t - age) *
      Real.exp (-newbornMeanPathKilling hT hazard M rho m (t - age) age) =
    hazard age * meanPathFlux hT N rho m (t - age) *
      Real.exp (-newbornMeanPathKilling hT hazard N rho m (t - age) age)
  rw [hflux, hkilling]

/-- The scalar characteristic update is causal: changing a candidate mean
path after `τ` cannot change the update at any time at or before `τ`. -/
theorem meanCharacteristicUpdate_eq_of_agreeUpTo {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M N : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (τ t : ℝ)
    (hagree : MeanPathsAgreeUpTo hT M N τ)
    (ht : t ∈ Set.Icc (0 : ℝ) τ) :
    meanCharacteristicUpdate hT initial hazard M rho m t =
      meanCharacteristicUpdate hT initial hazard N rho m t := by
  unfold meanCharacteristicUpdate
  rw [oldMeanContribution_eq_of_agreeUpTo hT initial hazard M N rho m τ t hagree ht,
    newbornMeanContribution_eq_of_agreeUpTo hT hazard M N rho m τ t hagree ht]

/-! ## Compatibility across horizons -/

/-- Restrict a continuous mean path from `[0,T]` to `[0,S]`. -/
noncomputable def restrictMeanPath {S T : ℝ} (_hS : 0 ≤ S) (hST : S ≤ T)
    (M : FiniteHorizonMeanPath T) : FiniteHorizonMeanPath S := by
  refine ⟨fun t => M ⟨t.1, ⟨t.2.1, t.2.2.trans hST⟩⟩, ?_⟩
  exact M.continuous.comp (continuous_subtype_val.subtype_mk _)

@[simp] theorem restrictMeanPath_apply {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T)
    (M : FiniteHorizonMeanPath T) (t : Set.Icc (0 : ℝ) S) :
    restrictMeanPath hS hST M t = M ⟨t.1, ⟨t.2.1, t.2.2.trans hST⟩⟩ := rfl

theorem extend_restrictMeanPath_eq {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hST : S ≤ T) (M : FiniteHorizonMeanPath T) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) S) :
    extendMeanPath hS (restrictMeanPath hS hST M) t = extendMeanPath hT M t := by
  rw [extendMeanPath_apply_of_mem hS (restrictMeanPath hS hST M) ht,
    extendMeanPath_apply_of_mem hT M ⟨ht.1, ht.2.trans hST⟩]
  rfl

theorem meanPathFeedback_restrictMeanPath {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) S) :
    meanPathFeedback hS (restrictMeanPath hS hST M) rho m t =
      meanPathFeedback hT M rho m t := by
  unfold meanPathFeedback
  rw [extend_restrictMeanPath_eq hS hT hST M ht]

theorem meanPathFlux_restrictMeanPath {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) S) :
    meanPathFlux hS (restrictMeanPath hS hST M) rho m t =
      meanPathFlux hT M rho m t := by
  unfold meanPathFlux
  rw [meanPathFeedback_restrictMeanPath hS hT hST M rho m ht,
    extend_restrictMeanPath_eq hS hT hST M ht]

theorem oldMeanContribution_restrictMeanPath {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) S) :
    oldMeanContribution hS initial hazard (restrictMeanPath hS hST M) rho m t =
      oldMeanContribution hT initial hazard M rho m t := by
  unfold oldMeanContribution
  apply integral_congr_ae
  filter_upwards with x
  congr 3
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht.1] at hs
  change meanPathFeedback hS (restrictMeanPath hS hST M) rho m s *
      hazard (x + s) = meanPathFeedback hT M rho m s * hazard (x + s)
  rw [meanPathFeedback_restrictMeanPath hS hT hST M rho m
    ⟨hs.1, hs.2.trans ht.2⟩]

theorem newbornMeanContribution_restrictMeanPath {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) S) :
    newbornMeanContribution hS hazard (restrictMeanPath hS hST M) rho m t =
      newbornMeanContribution hT hazard M rho m t := by
  unfold newbornMeanContribution
  apply intervalIntegral.integral_congr
  intro age hage
  rw [Set.uIcc_of_le ht.1] at hage
  have hbirth : t - age ∈ Set.Icc (0 : ℝ) S :=
    ⟨sub_nonneg.mpr hage.2, (sub_le_self t hage.1).trans ht.2⟩
  have hflux := meanPathFlux_restrictMeanPath hS hT hST M rho m hbirth
  have hkilling :
      (∫ s in (0 : ℝ)..age,
        meanPathFeedback hS (restrictMeanPath hS hST M) rho m (t - age + s) *
          hazard s) =
      ∫ s in (0 : ℝ)..age,
        meanPathFeedback hT M rho m (t - age + s) * hazard s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hage.1] at hs
    have htime : t - age + s ∈ Set.Icc (0 : ℝ) S := by
      constructor <;> linarith [hs.1, hs.2, hage.2, ht.2]
    change meanPathFeedback hS (restrictMeanPath hS hST M) rho m
        (t - age + s) * hazard s =
      meanPathFeedback hT M rho m (t - age + s) * hazard s
    rw [meanPathFeedback_restrictMeanPath hS hT hST M rho m htime]
  change hazard age * meanPathFlux hS (restrictMeanPath hS hST M) rho m
      (t - age) * Real.exp (-(∫ s in (0 : ℝ)..age,
        meanPathFeedback hS (restrictMeanPath hS hST M) rho m
          (t - age + s) * hazard s)) =
    hazard age * meanPathFlux hT M rho m (t - age) *
      Real.exp (-(∫ s in (0 : ℝ)..age,
        meanPathFeedback hT M rho m (t - age + s) * hazard s))
  rw [hflux, hkilling]

theorem meanCharacteristicUpdate_restrictMeanPath {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) S) :
    meanCharacteristicUpdate hS initial hazard (restrictMeanPath hS hST M) rho m t =
      meanCharacteristicUpdate hT initial hazard M rho m t := by
  unfold meanCharacteristicUpdate
  rw [oldMeanContribution_restrictMeanPath hS hT hST initial hazard M rho m ht,
    newbornMeanContribution_restrictMeanPath hS hT hST hazard M rho m ht]

theorem boundedNonnegative_restrictMeanPath {S T B : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) (M : FiniteHorizonMeanPath T)
    (hM : IsBoundedNonnegativeMeanPath M B) :
    IsBoundedNonnegativeMeanPath (restrictMeanPath hS hST M) B := by
  intro t
  exact hM ⟨t.1, ⟨t.2.1, t.2.2.trans hST⟩⟩

/-- A Volterra fixed point on a longer horizon restricts to a fixed point on
every shorter horizon. -/
theorem meanCharacteristicFixedPoint_restrict {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (rho : ℝ) (m : ℕ) (M : FiniteHorizonMeanPath T)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M) :
    IsMeanCharacteristicFixedPoint hS initial hazard hinitial hinitialCompact
      hhazard rho m (restrictMeanPath hS hST M) := by
  unfold IsMeanCharacteristicFixedPoint at hfixed ⊢
  ext t
  change meanCharacteristicUpdate hS initial hazard
      (restrictMeanPath hS hST M) rho m t.1 =
    restrictMeanPath hS hST M t
  rw [meanCharacteristicUpdate_restrictMeanPath hS hT hST initial hazard M
    rho m t.2]
  have heval := congrArg
    (fun N : FiniteHorizonMeanPath T =>
      N ⟨t.1, ⟨t.2.1, t.2.2.trans hST⟩⟩) hfixed
  exact heval

/-- The pointwise Volterra equation for integrable data is likewise stable
under restriction to a shorter horizon. -/
theorem meanCharacteristicEquation_restrict {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (initial hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (M : FiniteHorizonMeanPath T)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M) :
    IsMeanCharacteristicEquation hS initial hazard rho m
      (restrictMeanPath hS hST M) := by
  intro t
  rw [meanCharacteristicUpdate_restrictMeanPath hS hT hST initial hazard M
    rho m t.2]
  rw [hfixed ⟨t.1, ⟨t.2.1, t.2.2.trans hST⟩⟩]
  rfl

/-- The complete bounded fixed-point package is stable under restriction of
the construction horizon. -/
theorem boundedMeanFixedPoint_restrict {S T B : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial) (hhazard : Continuous hazard)
    (rho : ℝ) (m : ℕ) (M : FiniteHorizonMeanPath T)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M) :
    IsBoundedNonnegativeMeanPath (restrictMeanPath hS hST M) B ∧
      IsMeanCharacteristicFixedPoint hS initial hazard hinitial hinitialCompact
        hhazard rho m (restrictMeanPath hS hST M) :=
  ⟨boundedNonnegative_restrictMeanPath hS hST M hM,
    meanCharacteristicFixedPoint_restrict hS hT hST initial hazard hinitial
      hinitialCompact hhazard rho m M hfixed⟩

/-- Restricting the mean path does not alter the characteristic density on
the shorter physical time--age rectangle. -/
theorem densityFromMeanPath_restrictMeanPath {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (a t : ℝ) (ha : 0 ≤ a)
    (ht : t ∈ Set.Icc (0 : ℝ) S) :
    densityFromMeanPath hS initial hazard (restrictMeanPath hS hST M) rho m a t =
      densityFromMeanPath hT initial hazard M rho m a t := by
  unfold densityFromMeanPath characteristicDensity
  by_cases hta : t ≤ a
  · rw [if_pos hta, if_pos hta]
    unfold oldCharacteristic oldKilling
    congr 2
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    change meanPathFeedback hS (restrictMeanPath hS hST M) rho m s *
        hazard (a - t + s) =
      meanPathFeedback hT M rho m s * hazard (a - t + s)
    rw [meanPathFeedback_restrictMeanPath hS hT hST M rho m
      ⟨hs.1, hs.2.trans ht.2⟩]
  · rw [if_neg hta, if_neg hta]
    unfold newbornCharacteristic newbornKilling
    have hbirth : t - a ∈ Set.Icc (0 : ℝ) S := by
      exact ⟨sub_nonneg.mpr (le_of_not_ge hta), (sub_le_self t ha).trans ht.2⟩
    rw [meanPathFlux_restrictMeanPath hS hT hST M rho m hbirth]
    congr 2
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ha] at hs
    have htime : t - a + s ∈ Set.Icc (0 : ℝ) S := by
      constructor <;> linarith [hbirth.1, hs.1, hs.2, ht.2]
    change meanPathFeedback hS (restrictMeanPath hS hST M) rho m
        (t - a + s) * hazard s =
      meanPathFeedback hT M rho m (t - a + s) * hazard s
    rw [meanPathFeedback_restrictMeanPath hS hT hST M rho m htime]

/-- Every finite-horizon nonlinear mild solution has a canonical restriction
to a shorter horizon, and the two densities agree pointwise on the physical
shorter rectangle. -/
theorem finiteHorizonNonlinearMildSolution_restrict {S T B : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (initial hazard : ℝ → ℝ) (hinitial : Continuous initial)
    (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (rho : ℝ) (m : ℕ)
    (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard hinitial
      hinitialCompact hhazard B rho m density) :
    ∃ densityS : ℝ → ℝ → ℝ,
      IsFiniteHorizonNonlinearMildSolution hS initial hazard hinitial
        hinitialCompact hhazard B rho m densityS ∧
      ∀ a t, 0 ≤ a → t ∈ Set.Icc (0 : ℝ) S → densityS a t = density a t := by
  obtain ⟨M, hM, hfixed, hdensity, _hclosure⟩ := hsolution
  let MS : FiniteHorizonMeanPath S := restrictMeanPath hS hST M
  let densityS : ℝ → ℝ → ℝ := densityFromMeanPath hS initial hazard MS rho m
  have hMS : IsBoundedNonnegativeMeanPath MS B :=
    boundedNonnegative_restrictMeanPath hS hST M hM
  have hfixedS : IsMeanCharacteristicFixedPoint hS initial hazard hinitial
      hinitialCompact hhazard rho m MS :=
    meanCharacteristicFixedPoint_restrict hS hT hST initial hazard hinitial
      hinitialCompact hhazard rho m M hfixed
  refine ⟨densityS, ⟨MS, hMS, hfixedS, rfl, ?_⟩, ?_⟩
  · intro t ht
    exact bareMean_densityFromMeanPath_eq_fixedPoint hS initial hazard hinitial
      hinitialCompact hinitialNegative hhazard MS rho m hfixedS ht
  · intro a t ha ht
    rw [hdensity]
    exact densityFromMeanPath_restrictMeanPath hS hT hST initial hazard M rho m
      a t ha ht

/-! ## Restart-compatible local solutions -/

/-- A local nonlinear characteristic solution whose initial density is only
assumed integrable.  Besides the Volterra equation, the package records the
actual bare hazard mean and the fact that every time slice is again a
probability density. -/
def IsIntegrableFiniteHorizonNonlinearMildSolution {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (B rho : ℝ) (m : ℕ)
    (density : ℝ → ℝ → ℝ) : Prop :=
  ∃ M : FiniteHorizonMeanPath T,
    IsBoundedNonnegativeMeanPath M B ∧
    IsMeanCharacteristicEquation hT initial hazard rho m M ∧
    density = densityFromMeanPath hT initial hazard M rho m ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      bareMean hazard density t = extendMeanPath hT M t) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityDensitySlice density t

/-- Smooth-test generator moment of a closed nonlinear age density. -/
noncomputable def weakAgeGeneratorMoment (hazard : ℝ → ℝ)
    (rho : ℝ) (m : ℕ) (density : ℝ → ℝ → ℝ)
    (test test' : ℝ → ℝ) (time : ℝ) : ℝ :=
  ∫ age in Set.Ici (0 : ℝ),
    (test' age + bareMean hazard density time ^ (m - 1) /
      rho ^ (m - 1) * hazard age * (test 0 - test age)) * density age time

/-- Local well-posedness is stable under renewal restarts: continuity and
compact support of the initial slice are not required. -/
theorem exists_unique_integrableFiniteHorizonNonlinearMildSolution {T : ℝ}
    (hT : 0 ≤ T) {initial hazard : ℝ → ℝ}
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hinvariant : H + T * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient T B rho H m < 1) :
    ∃! density : ℝ → ℝ → ℝ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hT initial hazard B rho m
        density := by
  obtain ⟨M, hM, hMunique⟩ :=
    exists_unique_meanCharacteristicEquation_of_integrable hT hinitial
      hinitialNonneg hinitialNegative hinitialMass hhazard B rho H m hB hrho hm
      hhazardBound hinvariant hcontract
  let density := densityFromMeanPath hT initial hazard M rho m
  refine ⟨density, ?_, ?_⟩
  · refine ⟨M, hM.1, hM.2, rfl, ?_, ?_⟩
    · intro t ht
      exact bareMean_densityFromMeanPath_eq_equation_of_integrable hT initial
        hazard hinitial hinitialNonneg hinitialNegative hhazard M B rho H m
        hrho hM.1 hhazardBound hM.2 ht
    · intro t ht
      exact densityFromMeanPath_isProbabilityDensitySlice_of_integrable hT
        initial hazard hinitial hinitialNonneg hinitialNegative hinitialMass
        hhazard M B rho H m hrho hM.1 hhazardBound hM.2 ht
  · intro candidate hcandidate
    obtain ⟨N, hNbound, hNeq, hdensity, _hclosure, _hslices⟩ := hcandidate
    have hNM : N = M := hMunique N ⟨hNbound, hNeq⟩
    rw [hdensity, hNM]

/-- Every restart-compatible local mild solution satisfies the smooth
compact-test weak generator identity on its whole slab. -/
theorem integrableFiniteHorizonNonlinearMildSolution_weak_generator_identity
    {T : ℝ} (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (density : ℝ → ℝ → ℝ)
    (hsolution : IsIntegrableFiniteHorizonNonlinearMildSolution hT
      initial hazard B rho m density)
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test')
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ age in Set.Ici (0 : ℝ), test age * density age t) =
      (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
        ∫ time in (0 : ℝ)..t,
          weakAgeGeneratorMoment hazard rho m density test test' time := by
  obtain ⟨M, hM, hfixed, hdensity, hclosure, _hslices⟩ := hsolution
  subst density
  have hweak := densityFromMeanPath_weak_generator_identity_of_integrable hT
    initial hazard hinitial hinitialNonneg hinitialNegative hhazard M B rho H m
    hrho hM hhazardBound hfixed test test' htest htestCompact htest'Continuous
    htest'Compact ht
  rw [hweak]
  congr 1
  apply intervalIntegral.integral_congr
  intro time htime
  have htime' : time ∈ Set.Icc (0 : ℝ) t := by
    simpa [Set.uIcc_of_le ht.1] using htime
  have htimeT : time ∈ Set.Icc (0 : ℝ) T :=
    ⟨htime'.1, htime'.2.trans ht.2⟩
  have hmean := hclosure time htimeT
  apply setIntegral_congr_fun measurableSet_Ici
  intro age hage
  rw [hmean]
  unfold meanPathFeedback
  ring

/-- Physical zero-extension of a time slice, used as the initial density on
the next continuation slab. -/
noncomputable def physicalAgeSlice (density : ℝ → ℝ → ℝ) (time : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ici (0 : ℝ)) (fun age => density age time)

theorem physicalAgeSlice_integrable {density : ℝ → ℝ → ℝ} {time : ℝ}
    (hslice : IsProbabilityDensitySlice density time) :
    Integrable (physicalAgeSlice density time) := by
  rw [physicalAgeSlice, integrable_indicator_iff measurableSet_Ici]
  exact hslice.1

theorem physicalAgeSlice_nonneg {density : ℝ → ℝ → ℝ} {time age : ℝ}
    (hslice : IsProbabilityDensitySlice density time) :
    0 ≤ physicalAgeSlice density time age := by
  by_cases hage : age ∈ Set.Ici (0 : ℝ)
  · rw [physicalAgeSlice, Set.indicator_of_mem hage]
    exact hslice.2.1 age hage
  · simp [physicalAgeSlice, Set.indicator_of_notMem hage]

theorem physicalAgeSlice_eq_zero_of_neg {density : ℝ → ℝ → ℝ} {time age : ℝ}
    (_hslice : IsProbabilityDensitySlice density time) (hage : age < 0) :
    physicalAgeSlice density time age = 0 := by
  rw [physicalAgeSlice, Set.indicator_of_notMem]
  exact (not_le.mpr hage : ¬ (0 : ℝ) ≤ age)

theorem integral_physicalAgeSlice_eq_one {density : ℝ → ℝ → ℝ} {time : ℝ}
    (hslice : IsProbabilityDensitySlice density time) :
    (∫ age : ℝ, physicalAgeSlice density time age) = 1 := by
  simpa [physicalAgeSlice, MeasureTheory.integral_indicator measurableSet_Ici]
    using hslice.2.2

/-- The physical zero-extension of a characteristic solution at local time
zero is exactly its supplied restart density. -/
theorem physicalAgeSlice_densityFromMeanPath_zero {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) :
    physicalAgeSlice (densityFromMeanPath hT initial hazard M rho m) 0 =
      initial := by
  funext age
  by_cases hage : 0 ≤ age
  · rw [physicalAgeSlice, Set.indicator_of_mem (Set.mem_Ici.mpr hage)]
    simp [densityFromMeanPath, characteristicDensity, hage]
  · have hneg : age < 0 := lt_of_not_ge hage
    rw [physicalAgeSlice, Set.indicator_of_notMem]
    · exact (hinitialNegative age hneg).symm
    · exact not_le.mpr hneg

/-- Every restart-compatible mild solution has the exact supplied physical
initial slice. -/
theorem integrableFiniteHorizonNonlinearMildSolution_initial_slice
    {T : ℝ} (hT : 0 ≤ T) (initial hazard : ℝ → ℝ)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (B rho : ℝ) (m : ℕ) (density : ℝ → ℝ → ℝ)
    (hsolution : IsIntegrableFiniteHorizonNonlinearMildSolution hT
      initial hazard B rho m density) :
    physicalAgeSlice density 0 = initial := by
  obtain ⟨M, _hM, _hfixed, hdensity, _hclosure, _hslices⟩ := hsolution
  subst density
  exact physicalAgeSlice_densityFromMeanPath_zero hT initial hazard
    hinitialNegative M rho m

/-- Consecutive slabs agree exactly at the physical restart boundary. -/
theorem nextIntegrableSlab_initial_slice {δ : ℝ} (hδ : 0 ≤ δ)
    (density nextDensity : ℝ → ℝ → ℝ) (hazard : ℝ → ℝ)
    (B rho : ℝ) (m : ℕ)
    (hnext : IsIntegrableFiniteHorizonNonlinearMildSolution hδ
      (physicalAgeSlice density δ) hazard B rho m nextDensity) :
    physicalAgeSlice nextDensity 0 = physicalAgeSlice density δ := by
  apply integrableFiniteHorizonNonlinearMildSolution_initial_slice hδ
    (physicalAgeSlice density δ) hazard
  · intro age hage
    rw [physicalAgeSlice, Set.indicator_of_notMem]
    exact not_le.mpr hage
  · exact hnext

/-- The weak equations of two consecutive slabs telescope exactly across
their common physical boundary. -/
theorem consecutiveIntegrableSlabs_weak_generator_telescope
    {δ : ℝ} (hδ : 0 ≤ δ) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (first second : ℝ → ℝ → ℝ)
    (hfirst : IsIntegrableFiniteHorizonNonlinearMildSolution hδ
      initial hazard B rho m first)
    (hsecond : IsIntegrableFiniteHorizonNonlinearMildSolution hδ
      (physicalAgeSlice first δ) hazard B rho m second)
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test') :
    (∫ age in Set.Ici (0 : ℝ), test age * second age δ) =
      (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
        (∫ time in (0 : ℝ)..δ,
          weakAgeGeneratorMoment hazard rho m first test test' time) +
        ∫ time in (0 : ℝ)..δ,
          weakAgeGeneratorMoment hazard rho m second test test' time := by
  have hδmem : δ ∈ Set.Icc (0 : ℝ) δ := ⟨hδ, le_rfl⟩
  have hfirstSlice : IsProbabilityDensitySlice first δ :=
    hfirst.choose_spec.2.2.2.2 δ hδmem
  have hweakFirst :=
    integrableFiniteHorizonNonlinearMildSolution_weak_generator_identity hδ
      initial hazard hinitial hinitialNonneg hinitialNegative hhazard B rho H m
      hrho hhazardBound first hfirst test test' htest htestCompact
      htest'Continuous htest'Compact hδmem
  have hweakSecond :=
    integrableFiniteHorizonNonlinearMildSolution_weak_generator_identity hδ
      (physicalAgeSlice first δ) hazard
      (physicalAgeSlice_integrable hfirstSlice)
      (fun age => physicalAgeSlice_nonneg hfirstSlice)
      (fun age hage => physicalAgeSlice_eq_zero_of_neg hfirstSlice hage)
      hhazard B rho H m hrho hhazardBound second hsecond test test' htest
      htestCompact htest'Continuous htest'Compact hδmem
  have hboundary :
      (∫ age in Set.Ici (0 : ℝ),
        test age * physicalAgeSlice first δ age) =
      ∫ age in Set.Ici (0 : ℝ), test age * first age δ := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro age hage
    simp [physicalAgeSlice, hage]
  rw [hweakSecond, hboundary, hweakFirst]

/-- The smooth weak generator identity telescopes across every finite prefix
of an integrable slab chain. -/
theorem integrableSlabChain_weak_generator_telescope
    {δ : ℝ} (hδ : 0 ≤ δ) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (slabs : ℕ → ℝ → ℝ → ℝ)
    (hbase : IsIntegrableFiniteHorizonNonlinearMildSolution hδ
      initial hazard B rho m (slabs 0))
    (hstep : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ
        (physicalAgeSlice (slabs n) δ) hazard B rho m (slabs (n + 1)))
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test') :
    ∀ n : ℕ,
      (∫ age in Set.Ici (0 : ℝ), test age * slabs n age δ) =
        (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
          ∑ j ∈ Finset.range (n + 1),
            ∫ time in (0 : ℝ)..δ,
              weakAgeGeneratorMoment hazard rho m (slabs j) test test' time := by
  let A : ℕ → ℝ := fun j =>
    ∫ time in (0 : ℝ)..δ,
      weakAgeGeneratorMoment hazard rho m (slabs j) test test' time
  have hδmem : δ ∈ Set.Icc (0 : ℝ) δ := ⟨hδ, le_rfl⟩
  have hslab : ∀ n : ℕ, IsProbabilityDensitySlice (slabs n) δ := by
    intro n
    cases n with
    | zero => exact hbase.choose_spec.2.2.2.2 δ hδmem
    | succ n => exact (hstep n).choose_spec.2.2.2.2 δ hδmem
  intro n
  induction n with
  | zero =>
      have hweak :=
        integrableFiniteHorizonNonlinearMildSolution_weak_generator_identity hδ
          initial hazard hinitial hinitialNonneg hinitialNegative hhazard B rho H m
          hrho hhazardBound (slabs 0) hbase test test' htest htestCompact
          htest'Continuous htest'Compact hδmem
      simpa [A] using hweak
  | succ n ih =>
      have hprev := hslab n
      have hweak :=
        integrableFiniteHorizonNonlinearMildSolution_weak_generator_identity hδ
          (physicalAgeSlice (slabs n) δ) hazard
          (physicalAgeSlice_integrable hprev)
          (fun age => physicalAgeSlice_nonneg hprev)
          (fun age hage => physicalAgeSlice_eq_zero_of_neg hprev hage)
          hhazard B rho H m hrho hhazardBound (slabs (n + 1)) (hstep n)
          test test' htest htestCompact htest'Continuous htest'Compact hδmem
      have hboundary :
          (∫ age in Set.Ici (0 : ℝ),
            test age * physicalAgeSlice (slabs n) δ age) =
          ∫ age in Set.Ici (0 : ℝ), test age * slabs n age δ := by
        apply setIntegral_congr_fun measurableSet_Ici
        intro age hage
        simp [physicalAgeSlice, hage]
      rw [hweak, hboundary, ih]
      simp [Finset.sum_range_succ, add_assoc]

/-- Weak evolution at an arbitrary local time in any slab: all preceding
full-slab generator contributions telescope, followed by the current partial
contribution. -/
theorem integrableSlabChain_weak_generator_at
    {δ : ℝ} (hδ : 0 ≤ δ) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (slabs : ℕ → ℝ → ℝ → ℝ)
    (hbase : IsIntegrableFiniteHorizonNonlinearMildSolution hδ
      initial hazard B rho m (slabs 0))
    (hstep : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ
        (physicalAgeSlice (slabs n) δ) hazard B rho m (slabs (n + 1)))
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test')
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) δ) :
    (∫ age in Set.Ici (0 : ℝ), test age * slabs n age s) =
      (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
        (∑ j ∈ Finset.range n,
          ∫ time in (0 : ℝ)..δ,
            weakAgeGeneratorMoment hazard rho m (slabs j) test test' time) +
        ∫ time in (0 : ℝ)..s,
          weakAgeGeneratorMoment hazard rho m (slabs n) test test' time := by
  cases n with
  | zero =>
      have hweak :=
        integrableFiniteHorizonNonlinearMildSolution_weak_generator_identity hδ
          initial hazard hinitial hinitialNonneg hinitialNegative hhazard B rho H m
          hrho hhazardBound (slabs 0) hbase test test' htest htestCompact
          htest'Continuous htest'Compact hs
      simpa using hweak
  | succ n =>
      have hδmem : δ ∈ Set.Icc (0 : ℝ) δ := ⟨hδ, le_rfl⟩
      have hprev : IsProbabilityDensitySlice (slabs n) δ := by
        cases n with
        | zero => exact hbase.choose_spec.2.2.2.2 δ hδmem
        | succ k => exact (hstep k).choose_spec.2.2.2.2 δ hδmem
      have hweak :=
        integrableFiniteHorizonNonlinearMildSolution_weak_generator_identity hδ
          (physicalAgeSlice (slabs n) δ) hazard
          (physicalAgeSlice_integrable hprev)
          (fun age => physicalAgeSlice_nonneg hprev)
          (fun age hage => physicalAgeSlice_eq_zero_of_neg hprev hage)
          hhazard B rho H m hrho hhazardBound (slabs (n + 1)) (hstep n)
          test test' htest htestCompact htest'Continuous htest'Compact hs
      have hboundary :
          (∫ age in Set.Ici (0 : ℝ),
            test age * physicalAgeSlice (slabs n) δ age) =
          ∫ age in Set.Ici (0 : ℝ), test age * slabs n age δ := by
        apply setIntegral_congr_fun measurableSet_Ici
        intro age hage
        simp [physicalAgeSlice, hage]
      have hprefix := integrableSlabChain_weak_generator_telescope hδ initial
        hazard hinitial hinitialNonneg hinitialNegative hhazard B rho H m hrho
        hhazardBound slabs hbase hstep test test' htest htestCompact
        htest'Continuous htest'Compact n
      rw [hweak, hboundary, hprefix]

/-- Canonical slab index of a nonnegative physical time. -/
noncomputable def slabIndex (δ t : ℝ) : ℕ := Nat.floor (t / δ)

/-- Local time remaining after removing the complete slabs preceding `t`. -/
noncomputable def slabRemainder (δ t : ℝ) : ℝ :=
  t - (slabIndex δ t : ℝ) * δ

theorem slabRemainder_mem_Ico {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    slabRemainder δ t ∈ Set.Ico (0 : ℝ) δ := by
  have hratio : 0 ≤ t / δ := div_nonneg ht hδ.le
  have hfloor : (slabIndex δ t : ℝ) ≤ t / δ := by
    exact Nat.floor_le hratio
  have hlower : (slabIndex δ t : ℝ) * δ ≤ t :=
    (le_div_iff₀ hδ).mp hfloor
  have hnext : t / δ < (slabIndex δ t : ℝ) + 1 := by
    simpa [slabIndex] using Nat.lt_floor_add_one (t / δ)
  have hupper : t < ((slabIndex δ t : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp hnext
  constructor
  · unfold slabRemainder
    linarith
  · unfold slabRemainder
    linarith

theorem slabIndex_decomposition (δ t : ℝ) :
    t = (slabIndex δ t : ℝ) * δ + slabRemainder δ t := by
  unfold slabRemainder
  ring

/-- One absolute-time density obtained by reading the canonical local
coordinate from the infinite slab atlas. -/
noncomputable def gluedSlabDensity (δ : ℝ)
    (slabs : ℕ → ℝ → ℝ → ℝ) (age time : ℝ) : ℝ :=
  slabs (slabIndex δ time) age (slabRemainder δ time)

/-- Every nonnegative-time slice of the glued atlas is a probability density
on physical ages. -/
theorem gluedSlabDensity_isProbabilityDensitySlice
    {δ : ℝ} (hδ : 0 < δ) (initial hazard : ℝ → ℝ)
    (B rho : ℝ) (m : ℕ) (slabs : ℕ → ℝ → ℝ → ℝ)
    (hbase : IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
      initial hazard B rho m (slabs 0))
    (hstep : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
        (physicalAgeSlice (slabs n) δ) hazard B rho m (slabs (n + 1)))
    {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityDensitySlice (gluedSlabDensity δ slabs) t := by
  have hs : slabRemainder δ t ∈ Set.Icc (0 : ℝ) δ :=
    ⟨(slabRemainder_mem_Ico hδ ht).1,
      (slabRemainder_mem_Ico hδ ht).2.le⟩
  cases hindex : slabIndex δ t with
  | zero =>
      have hslice := hbase.choose_spec.2.2.2.2 (slabRemainder δ t) hs
      simpa [IsProbabilityDensitySlice, gluedSlabDensity, hindex] using hslice
  | succ n =>
      have hslice := (hstep n).choose_spec.2.2.2.2 (slabRemainder δ t) hs
      simpa [IsProbabilityDensitySlice, gluedSlabDensity, hindex] using hslice

/-- The glued atlas starts from the supplied physical initial density. -/
theorem gluedSlabDensity_initial_slice
    {δ : ℝ} (hδ : 0 < δ) (initial hazard : ℝ → ℝ)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (B rho : ℝ) (m : ℕ) (slabs : ℕ → ℝ → ℝ → ℝ)
    (hbase : IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
      initial hazard B rho m (slabs 0)) :
    physicalAgeSlice (gluedSlabDensity δ slabs) 0 = initial := by
  have hzero : slabIndex δ 0 = 0 := by simp [slabIndex]
  have hrem : slabRemainder δ 0 = 0 := by simp [slabRemainder, hzero]
  have hbaseZero := integrableFiniteHorizonNonlinearMildSolution_initial_slice
    hδ.le initial hazard hinitialNegative B rho m (slabs 0) hbase
  have heq : (fun age => gluedSlabDensity δ slabs age 0) =
      fun age => slabs 0 age 0 := by
    funext age
    simp [gluedSlabDensity, hzero, hrem]
  unfold physicalAgeSlice at hbaseZero ⊢
  rw [heq]
  exact hbaseZero

/-- The glued absolute-time density satisfies the accumulated smooth weak
equation at every nonnegative physical time, represented as the exact sum of
the preceding slab integrals and the current partial-slab integral. -/
theorem gluedSlabDensity_weak_generator_identity
    {δ : ℝ} (hδ : 0 < δ) (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hhazard : Continuous hazard) (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (slabs : ℕ → ℝ → ℝ → ℝ)
    (hbase : IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
      initial hazard B rho m (slabs 0))
    (hstep : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
        (physicalAgeSlice (slabs n) δ) hazard B rho m (slabs (n + 1)))
    (test test' : ℝ → ℝ)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htestCompact : HasCompactSupport test)
    (htest'Continuous : Continuous test')
    (htest'Compact : HasCompactSupport test')
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ age in Set.Ici (0 : ℝ), test age * gluedSlabDensity δ slabs age t) =
      (∫ age in Set.Ici (0 : ℝ), test age * initial age) +
        (∑ j ∈ Finset.range (slabIndex δ t),
          ∫ time in (0 : ℝ)..δ,
            weakAgeGeneratorMoment hazard rho m (slabs j) test test' time) +
        ∫ time in (0 : ℝ)..slabRemainder δ t,
          weakAgeGeneratorMoment hazard rho m
            (slabs (slabIndex δ t)) test test' time := by
  have hs : slabRemainder δ t ∈ Set.Icc (0 : ℝ) δ :=
    ⟨(slabRemainder_mem_Ico hδ ht).1,
      (slabRemainder_mem_Ico hδ ht).2.le⟩
  simpa [gluedSlabDensity] using
    integrableSlabChain_weak_generator_at hδ.le initial hazard hinitial
      hinitialNonneg hinitialNegative hhazard B rho H m hrho hhazardBound
      slabs hbase hstep test test' htest htestCompact htest'Continuous
      htest'Compact (slabIndex δ t) hs

/-- A probability endpoint slice has a unique nonlinear continuation across
one more slab of the same length. -/
theorem exists_unique_next_integrableSlab {δ : ℝ} (hδ : 0 ≤ δ)
    {hazard : ℝ → ℝ} (density : ℝ → ℝ → ℝ)
    (hslice : IsProbabilityDensitySlice density δ)
    (hhazard : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hinvariant : H + δ * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient δ B rho H m < 1) :
    ∃! nextDensity : ℝ → ℝ → ℝ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ
        (physicalAgeSlice density δ) hazard B rho m nextDensity := by
  exact exists_unique_integrableFiniteHorizonNonlinearMildSolution hδ
    (physicalAgeSlice_integrable hslice)
    (fun age => physicalAgeSlice_nonneg hslice)
    (fun age hage => physicalAgeSlice_eq_zero_of_neg hslice hage)
    (integral_physicalAgeSlice_eq_one hslice) hhazard B rho H m hB hrho hm
    hhazardBound hinvariant hcontract

/-- Arbitrarily many consecutive nonlinear renewal slabs exist.  Each slab
starts from the physical endpoint density of its predecessor and is unique
for that restart datum.  This is the discrete continuation backbone for
arbitrary finite horizons. -/
theorem exists_infinite_integrableSlabChain {δ : ℝ} (hδ : 0 ≤ δ)
    {initial hazard : ℝ → ℝ}
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hinvariant : H + δ * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient δ B rho H m < 1) :
    ∃ slabs : ℕ → (ℝ → ℝ → ℝ),
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ initial hazard B rho m
        (slabs 0) ∧
      ∀ n : ℕ,
        IsIntegrableFiniteHorizonNonlinearMildSolution hδ
          (physicalAgeSlice (slabs n) δ) hazard B rho m (slabs (n + 1)) := by
  classical
  obtain ⟨base, hbase, _hbaseUnique⟩ :=
    exists_unique_integrableFiniteHorizonNonlinearMildSolution hδ hinitial
      hinitialNonneg hinitialNegative hinitialMass hhazard B rho H m hB hrho hm
      hhazardBound hinvariant hcontract
  have hbaseEnd : IsProbabilityDensitySlice base δ := by
    obtain ⟨M, _hM, _hfixed, _hdensity, _hclosure, hslices⟩ := hbase
    exact hslices δ ⟨hδ, le_rfl⟩
  let State := {d : ℝ → ℝ → ℝ // IsProbabilityDensitySlice d δ}
  let baseState : State := ⟨base, hbaseEnd⟩
  have hstep (s : State) :
      ∃ nextDensity : ℝ → ℝ → ℝ,
        IsIntegrableFiniteHorizonNonlinearMildSolution hδ
          (physicalAgeSlice s.1 δ) hazard B rho m nextDensity ∧
        IsProbabilityDensitySlice nextDensity δ := by
    obtain ⟨nextDensity, hnext, _hnextUnique⟩ :=
      exists_unique_next_integrableSlab hδ s.1 s.2 hhazard B rho H m hB hrho hm
        hhazardBound hinvariant hcontract
    refine ⟨nextDensity, hnext, ?_⟩
    obtain ⟨M, _hM, _hfixed, _hdensity, _hclosure, hslices⟩ := hnext
    exact hslices δ ⟨hδ, le_rfl⟩
  let next : State → State := fun s =>
    ⟨Classical.choose (hstep s), (Classical.choose_spec (hstep s)).2⟩
  have hnextSolution (s : State) :
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ
        (physicalAgeSlice s.1 δ) hazard B rho m (next s).1 := by
    exact (Classical.choose_spec (hstep s)).1
  let states : ℕ → State := fun n => (next^[n]) baseState
  let slabs : ℕ → (ℝ → ℝ → ℝ) := fun n => (states n).1
  refine ⟨slabs, ?_, ?_⟩
  · simpa [slabs, states, baseState] using hbase
  · intro n
    have hn := hnextSolution (states n)
    simpa [slabs, states, Function.iterate_succ_apply'] using hn

/-- The restart construction is unique as an infinite slab atlas.  Thus the
absolute-time continuation does not depend on any choices made while selecting
the successive local fixed points. -/
theorem integrableSlabChain_unique {δ : ℝ} (hδ : 0 ≤ δ)
    {initial hazard : ℝ → ℝ}
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hinvariant : H + δ * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient δ B rho H m < 1)
    (slabs₁ slabs₂ : ℕ → (ℝ → ℝ → ℝ))
    (hbase₁ : IsIntegrableFiniteHorizonNonlinearMildSolution hδ
      initial hazard B rho m (slabs₁ 0))
    (hstep₁ : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ
        (physicalAgeSlice (slabs₁ n) δ) hazard B rho m (slabs₁ (n + 1)))
    (hbase₂ : IsIntegrableFiniteHorizonNonlinearMildSolution hδ
      initial hazard B rho m (slabs₂ 0))
    (hstep₂ : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ
        (physicalAgeSlice (slabs₂ n) δ) hazard B rho m (slabs₂ (n + 1))) :
    slabs₁ = slabs₂ := by
  funext n
  induction n with
  | zero =>
      obtain ⟨base, _hbase, hunique⟩ :=
        exists_unique_integrableFiniteHorizonNonlinearMildSolution hδ hinitial
          hinitialNonneg hinitialNegative hinitialMass hhazard B rho H m hB hrho hm
          hhazardBound hinvariant hcontract
      exact (hunique (slabs₁ 0) hbase₁).trans
        (hunique (slabs₂ 0) hbase₂).symm
  | succ n ih =>
      have hslice₁ : IsProbabilityDensitySlice (slabs₁ n) δ := by
        cases n with
        | zero => exact hbase₁.choose_spec.2.2.2.2 δ ⟨hδ, le_rfl⟩
        | succ k => exact (hstep₁ k).choose_spec.2.2.2.2 δ ⟨hδ, le_rfl⟩
      obtain ⟨nextDensity, _hnext, hunique⟩ :=
        exists_unique_next_integrableSlab hδ (slabs₁ n) hslice₁ hhazard
          B rho H m hB hrho hm hhazardBound hinvariant hcontract
      have hright := hstep₂ n
      rw [← ih] at hright
      exact (hunique (slabs₁ (n + 1)) (hstep₁ n)).trans
        (hunique (slabs₂ (n + 1)) hright).symm

/-- Consequently, the absolute-time density obtained by gluing a valid slab
chain is unique. -/
theorem gluedSlabDensity_unique {δ : ℝ} (hδ : 0 ≤ δ)
    {initial hazard : ℝ → ℝ}
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hinvariant : H + δ * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient δ B rho H m < 1)
    (slabs₁ slabs₂ : ℕ → (ℝ → ℝ → ℝ))
    (hbase₁ : IsIntegrableFiniteHorizonNonlinearMildSolution hδ
      initial hazard B rho m (slabs₁ 0))
    (hstep₁ : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ
        (physicalAgeSlice (slabs₁ n) δ) hazard B rho m (slabs₁ (n + 1)))
    (hbase₂ : IsIntegrableFiniteHorizonNonlinearMildSolution hδ
      initial hazard B rho m (slabs₂ 0))
    (hstep₂ : ∀ n : ℕ,
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ
        (physicalAgeSlice (slabs₂ n) δ) hazard B rho m (slabs₂ (n + 1))) :
    gluedSlabDensity δ slabs₁ = gluedSlabDensity δ slabs₂ := by
  rw [integrableSlabChain_unique hδ hinitial hinitialNonneg hinitialNegative
    hinitialMass hhazard B rho H m hB hrho hm hhazardBound hinvariant hcontract
    slabs₁ slabs₂ hbase₁ hstep₁ hbase₂ hstep₂]

theorem exists_nat_slab_cover (δ T : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, T ≤ (n : ℝ) * δ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
  refine ⟨n, ?_⟩
  calc
    T = (T / δ) * δ := by field_simp
    _ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hn hδ.le

/-- Every prescribed finite physical horizon is covered by finitely many
members of the infinite restart chain. -/
theorem exists_integrableSlabChain_covering_horizon {δ : ℝ} (hδ : 0 < δ)
    (T : ℝ) {initial hazard : ℝ → ℝ}
    (hinitial : Integrable initial) (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hB : 0 ≤ B) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hinvariant : H + δ * H * maxRenewalFlux B rho m ≤ B)
    (hcontract : meanUpdateContractionCoefficient δ B rho H m < 1) :
    ∃ n : ℕ, ∃ slabs : ℕ → (ℝ → ℝ → ℝ),
      T ≤ (n : ℝ) * δ ∧
      IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le initial hazard B rho m
        (slabs 0) ∧
      ∀ j : ℕ,
        IsIntegrableFiniteHorizonNonlinearMildSolution hδ.le
          (physicalAgeSlice (slabs j) δ) hazard B rho m (slabs (j + 1)) := by
  obtain ⟨n, hn⟩ := exists_nat_slab_cover δ T hδ
  obtain ⟨slabs, hbase, hstep⟩ := exists_infinite_integrableSlabChain hδ.le
    hinitial hinitialNonneg hinitialNegative hinitialMass hhazard B rho H m hB
    hrho hm hhazardBound hinvariant hcontract
  exact ⟨n, slabs, hn, hbase, hstep⟩


end

end Renewal.AgePDE
