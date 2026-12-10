import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Measurable-state Dobrushin perturbation

This file proves the invariant-law perturbation theorem on an arbitrary
nonempty measurable state space.  Total variation is presented in its
oscillation-dual form, which is the probability-measure convention
`sup_A |μ A - ν A|`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Renewal
namespace MeasurableDobrushin

noncomputable section

variable {State : Type*} [MeasurableSpace State] [Nonempty State]

/-- The measurable oscillation-one test class for probability total
variation.  Constants are deliberately unrestricted: they cancel between
probability measures. -/
def IsTVTest (f : State → ℝ) : Prop :=
  Measurable f ∧ ∀ x y, |f x - f y| ≤ 1

/-- Total variation in its oscillation-dual probability convention. -/
noncomputable def tv (μ ν : Measure State) : ℝ :=
  sSup {z : ℝ | ∃ f : State → ℝ, IsTVTest f ∧
    z = |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|}

theorem tvTest_integrable (μ : Measure State) [IsProbabilityMeasure μ]
    {f : State → ℝ} (hf : IsTVTest f) :
    Integrable f μ := by
  let x₀ : State := Classical.choice inferInstance
  apply Integrable.of_bound hf.1.aestronglyMeasurable (|f x₀| + 1)
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  calc
    |f x| = |(f x - f x₀) + f x₀| := by ring_nf
    _ ≤ |f x - f x₀| + |f x₀| := abs_add_le _ _
    _ ≤ 1 + |f x₀| := by linarith [hf.2 x x₀]
    _ = |f x₀| + 1 := add_comm _ _

omit [Nonempty State] in
private theorem tvTest_centered_integral_abs_le_one
    (μ : Measure State) [IsProbabilityMeasure μ]
    {f : State → ℝ} (hf : IsTVTest f) (x₀ : State) :
    |∫ x, (f x - f x₀) ∂μ| ≤ 1 := by
  have hmeas : AEStronglyMeasurable (fun x => f x - f x₀) μ :=
    (hf.1.sub measurable_const).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ‖f x - f x₀‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using hf.2 x x₀
  have h := norm_integral_le_of_norm_le_const hbound
  simpa [Real.norm_eq_abs] using h

private theorem tvValue_le_two
    (μ ν : Measure State) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : State → ℝ} (hf : IsTVTest f) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2 := by
  let x₀ : State := Classical.choice inferInstance
  have hμf := tvTest_integrable μ hf
  have hνf := tvTest_integrable ν hf
  have hμ :
      (∫ x, (f x - f x₀) ∂μ) = (∫ x, f x ∂μ) - f x₀ := by
    rw [integral_sub hμf (integrable_const _)]
    simp
  have hν :
      (∫ x, (f x - f x₀) ∂ν) = (∫ x, f x ∂ν) - f x₀ := by
    rw [integral_sub hνf (integrable_const _)]
    simp
  have hμbound := tvTest_centered_integral_abs_le_one μ hf x₀
  have hνbound := tvTest_centered_integral_abs_le_one ν hf x₀
  rw [hμ] at hμbound
  rw [hν] at hνbound
  have htriangle :=
    abs_sub (∫ x, f x ∂μ - f x₀) (∫ x, f x ∂ν - f x₀)
  convert htriangle.trans (add_le_add hμbound hνbound) using 1 <;> ring_nf

omit [Nonempty State] in
private theorem tvSet_nonempty
    (μ ν : Measure State) :
    {z : ℝ | ∃ f : State → ℝ, IsTVTest f ∧
      z = |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|}.Nonempty := by
  refine ⟨0, fun _ => 0, ?_, by simp⟩
  exact ⟨measurable_const, by simp⟩

private theorem tvSet_bddAbove
    (μ ν : Measure State) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove {z : ℝ | ∃ f : State → ℝ, IsTVTest f ∧
      z = |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|} := by
  refine ⟨2, ?_⟩
  rintro z ⟨f, hf, rfl⟩
  exact tvValue_le_two μ ν hf

theorem tv_nonneg
    (μ ν : Measure State) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ tv μ ν := by
  unfold tv
  exact le_csSup (tvSet_bddAbove μ ν)
    ⟨(fun _ => 0), ⟨measurable_const, by simp⟩, by simp⟩

/-- Every admissible dual test is bounded by total variation. -/
theorem tvTest_le
    (μ ν : Measure State) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : State → ℝ} (hf : IsTVTest f) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ tv μ ν := by
  unfold tv
  exact le_csSup (tvSet_bddAbove μ ν) ⟨f, hf, rfl⟩

/-- The dual definition controls the usual eventwise probability
difference.  Thus `tv` uses the standard probability-measure normalization,
without the factor two used for the total variation norm of a signed
measure. -/
theorem measurableSet_diff_le_tv
    (μ ν : Measure State) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set State} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tv μ ν := by
  let f : State → ℝ := s.indicator (fun _ => 1)
  have hf : IsTVTest f := by
    refine ⟨measurable_const.indicator hs, ?_⟩
    intro x y
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
      simp [f, Set.indicator_of_mem, Set.indicator_of_notMem, hx, hy]
  have hdual := tvTest_le μ ν hf
  change
    |(∫ x, s.indicator (1 : State → ℝ) x ∂μ) -
      ∫ x, s.indicator (1 : State → ℝ) x ∂ν| ≤ tv μ ν at hdual
  simpa only [integral_indicator_one hs] using hdual

/-- Vanishing dual total variation determines a probability measure. -/
theorem tv_eq_zero_iff
    (μ ν : Measure State) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tv μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hzero
    apply Measure.ext
    intro s hs
    have h := measurableSet_diff_le_tv μ ν hs
    rw [hzero] at h
    have hreal : μ.real s = ν.real s := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
    rcases (ENNReal.toReal_eq_toReal_iff (μ s) (ν s)).mp hreal with
      heq | hbad | hbad
    · exact heq
    · exact (measure_ne_top ν s hbad.2).elim
    · exact (measure_ne_top μ s hbad.1).elim
  · rintro rfl
    apply le_antisymm
    · unfold tv
      apply csSup_le (tvSet_nonempty μ μ)
      rintro z ⟨f, _hf, rfl⟩
      simp
    · exact tv_nonneg μ μ

omit [Nonempty State] in
theorem tv_symm
    (μ ν : Measure State) :
    tv μ ν = tv ν μ := by
  unfold tv
  congr 1
  ext z
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, by rw [abs_sub_comm]⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, by rw [abs_sub_comm]⟩

theorem tv_triangle
    (μ ν ξ : Measure State)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ] :
    tv μ ξ ≤ tv μ ν + tv ν ξ := by
  unfold tv
  apply csSup_le (tvSet_nonempty μ ξ)
  rintro z ⟨f, hf, rfl⟩
  calc
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ξ| ≤
        |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| +
          |(∫ x, f x ∂ν) - ∫ x, f x ∂ξ| := by
            calc
              |(∫ x, f x ∂μ) - ∫ x, f x ∂ξ| =
                  |((∫ x, f x ∂μ) - ∫ x, f x ∂ν) +
                    ((∫ x, f x ∂ν) - ∫ x, f x ∂ξ)| := by
                      congr 1
                      ring
              _ ≤ _ := abs_add_le _ _
    _ ≤ tv μ ν + tv ν ξ :=
      add_le_add (tvTest_le μ ν hf) (tvTest_le ν ξ hf)

private theorem integral_comp_measure
    (K : Kernel State State) [IsMarkovKernel K]
    (μ : Measure State) [IsProbabilityMeasure μ]
    {f : State → ℝ} (hf : IsTVTest f) :
    (∫ y, f y ∂(K ∘ₘ μ)) = ∫ x, ∫ y, f y ∂K x ∂μ := by
  have hint : Integrable f (K ∘ₘ μ) := tvTest_integrable (K ∘ₘ μ) hf
  rw [Measure.comp_eq_comp_const_apply]
  simpa only [Kernel.const_apply] using
    (Kernel.integral_comp
      (η := K) (κ := Kernel.const Unit μ) (a := ()) hint)

omit [Nonempty State] in
private theorem measurable_kernel_expectation
    (K : Kernel State State) [IsMarkovKernel K]
    {f : State → ℝ} (hf : IsTVTest f) :
    Measurable (fun x => ∫ y, f y ∂K x) := by
  exact hf.1.stronglyMeasurable.integral_kernel.measurable

omit [Nonempty State] in
private theorem kernelExpectation_abs_le
    (K : Kernel State State) [IsMarkovKernel K]
    {f : State → ℝ} (hf : IsTVTest f) (x x₀ : State) :
    |∫ y, f y ∂K x| ≤ |f x₀| + 1 := by
  have hbound : ∀ᵐ y ∂K x, ‖f y‖ ≤ |f x₀| + 1 := by
    filter_upwards [] with y
    rw [Real.norm_eq_abs]
    calc
      |f y| = |(f y - f x₀) + f x₀| := by ring_nf
      _ ≤ |f y - f x₀| + |f x₀| := abs_add_le _ _
      _ ≤ 1 + |f x₀| := by linarith [hf.2 y x₀]
      _ = |f x₀| + 1 := add_comm _ _
  have h := norm_integral_le_of_norm_le_const hbound
  simpa [Real.norm_eq_abs] using h

/-- Dobrushin's row coefficient contracts arbitrary probability measures
on a measurable state space. -/
theorem comp_tv_contraction
    (K : Kernel State State) [IsMarkovKernel K]
    (μ ν : Measure State) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : ℝ) (hr : 0 ≤ r)
    (hrow : ∀ x y, tv (K x) (K y) ≤ r) :
    tv (K ∘ₘ μ) (K ∘ₘ ν) ≤ r * tv μ ν := by
  unfold tv
  apply csSup_le (tvSet_nonempty (K ∘ₘ μ) (K ∘ₘ ν))
  rintro z ⟨f, hf, rfl⟩
  let g : State → ℝ := fun x => ∫ y, f y ∂K x
  have hgMeas : Measurable g := measurable_kernel_expectation K hf
  have hgdiff (x y : State) : |g x - g y| ≤ r :=
    (tvTest_le (K x) (K y) hf).trans (hrow x y)
  rw [integral_comp_measure K μ hf, integral_comp_measure K ν hf]
  change |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ _
  rcases hr.eq_or_lt with rfl | hrpos
  · have hgconst : ∀ x y, g x = g y := by
      intro x y
      exact sub_eq_zero.mp (abs_eq_zero.mp ((hgdiff x y).antisymm (abs_nonneg _)))
    let x₀ : State := Classical.choice inferInstance
    have hμ : (∫ x, g x ∂μ) = g x₀ := by
      calc
        (∫ x, g x ∂μ) = ∫ _x, g x₀ ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact hgconst x x₀
        _ = g x₀ := by simp
    have hν : (∫ x, g x ∂ν) = g x₀ := by
      calc
        (∫ x, g x ∂ν) = ∫ _x, g x₀ ∂ν := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact hgconst x x₀
        _ = g x₀ := by simp
    simp [hμ, hν]
  · let scaled : State → ℝ := fun x => g x / r
    have hscaled : IsTVTest scaled := by
      refine ⟨hgMeas.div_const r, ?_⟩
      intro x y
      rw [show scaled x - scaled y = (g x - g y) / r by
        simp [scaled]; ring, abs_div, abs_of_pos hrpos]
      exact (div_le_one hrpos).2 (hgdiff x y)
    have hdual := tvTest_le μ ν hscaled
    have hscale :
        |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| =
          r * |(∫ x, scaled x ∂μ) - ∫ x, scaled x ∂ν| := by
      have hμscale : (∫ x, scaled x ∂μ) = (∫ x, g x ∂μ) / r := by
        simp [scaled, integral_div]
      have hνscale : (∫ x, scaled x ∂ν) = (∫ x, g x ∂ν) / r := by
        simp [scaled, integral_div]
      rw [hμscale, hνscale]
      rw [show (∫ x, g x ∂μ) / r - (∫ x, g x ∂ν) / r =
          ((∫ x, g x ∂μ) - ∫ x, g x ∂ν) / r by ring,
        abs_div, abs_of_pos hrpos]
      field_simp [hrpos.ne']
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hdual hr

/-- A uniform rowwise kernel defect transfers to every input law. -/
theorem comp_tv_kernel_defect
    (K L : Kernel State State) [IsMarkovKernel K] [IsMarkovKernel L]
    (μ : Measure State) [IsProbabilityMeasure μ]
    (δ : ℝ)
    (hdefect : ∀ x, tv (K x) (L x) ≤ δ) :
    tv (K ∘ₘ μ) (L ∘ₘ μ) ≤ δ := by
  unfold tv
  apply csSup_le (tvSet_nonempty (K ∘ₘ μ) (L ∘ₘ μ))
  rintro z ⟨f, hf, rfl⟩
  let gK : State → ℝ := fun x => ∫ y, f y ∂K x
  let gL : State → ℝ := fun x => ∫ y, f y ∂L x
  have hgKMeas : Measurable gK := measurable_kernel_expectation K hf
  have hgLMeas : Measurable gL := measurable_kernel_expectation L hf
  have hpoint (x : State) : |gK x - gL x| ≤ δ :=
    (tvTest_le (K x) (L x) hf).trans (hdefect x)
  rw [integral_comp_measure K μ hf, integral_comp_measure L μ hf]
  change |(∫ x, gK x ∂μ) - ∫ x, gL x ∂μ| ≤ δ
  rw [← integral_sub]
  · have h := norm_integral_le_of_norm_le_const
      (f := fun x => gK x - gL x)
      (ae_of_all μ fun x => by simpa [Real.norm_eq_abs] using hpoint x)
    simpa [Real.norm_eq_abs] using h
  · let x₀ : State := Classical.choice inferInstance
    apply Integrable.of_bound hgKMeas.aestronglyMeasurable (|f x₀| + 1)
    filter_upwards [] with x
    simpa [gK, Real.norm_eq_abs] using kernelExpectation_abs_le K hf x x₀
  · let x₀ : State := Classical.choice inferInstance
    apply Integrable.of_bound hgLMeas.aestronglyMeasurable (|f x₀| + 1)
    filter_upwards [] with x
    simpa [gL, Real.norm_eq_abs] using kernelExpectation_abs_le L hf x x₀

/-- Iteration of a measurable Markov kernel on an initial law. -/
noncomputable def iterate
    (μ : Measure State) (K : Kernel State State) : ℕ → Measure State
  | 0 => μ
  | n + 1 => K ∘ₘ iterate μ K n

omit [Nonempty State] in
theorem iterate_isProbability
    (μ : Measure State) [IsProbabilityMeasure μ]
    (K : Kernel State State) [IsMarkovKernel K] (n : ℕ) :
    IsProbabilityMeasure (iterate μ K n) := by
  induction n with
  | zero =>
      simpa [iterate] using (inferInstance : IsProbabilityMeasure μ)
  | succ n ih =>
      letI : IsProbabilityMeasure (iterate μ K n) := ih
      change IsProbabilityMeasure (K ∘ₘ iterate μ K n)
      infer_instance

/-- Measurable-state invariant-law perturbation under Dobrushin
contraction.  This is the complete iterate and stationary estimate from the
manuscript. -/
theorem dobrushin_transfer
    (K Kstar : Kernel State State) [IsMarkovKernel K] [IsMarkovKernel Kstar]
    (μ ν π πstar : Measure State)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure π] [IsProbabilityMeasure πstar]
    (δ r : ℝ) (hr : 0 ≤ r) (hrOne : r < 1)
    (hdefect : ∀ x, tv (K x) (Kstar x) ≤ δ)
    (hrow : ∀ x y, tv (Kstar x) (Kstar y) ≤ r)
    (hπ : K ∘ₘ π = π) (hπstar : Kstar ∘ₘ πstar = πstar) :
    (∀ k, tv (iterate μ K k) (iterate ν Kstar k) ≤
      r ^ k * tv μ ν + δ * (1 - r ^ k) / (1 - r)) ∧
      tv π πstar ≤ δ / (1 - r) := by
  have hden : 0 < 1 - r := sub_pos.mpr hrOne
  have honeStep
      (p q : Measure State) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
      tv (K ∘ₘ p) (Kstar ∘ₘ q) ≤ δ + r * tv p q := by
    calc
      tv (K ∘ₘ p) (Kstar ∘ₘ q) ≤
          tv (K ∘ₘ p) (Kstar ∘ₘ p) +
            tv (Kstar ∘ₘ p) (Kstar ∘ₘ q) :=
        tv_triangle _ _ _
      _ ≤ δ + r * tv p q :=
        add_le_add
          (comp_tv_kernel_defect K Kstar p δ hdefect)
          (comp_tv_contraction Kstar p q r hr hrow)
  constructor
  · intro k
    induction k with
    | zero =>
        simp [iterate]
    | succ k ih =>
        letI : IsProbabilityMeasure (iterate μ K k) :=
          iterate_isProbability μ K k
        letI : IsProbabilityMeasure (iterate ν Kstar k) :=
          iterate_isProbability ν Kstar k
        have hstep := honeStep (iterate μ K k) (iterate ν Kstar k)
        have hmul := mul_le_mul_of_nonneg_left ih hr
        calc
          tv (iterate μ K (k + 1)) (iterate ν Kstar (k + 1)) =
              tv (K ∘ₘ iterate μ K k) (Kstar ∘ₘ iterate ν Kstar k) := rfl
          _ ≤ δ + r * tv (iterate μ K k) (iterate ν Kstar k) := hstep
          _ ≤ δ + r *
              (r ^ k * tv μ ν + δ * (1 - r ^ k) / (1 - r)) := by
                linarith
          _ = r ^ (k + 1) * tv μ ν +
              δ * (1 - r ^ (k + 1)) / (1 - r) := by
                field_simp [hden.ne']
                ring
  · have hstep := honeStep π πstar
    rw [hπ, hπstar] at hstep
    apply (le_div_iff₀ hden).2
    nlinarith

/-- The stationary-chaos specialization: a one-step defect of the displayed
form is amplified by exactly the Dobrushin resolvent `(1-r)⁻¹`. -/
theorem stationary_chaos
    (K Kstar : Kernel State State) [IsMarkovKernel K] [IsMarkovKernel Kstar]
    (π πstar : Measure State)
    [IsProbabilityMeasure π] [IsProbabilityMeasure πstar]
    (δ r C ε d : ℝ) (hr : 0 ≤ r) (hrOne : r < 1)
    (hdefect : ∀ x, tv (K x) (Kstar x) ≤ δ)
    (hrow : ∀ x y, tv (Kstar x) (Kstar y) ≤ r)
    (hπ : K ∘ₘ π = π) (hπstar : Kstar ∘ₘ πstar = πstar)
    (hδ : δ ≤ C / d + ε) :
    tv π πstar ≤ (C / d + ε) / (1 - r) := by
  have hbase :=
    (dobrushin_transfer K Kstar π πstar π πstar δ r hr hrOne
      hdefect hrow hπ hπstar).2
  exact hbase.trans (div_le_div_of_nonneg_right hδ (sub_nonneg.mpr hrOne.le))

/-- Explicit `O(d⁻¹)` stationary-chaos consequence when the geometric
one-step error is itself bounded by `G/d`. -/
theorem stationary_chaos_rate
    (K Kstar : Kernel State State) [IsMarkovKernel K] [IsMarkovKernel Kstar]
    (π πstar : Measure State)
    [IsProbabilityMeasure π] [IsProbabilityMeasure πstar]
    (δ r C ε G d : ℝ) (hr : 0 ≤ r) (hrOne : r < 1) (hd : 0 < d)
    (hdefect : ∀ x, tv (K x) (Kstar x) ≤ δ)
    (hrow : ∀ x y, tv (Kstar x) (Kstar y) ≤ r)
    (hπ : K ∘ₘ π = π) (hπstar : Kstar ∘ₘ πstar = πstar)
    (hδ : δ ≤ C / d + ε) (hε : ε ≤ G / d) :
    tv π πstar ≤ (C + G) / ((1 - r) * d) := by
  have hbase := stationary_chaos K Kstar π πstar δ r C ε d hr hrOne
    hdefect hrow hπ hπstar hδ
  have hden : 0 < 1 - r := sub_pos.mpr hrOne
  calc
    tv π πstar ≤ (C / d + ε) / (1 - r) := hbase
    _ ≤ (C / d + G / d) / (1 - r) :=
      div_le_div_of_nonneg_right (add_le_add_right hε _) hden.le
    _ = (C + G) / ((1 - r) * d) := by field_simp [hden.ne', hd.ne']

/-- A probability measure on pairs with prescribed marginals. -/
def IsProbabilityCoupling
    (μ ν : Measure State) (Γ : Measure (State × State)) : Prop :=
  Measure.map Prod.fst Γ = μ ∧ Measure.map Prod.snd Γ = ν ∧ Γ Set.univ = 1

/-- Coupling inequality for the oscillation-dual total variation used in this
module.  Any concrete coupling bounds total variation by its probability of
disagreement. -/
theorem tv_le_probabilityCoupling_disagreement
    (μ ν : Measure State)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : Measure (State × State)) [IsProbabilityMeasure Γ]
    (hΓ : IsProbabilityCoupling μ ν Γ)
    (hdiagonal : MeasurableSet (Set.diagonal State)) :
    tv μ ν ≤ Γ.real (Set.diagonal State)ᶜ := by
  unfold tv
  apply csSup_le (tvSet_nonempty μ ν)
  rintro z ⟨f, hf, rfl⟩
  let x₀ : State := Classical.choice inferInstance
  have hfstInt : Integrable (fun p : State × State => f p.1) Γ := by
    apply Integrable.of_bound
      (hf.1.comp measurable_fst).aestronglyMeasurable (|f x₀| + 1)
    exact ae_of_all Γ fun p => by
      rw [Real.norm_eq_abs]
      calc
        |f p.1| = |f x₀ + (f p.1 - f x₀)| := by ring_nf
        _ ≤ |f x₀| + |f p.1 - f x₀| := abs_add_le _ _
        _ ≤ |f x₀| + 1 := by linarith [hf.2 p.1 x₀]
  have hsndInt : Integrable (fun p : State × State => f p.2) Γ := by
    apply Integrable.of_bound
      (hf.1.comp measurable_snd).aestronglyMeasurable (|f x₀| + 1)
    exact ae_of_all Γ fun p => by
      rw [Real.norm_eq_abs]
      calc
        |f p.2| = |f x₀ + (f p.2 - f x₀)| := by ring_nf
        _ ≤ |f x₀| + |f p.2 - f x₀| := abs_add_le _ _
        _ ≤ |f x₀| + 1 := by linarith [hf.2 p.2 x₀]
  have hμ : (∫ x, f x ∂μ) = ∫ p, f p.1 ∂Γ := by
    rw [← hΓ.1]
    exact integral_map measurable_fst.aemeasurable
      hf.1.aestronglyMeasurable
  have hν : (∫ y, f y ∂ν) = ∫ p, f p.2 ∂Γ := by
    rw [← hΓ.2.1]
    exact integral_map measurable_snd.aemeasurable
      hf.1.aestronglyMeasurable
  rw [hμ, hν, ← integral_sub hfstInt hsndInt]
  calc
    |∫ p, f p.1 - f p.2 ∂Γ| ≤
        ∫ p, |f p.1 - f p.2| ∂Γ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ p, (Set.diagonal State)ᶜ.indicator
          (1 : State × State → ℝ) p ∂Γ := by
      apply integral_mono_ae (hfstInt.sub hsndInt).abs
      · exact Integrable.indicator (integrable_const 1)
          hdiagonal.compl
      · exact ae_of_all Γ fun p => by
          by_cases hp : p.1 = p.2
          · simp [hp, Set.mem_diagonal_iff]
          · simpa [Set.indicator_of_mem, Set.mem_diagonal_iff, hp]
              using hf.2 p.1 p.2
    _ = Γ.real (Set.diagonal State)ᶜ :=
      integral_indicator_one hdiagonal.compl

/-- If a coupling coalesces with probability at least `p`, its two marginals
are at total-variation distance at most `1-p`. -/
theorem tv_le_one_sub_of_probabilityCoupling_coalescence
    (μ ν : Measure State)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : Measure (State × State)) [IsProbabilityMeasure Γ]
    (hΓ : IsProbabilityCoupling μ ν Γ)
    (hdiagonal : MeasurableSet (Set.diagonal State))
    (p : ℝ) (hcoalescence : p ≤ Γ.real (Set.diagonal State)) :
    tv μ ν ≤ 1 - p := by
  calc
    tv μ ν ≤ Γ.real (Set.diagonal State)ᶜ :=
      tv_le_probabilityCoupling_disagreement μ ν Γ hΓ hdiagonal
    _ = 1 - Γ.real (Set.diagonal State) :=
      probReal_compl_eq_one_sub hdiagonal
    _ ≤ 1 - p := sub_le_sub_left hcoalescence 1

/-- A strict rowwise Dobrushin contraction admits at most one invariant
probability measure. -/
theorem invariant_probability_unique_of_row_contraction
    (K : Kernel State State) [IsMarkovKernel K]
    (π ν : Measure State)
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (r : ℝ) (hr : 0 ≤ r) (hrOne : r < 1)
    (hrow : ∀ x y, tv (K x) (K y) ≤ r)
    (hπ : K ∘ₘ π = π) (hν : K ∘ₘ ν = ν) :
    π = ν := by
  have hzeroRow : ∀ x, tv (K x) (K x) ≤ 0 := by
    intro x
    letI : IsProbabilityMeasure (K x) := inferInstance
    exact ((tv_eq_zero_iff (K x) (K x)).2 rfl).le
  have hbound :=
    (dobrushin_transfer K K π ν π ν 0 r hr hrOne
      hzeroRow hrow hπ hν).2
  have hzero : tv π ν = 0 :=
    le_antisymm (by simpa using hbound) (tv_nonneg π ν)
  exact (tv_eq_zero_iff π ν).1 hzero

/-- The same strict row contraction gives the exact geometric estimate from
an arbitrary initial probability law to an invariant law. -/
theorem iterate_to_invariant_geometric
    (K : Kernel State State) [IsMarkovKernel K]
    (μ π : Measure State)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (r : ℝ) (hr : 0 ≤ r) (hrOne : r < 1)
    (hrow : ∀ x y, tv (K x) (K y) ≤ r)
    (hπ : K ∘ₘ π = π) :
    ∀ n, tv (iterate μ K n) π ≤ r ^ n * tv μ π := by
  have hzeroRow : ∀ x, tv (K x) (K x) ≤ 0 := by
    intro x
    letI : IsProbabilityMeasure (K x) := inferInstance
    exact ((tv_eq_zero_iff (K x) (K x)).2 rfl).le
  have hπiterate : ∀ n, iterate π K n = π := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [iterate, ih, hπ]
  intro n
  have hiterate :=
    (dobrushin_transfer K K μ π π π 0 r hr hrOne
      hzeroRow hrow hπ hπ).1 n
  rw [hπiterate n] at hiterate
  simpa using hiterate

end

end MeasurableDobrushin
end Renewal
