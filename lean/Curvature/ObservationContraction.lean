import Curvature.MathlibExt.LogSumExp

/-!
# Conditional Contraction of Log-Hazard Heterogeneity (Theorem `thm:obs_renorm`)
& Cavity-Survival Quadratic Variance Bound

Built on `Curvature.MathlibExt.LogSumExp`,
this module formalizes:
* **Theorem (`thm:obs_renorm`)**: General measure-theoretic `MeasureTheory.condExp`
  conditional contraction under nested `σ`-algebras `m₂ ≤ m₁ ≤ m₀`:
  `0 ≤ ∫ J(E[z | m₂]) dμ ≤ ∫ J(E[z | m₁]) dμ ≤ ∫ J(z) dμ`,
  with strict contraction whenever `E[z | m₁] - E[z | m₂] ∉ span(1)` on a set of
  positive measure (`conditional_contraction_log_hazard_measure`).
* Static heterogeneous Poisson counterexample: `J(ln 1, ln 4) = ln(5/4) > 0`
  (`static_poisson_gap_pos`).
* Integrated cavity-survival quadratic variance bound (`cavity_survival_variance_bound`).
-/

namespace Curvature

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

/-! ### Theorem `thm:obs_renorm`: Conditional Contraction under Nested `σ`-Algebras -/

/-- The supporting plane at z, evaluated at zero, bounds the gap by the
sum of absolute coordinates. This bound also applies to conditional means. -/
theorem logHazardGap_le_sum_abs {k : ℕ} [NeZero k] (z : Fin k → ℝ) :
    logHazardGap z ≤ ∑ i, |z i| := by
  have h := (logHazardGap_support_ineq z (fun _ => 0)).1
  rw [(logHazardGap_nonneg_and_zero_iff _).2.mpr ⟨0, fun _ => rfl⟩] at h
  simp only [zero_sub, mul_neg, sum_neg_distrib] at h
  rw [← sub_eq_add_neg, sub_nonpos] at h
  refine h.trans ?_
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_softmax_sub_inv_le_one z i)

theorem integrable_logHazardGap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} [NeZero k] (z : Ω → Fin k → ℝ)
    (hz : ∀ i : Fin k, Integrable (fun ω => z ω i) μ) :
    Integrable (fun ω => logHazardGap (z ω)) μ := by
  have hm : Measurable (logHazardGap (k := k)) := by
    unfold logHazardGap
    fun_prop
  have ha : AEMeasurable z μ := aemeasurable_pi_lambda _ fun i => (hz i).aemeasurable
  refine Integrable.mono' (integrable_finsetSum univ fun i _ => (hz i).abs)
    (hm.comp_aemeasurable ha).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (logHazardGap_nonneg_and_zero_iff _).1]
  exact logHazardGap_le_sum_abs _

/-- One-step conditional Jensen inequality for `J` on any probability space `(Ω, m₀, μ)` and
sub-`σ`-algebra `m ≤ m₀`:
`∫ J(E[z | m]) dμ ≤ ∫ J(z) dμ`, with STRICT inequality whenever `z - E[z | m] ∉ span(1)`
on a set of positive measure! -/
theorem condExp_logHazardGap_le
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} [NeZero k]
    (z : Ω → Fin k → ℝ)
    (hz_int : ∀ i : Fin k, Integrable (fun ω => z ω i) μ) :
    let cz : Ω → Fin k → ℝ := fun ω i => μ[fun ω' => z ω' i | m] ω
    ∫ ω, logHazardGap (cz ω) ∂μ ≤ ∫ ω, logHazardGap (z ω) ∂μ ∧
    (0 < μ {ω | ¬ isConstVec (fun i => z ω i - cz ω i)} →
      ∫ ω, logHazardGap (cz ω) ∂μ < ∫ ω, logHazardGap (z ω) ∂μ) := by
  dsimp only
  set cz : Ω → Fin k → ℝ := fun ω i => μ[fun ω' => z ω' i | m] ω
  have hJz_int := integrable_logHazardGap z hz_int
  have hJcz_int := integrable_logHazardGap (μ := μ) cz (fun _ => integrable_condExp)
  set g : Ω → Fin k → ℝ := fun ω i => softmax (cz ω) i - 1 / (k : ℝ)
  -- Measurability of cz and g w.r.t. m
  have hcz_meas : ∀ i : Fin k, StronglyMeasurable[m] (fun ω => cz ω i) :=
    fun i => stronglyMeasurable_condExp
  have hg_meas : ∀ i : Fin k, StronglyMeasurable[m] (fun ω => g ω i) := by
    intro i
    have hsm : StronglyMeasurable[m] (fun ω => softmax (cz ω) i) := by
      unfold softmax
      have hnum : StronglyMeasurable[m] (fun ω => Real.exp (cz ω i)) :=
        Real.continuous_exp.comp_stronglyMeasurable (hcz_meas i)
      have hden : StronglyMeasurable[m] (fun ω => ∑ j : Fin k, Real.exp (cz ω j)) := by
        have h := Finset.stronglyMeasurable_sum Finset.univ fun j _ =>
          Real.continuous_exp.comp_stronglyMeasurable (hcz_meas j)
        convert h using 1
        ext ω
        simp only [Finset.sum_apply]
      exact hnum.div hden
    exact hsm.sub stronglyMeasurable_const
  -- Each linear term g_i * (z_i - cz_i) is integrable and has integral 0 by condExp!
  have hlin_int : ∀ i : Fin k, Integrable (fun ω => g ω i * (z ω i - cz ω i)) μ := by
    intro i
    have hdiff_int : Integrable (fun ω => z ω i - cz ω i) μ := (hz_int i).sub integrable_condExp
    refine Integrable.mono' hdiff_int.norm
      (((hg_meas i).mono hm).aestronglyMeasurable.mul hdiff_int.aestronglyMeasurable) ?_
    filter_upwards with ω
    simp only [Real.norm_eq_abs, abs_mul]
    have hgb := abs_softmax_sub_inv_le_one (cz ω) i
    nlinarith [abs_nonneg (z ω i - cz ω i)]
  have hlin_zero : ∀ i : Fin k, ∫ ω, g ω i * (z ω i - cz ω i) ∂μ = 0 := by
    intro i
    have hgz_int : Integrable (fun ω => g ω i * z ω i) μ := by
      refine Integrable.mono' (hz_int i).norm
        (((hg_meas i).mono hm).aestronglyMeasurable.mul (hz_int i).aestronglyMeasurable) ?_
      filter_upwards with ω
      simp only [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_softmax_sub_inv_le_one (cz ω) i, abs_nonneg (z ω i)]
    have hgcz_int : Integrable (fun ω => g ω i * cz ω i) μ := by
      refine Integrable.mono' (integrable_condExp (μ := μ) (m := m) (f := fun ω' => z ω' i)).norm
        (((hg_meas i).mono hm).aestronglyMeasurable.mul
          ((hcz_meas i).mono hm).aestronglyMeasurable) ?_
      filter_upwards with ω
      simp only [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_softmax_sub_inv_le_one (cz ω) i, abs_nonneg (cz ω i)]
    -- Pull m-measurable g_i out of conditional expectation: μ[g_i * z_i | m] =ᵐ g_i * μ[z_i | m]
    have hpull : μ[fun ω => g ω i * z ω i | m] =ᵐ[μ] fun ω => g ω i * cz ω i :=
      condExp_mul_of_stronglyMeasurable_left (hg_meas i) hgz_int (hz_int i)
    have hint_eq : ∫ ω, g ω i * z ω i ∂μ = ∫ ω, g ω i * cz ω i ∂μ := by
      calc
        ∫ ω, g ω i * z ω i ∂μ
            = ∫ ω, μ[fun ω' => g ω' i * z ω' i | m] ω ∂μ := (integral_condExp hm).symm
        _ = ∫ ω, g ω i * cz ω i ∂μ := integral_congr_ae hpull
    have hsub : (fun ω => g ω i * (z ω i - cz ω i)) =
        fun ω => g ω i * z ω i - g ω i * cz ω i := by ext ω; ring
    rw [hsub, integral_sub hgz_int hgcz_int, hint_eq, sub_self]
  -- Define pointwise nonnegative gap D(ω) = J(z ω) - (J(cz ω) + ∑ g_i (z_i - cz_i)) ≥ 0
  let D : Ω → ℝ := fun ω =>
    logHazardGap (z ω) - (logHazardGap (cz ω) + ∑ i : Fin k, g ω i * (z ω i - cz ω i))
  have hD_nonneg : ∀ ω, 0 ≤ D ω := fun ω => by
    have hsup := (logHazardGap_support_ineq (cz ω) (z ω)).1
    dsimp only [D, g]
    linarith
  have hsum_lin_int : Integrable (fun ω => ∑ i : Fin k, g ω i * (z ω i - cz ω i)) μ :=
    integrable_finsetSum Finset.univ fun i _ => hlin_int i
  have hD_int : Integrable D μ :=
    hJz_int.sub (hJcz_int.add hsum_lin_int)
  have hD_integral :
      ∫ ω, D ω ∂μ = (∫ ω, logHazardGap (z ω) ∂μ) - (∫ ω, logHazardGap (cz ω) ∂μ) := by
    have hsum0 : ∫ ω, (∑ i : Fin k, g ω i * (z ω i - cz ω i)) ∂μ = 0 := by
      rw [integral_finsetSum Finset.univ fun i _ => hlin_int i]
      exact Finset.sum_eq_zero fun i _ => hlin_zero i
    have hJcz_int' : Integrable (fun ω => logHazardGap (cz ω)) μ := hJcz_int
    have h1 := integral_sub (μ := μ)
      (f := fun ω => logHazardGap (z ω))
      (g := fun ω => logHazardGap (cz ω) + ∑ i : Fin k, g ω i * (z ω i - cz ω i))
      hJz_int (hJcz_int'.add hsum_lin_int)
    have h2 := integral_add (μ := μ)
      (f := fun ω => logHazardGap (cz ω))
      (g := fun ω => ∑ i : Fin k, g ω i * (z ω i - cz ω i))
      hJcz_int' hsum_lin_int
    dsimp only [D]
    linarith [h1, h2, hsum0]
  have hle : ∫ ω, logHazardGap (cz ω) ∂μ ≤ ∫ ω, logHazardGap (z ω) ∂μ := by
    have h0 : 0 ≤ ∫ ω, D ω ∂μ := integral_nonneg hD_nonneg
    linarith [hD_integral]
  refine ⟨hle, ?_⟩
  intro hpos_meas
  -- Prove ∫ D dμ > 0 because D(ω) > 0 on {ω | ¬ isConstVec (z ω - cz ω)} of positive measure
  have hD_pos_on : {ω | ¬ isConstVec (fun i => z ω i - cz ω i)} ⊆ {ω | 0 < D ω} := by
    intro ω hω
    have hlt := (logHazardGap_support_ineq (cz ω) (z ω)).2.mpr hω
    dsimp only [D, g, Set.mem_setOf_eq] at hlt ⊢
    linarith
  have hpos_D : 0 < μ {ω | 0 < D ω} :=
    lt_of_lt_of_le hpos_meas (measure_mono hD_pos_on)
  have hIntD_pos : 0 < ∫ ω, D ω ∂μ := by
    by_contra hnotpos
    push Not at hnotpos
    have hIntD_zero : ∫ ω, D ω ∂μ = 0 := le_antisymm hnotpos (integral_nonneg hD_nonneg)
    have hae0 : D =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hD_nonneg hD_int).mp hIntD_zero
    have hzero_meas : μ {ω | 0 < D ω} = 0 := by
      refine measure_mono_null (fun ω (hω : 0 < D ω) => ?_) hae0
      exact ne_of_gt hω
    exact (ne_of_gt hpos_D) hzero_meas
  linarith [hD_integral]

/-- **Theorem (`thm:obs_renorm` — Conditional contraction of log-hazard heterogeneity).**
For nested `σ`-algebras `m₂ ≤ m₁ ≤ m₀` on any probability space `(Ω, m₀, μ)`:
`0 ≤ E[J(E[z | m₂])] ≤ E[J(E[z | m₁])] ≤ E[J(z)]`,
with strict middle inequality whenever `E[z | m₁] - E[z | m₂] ∉ span(1)` with positive probability. -/
theorem conditional_contraction_log_hazard_measure
    {Ω : Type*} {m₂ m₁ m₀ : MeasurableSpace Ω} (h21 : m₂ ≤ m₁) (h10 : m₁ ≤ m₀)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} [NeZero k]
    (z : Ω → Fin k → ℝ)
    (hz_int : ∀ i : Fin k, Integrable (fun ω => z ω i) μ) :
    let z1 : Ω → Fin k → ℝ := fun ω i => μ[fun ω' => z ω' i | m₁] ω
    let z2 : Ω → Fin k → ℝ := fun ω i => μ[fun ω' => z ω' i | m₂] ω
    0 ≤ ∫ ω, logHazardGap (z2 ω) ∂μ ∧
    ∫ ω, logHazardGap (z2 ω) ∂μ ≤ ∫ ω, logHazardGap (z1 ω) ∂μ ∧
    ∫ ω, logHazardGap (z1 ω) ∂μ ≤ ∫ ω, logHazardGap (z ω) ∂μ ∧
    (0 < μ {ω | ¬ isConstVec (fun i => z1 ω i - z2 ω i)} →
      ∫ ω, logHazardGap (z2 ω) ∂μ < ∫ ω, logHazardGap (z1 ω) ∂μ) := by
  dsimp only
  set z1 : Ω → Fin k → ℝ := fun ω i => μ[fun ω' => z ω' i | m₁] ω
  set z2 : Ω → Fin k → ℝ := fun ω i => μ[fun ω' => z ω' i | m₂] ω
  -- Nonnegativity of coarsest expectation
  have h0 : 0 ≤ ∫ ω, logHazardGap (z2 ω) ∂μ :=
    integral_nonneg fun ω => (logHazardGap_nonneg_and_zero_iff (z2 ω)).1
  -- Fine contraction: E[J(z1)] ≤ E[J(z)]
  have hfine : ∫ ω, logHazardGap (z1 ω) ∂μ ≤ ∫ ω, logHazardGap (z ω) ∂μ :=
    (condExp_logHazardGap_le h10 z hz_int).1
  -- Tower property: μ[z1_i | m₂] =ᵐ μ[z_i | m₂] = z2_i
  have htower : ∀ i : Fin k, μ[fun ω' => z1 ω' i | m₂] =ᵐ[μ] fun ω => z2 ω i :=
    fun i => condExp_condExp_of_le h21 h10
  have htower_all : ∀ᵐ ω ∂μ, ∀ i : Fin k, μ[fun ω' => z1 ω' i | m₂] ω = z2 ω i :=
    ae_all_iff.mpr htower
  have hJ_ae_eq :
      (fun ω => logHazardGap (fun i => μ[fun ω' => z1 ω' i | m₂] ω)) =ᵐ[μ]
        (fun ω => logHazardGap (z2 ω)) := by
    filter_upwards [htower_all] with ω hω
    congr 1; ext i; exact hω i
  have hstep2 := condExp_logHazardGap_le (μ := μ) (le_trans h21 h10) z1
    (fun i => integrable_condExp)
  have hint_z2_eq :
      ∫ ω, logHazardGap (fun i => μ[fun ω' => z1 ω' i | m₂] ω) ∂μ =
        ∫ ω, logHazardGap (z2 ω) ∂μ :=
    integral_congr_ae hJ_ae_eq
  have hmid : ∫ ω, logHazardGap (z2 ω) ∂μ ≤ ∫ ω, logHazardGap (z1 ω) ∂μ := by
    linarith [hstep2.1, hint_z2_eq]
  refine ⟨h0, hmid, hfine, ?_⟩
  intro hpos_diff
  have hmeas_eq :
      μ {ω | ¬ isConstVec (fun i => z1 ω i - μ[fun ω' => z1 ω' i | m₂] ω)} =
        μ {ω | ¬ isConstVec (fun i => z1 ω i - z2 ω i)} := by
    apply measure_congr
    filter_upwards [htower_all] with ω hω
    simp only [eq_iff_iff]
    have hfun : (fun i => z1 ω i - μ[fun ω' => z1 ω' i | m₂] ω) = (fun i => z1 ω i - z2 ω i) := by
      ext i; rw [hω i]
    change (¬ isConstVec (fun i => z1 ω i - μ[fun ω' => z1 ω' i | m₂] ω)) ↔
      (¬ isConstVec (fun i => z1 ω i - z2 ω i))
    rw [hfun]
  rw [← hmeas_eq] at hpos_diff
  have hlt := hstep2.2 hpos_diff
  linarith [hint_z2_eq]

/-! ### Static Heterogeneous Poisson Counterexample (`J(ln 1, ln 4) = ln(5/4) > 0`) -/

/-- Two memoryless constant-rate Poisson clocks with rates `1` and `4` have a strictly
positive static log-hazard gap `J(ln 1, ln 4) = ln(5/4) > 0`. -/
theorem static_poisson_gap_pos :
    let z : Fin 2 → ℝ := ![Real.log 1, Real.log 4]
    logHazardGap z = Real.log (5 / 4) ∧ 0 < logHazardGap z := by
  dsimp only
  have heq : logHazardGap ![Real.log 1, Real.log 4] = Real.log (5 / 4) := by
    unfold logHazardGap
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2cast, Real.exp_log (by norm_num : (0 : ℝ) < 1),
        Real.exp_log (by norm_num : (0 : ℝ) < 4),
        Real.log_one, zero_add]
    have hlog4 : Real.log (4 : ℝ) / 2 = Real.log 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]; push_cast; ring
    rw [hlog4, ← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Real.log_pos (by norm_num)

/-! ### Cavity-Survival Quadratic Variance Bound (`eq` in Section `supp:F3`, via `LogSumExp`) -/

/-- **Cavity-survival integrated variance bound (Section `supp:F3`)**:
For any nonnegative integrable random variable `I : Ω → ℝ` with finite second moment and
mean `μ_I = ∫ I dμ`,
`0 ≤ ∫ exp(-I) dμ - exp(-μ_I) ≤ (1/2) * ∫ (I - μ_I)^2 dμ`. -/
theorem cavity_survival_variance_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (I : Ω → ℝ) (hI_nonneg : ∀ ω, 0 ≤ I ω)
    (hI_int : Integrable I μ)
    (hExp_int : Integrable (fun ω => Real.exp (-I ω)) μ)
    (hVar_int : Integrable (fun ω => (I ω - ∫ ω', I ω' ∂μ) ^ 2) μ) :
    let mI := ∫ ω, I ω ∂μ
    0 ≤ (∫ ω, Real.exp (-I ω) ∂μ) - Real.exp (-mI) ∧
    (∫ ω, Real.exp (-I ω) ∂μ) - Real.exp (-mI) ≤ (∫ ω, (I ω - mI) ^ 2 ∂μ) / 2 := by
  dsimp only
  set mI := ∫ ω, I ω ∂μ
  have hmI_nonneg : 0 ≤ mI := integral_nonneg hI_nonneg
  have hlin_int : Integrable (fun ω => Real.exp (-mI) * (I ω - mI)) μ :=
    (hI_int.sub (integrable_const mI)).const_mul (Real.exp (-mI))
  have hlin_zero : ∫ ω, Real.exp (-mI) * (I ω - mI) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hI_int (integrable_const mI), integral_const]
    simp [mI]
  have hconst_int : Integrable (fun _ : Ω => Real.exp (-mI)) μ := integrable_const _
  have hfn_int : Integrable (fun ω => Real.exp (-I ω) - Real.exp (-mI) + Real.exp (-mI) * (I ω - mI)) μ :=
    (hExp_int.sub hconst_int).add hlin_int
  have hfn_integral :
      ∫ ω, (Real.exp (-I ω) - Real.exp (-mI) + Real.exp (-mI) * (I ω - mI)) ∂μ =
        (∫ ω, Real.exp (-I ω) ∂μ) - Real.exp (-mI) := by
    have h1 := integral_add (μ := μ)
      (f := fun ω => Real.exp (-I ω) - Real.exp (-mI))
      (g := fun ω => Real.exp (-mI) * (I ω - mI))
      (hExp_int.sub hconst_int) hlin_int
    have h2 := integral_sub (μ := μ)
      (f := fun ω => Real.exp (-I ω))
      (g := fun _ => Real.exp (-mI))
      hExp_int hconst_int
    have h3 : ∫ _ : Ω, Real.exp (-mI) ∂μ = Real.exp (-mI) := by
      rw [integral_const]; simp
    linarith [h1, h2, h3, hlin_zero]
  constructor
  · rw [← hfn_integral]
    exact integral_nonneg fun ω => (cavity_survival_pointwise_bound (hI_nonneg ω) hmI_nonneg).1
  · rw [← hfn_integral, ← integral_div]
    exact integral_mono hfn_int (hVar_int.div_const 2) fun ω =>
      (cavity_survival_pointwise_bound (hI_nonneg ω) hmI_nonneg).2

end Curvature
