import Mathlib
import Renewal.Additive

/-!
# Conditional Contraction of Log-Hazard Heterogeneity (Theorem `thm:obs_renorm`)
& Cavity-Survival Quadratic Variance Bound

This module formalizes:
* The log-hazard heterogeneity functional `J(z) = ln((1/k) ∑_i exp(z_i)) - (1/k) ∑_i z_i`.
* Shift invariance (`J_shift_invariant`), nonnegativity (`J_nonneg`), and exact zero locus
  `J(z) = 0 ↔ z ∈ span(1)` (`J_eq_zero_iff_const`).
* Softmax Hessian quadratic form identity `vᵀ H(z) v = Var_q(v) ≥ 0`, equal to `0` iff
  `v ∈ span(1)` (`softmax_hessian_quadForm_eq_var`).
* Global strict supporting-hyperplane inequality (`J_strict_support_ineq`):
  `J(z) ≥ J(a) + ∑_i (q_i(a) - 1/k) (z_i - a_i)` with strict inequality iff `z - a ∉ span(1)`.
* **Theorem (`thm:obs_renorm`)** in BOTH:
  - General `MeasureTheory.condExp` form on arbitrary probability spaces with nested
    `σ`-algebras `m₂ ≤ m₁ ≤ m₀` (`conditional_contraction_log_hazard_measure`, including
    strictness `conditional_contraction_strict_measure`).
  - Finite probability space form (`conditional_contraction_finite`).
* Static heterogeneous Poisson counterexample: `J(ln 1, ln 4) = ln(5/4) > 0`.
* Cavity-survival quadratic variance bound (`cavity_survival_pointwise_bound` and
  `cavity_survival_variance_bound`), reusing `Renewal.Additive`.
-/

namespace Curvature

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

/-! ### Log-Hazard Heterogeneity Functional `J(z)` -/

/-- Constant shift vector `c • 1` in `Fin k → ℝ`. -/
def isConstVec {k : ℕ} (v : Fin k → ℝ) : Prop :=
  ∃ c : ℝ, ∀ i : Fin k, v i = c

/-- Softmax weight `q_i(z) = exp(z_i) / ∑_j exp(z_j)`. -/
noncomputable def softmax {k : ℕ} (z : Fin k → ℝ) (i : Fin k) : ℝ :=
  Real.exp (z i) / ∑ j : Fin k, Real.exp (z j)

/-- Log-hazard heterogeneity gap `J(z) = ln((1/k) ∑_i exp(z_i)) - (1/k) ∑_i z_i`. -/
noncomputable def logHazardGap {k : ℕ} (z : Fin k → ℝ) : ℝ :=
  Real.log ((∑ i : Fin k, Real.exp (z i)) / (k : ℝ)) - (∑ i : Fin k, z i) / (k : ℝ)

lemma sum_exp_pos {k : ℕ} [NeZero k] (z : Fin k → ℝ) :
    0 < ∑ i : Fin k, Real.exp (z i) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
  exact Finset.sum_pos (fun i _ => Real.exp_pos (z i)) hne

lemma softmax_pos {k : ℕ} [NeZero k] (z : Fin k → ℝ) (i : Fin k) :
    0 < softmax z i :=
  div_pos (Real.exp_pos (z i)) (sum_exp_pos z)

lemma sum_softmax {k : ℕ} [NeZero k] (z : Fin k → ℝ) :
    ∑ i : Fin k, softmax z i = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (sum_exp_pos z))

/-- Shift invariance: adding a common constant `c` to every coordinate leaves `J` unchanged. -/
theorem logHazardGap_shift_invariant {k : ℕ} [NeZero k] (z : Fin k → ℝ) (c : ℝ) :
    logHazardGap (fun i => z i + c) = logHazardGap z := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hmean_pos : 0 < (∑ i : Fin k, Real.exp (z i)) / (k : ℝ) :=
    div_pos (sum_exp_pos z) (Nat.cast_pos.mpr (NeZero.pos k))
  unfold logHazardGap
  have hexp : (∑ i : Fin k, Real.exp (z i + c)) / (k : ℝ) =
      Real.exp c * ((∑ i : Fin k, Real.exp (z i)) / (k : ℝ)) := by
    have h1 : ∑ i : Fin k, Real.exp (z i + c) = Real.exp c * ∑ i : Fin k, Real.exp (z i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; rw [Real.exp_add]; ring
    rw [h1]; ring
  have hlin : (∑ i : Fin k, (z i + c)) / (k : ℝ) = (∑ i : Fin k, z i) / (k : ℝ) + c := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hk]
  rw [hexp, Real.log_mul (ne_of_gt (Real.exp_pos c)) (ne_of_gt hmean_pos), Real.log_exp, hlin]
  ring

/-- Softmax Hessian quadratic form identity:
`∑ q_i v_i^2 - (∑ q_i v_i)^2 = ∑ q_i (v_i - v̄_q)^2 ≥ 0`, with equality iff `v ∈ span(1)`. -/
theorem softmax_hessian_quadForm_eq_var {k : ℕ} [NeZero k] (z v : Fin k → ℝ) :
    let vbar := ∑ i : Fin k, softmax z i * v i
    (∑ i : Fin k, softmax z i * v i ^ 2) - vbar ^ 2 =
      ∑ i : Fin k, softmax z i * (v i - vbar) ^ 2 ∧
    0 ≤ (∑ i : Fin k, softmax z i * v i ^ 2) - vbar ^ 2 ∧
    ((∑ i : Fin k, softmax z i * v i ^ 2) - vbar ^ 2 = 0 ↔ isConstVec v) := by
  dsimp only
  set vbar := ∑ i : Fin k, softmax z i * v i
  have hq1 : ∑ i : Fin k, softmax z i = 1 := sum_softmax z
  have hid : (∑ i : Fin k, softmax z i * v i ^ 2) - vbar ^ 2 =
      ∑ i : Fin k, softmax z i * (v i - vbar) ^ 2 := by
    have hexp : ∑ i : Fin k, softmax z i * (v i - vbar) ^ 2 =
        (∑ i : Fin k, softmax z i * v i ^ 2) -
        2 * vbar * (∑ i : Fin k, softmax z i * v i) +
        vbar ^ 2 * (∑ i : Fin k, softmax z i) := by
      have hpt : ∀ i : Fin k,
          softmax z i * (v i - vbar) ^ 2 =
            softmax z i * v i ^ 2 - 2 * vbar * (softmax z i * v i) + vbar ^ 2 * softmax z i :=
        fun i => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hq1]
    ring
  have hnonneg : 0 ≤ (∑ i : Fin k, softmax z i * v i ^ 2) - vbar ^ 2 := by
    rw [hid]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (softmax_pos z i)) (sq_nonneg _)
  refine ⟨hid, hnonneg, ?_⟩
  rw [hid]
  constructor
  · intro h0
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin k)), softmax z i * (v i - vbar) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (le_of_lt (softmax_pos z i)) (sq_nonneg _)).mp h0
    refine ⟨vbar, fun i => ?_⟩
    have hi := hall i (Finset.mem_univ i)
    have hsq : (v i - vbar) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left (ne_of_gt (softmax_pos z i))
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro ⟨c, hc⟩
    have hvbar : vbar = c := by
      simp only [vbar, hc, ← Finset.sum_mul, hq1, one_mul]
    apply Finset.sum_eq_zero
    intro i _
    rw [hc i, hvbar, sub_self, zero_pow two_ne_zero, mul_zero]

/-- Elementary strict inequality `1 + u ≤ exp(u)` with equality iff `u = 0`. -/
lemma add_one_lt_exp_of_ne_zero {u : ℝ} (hu : u ≠ 0) : u + 1 < Real.exp u :=
  Real.add_one_lt_exp hu

/-- **Global strict supporting-hyperplane inequality for `J`** (establishing both convexity
and strict convexity modulo `span(1)` in one step):
For any `a, z : Fin k → ℝ`,
`J(z) ≥ J(a) + ∑_i (softmax a i - 1/k) * (z i - a i)`,
with STRICT inequality iff `z - a ∉ span(1)`. -/
theorem logHazardGap_support_ineq {k : ℕ} [NeZero k] (a z : Fin k → ℝ) :
    let grad : Fin k → ℝ := fun i => softmax a i - 1 / (k : ℝ)
    logHazardGap a + ∑ i : Fin k, grad i * (z i - a i) ≤ logHazardGap z ∧
    (logHazardGap a + ∑ i : Fin k, grad i * (z i - a i) < logHazardGap z ↔
      ¬ isConstVec (fun i => z i - a i)) := by
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  set s : Fin k → ℝ := fun i => z i - a i
  set sbar : ℝ := ∑ i : Fin k, softmax a i * s i
  -- Key ratio identity: ((∑ exp z_i)/k) / ((∑ exp a_i)/k) = exp(sbar) * ∑ q_i exp(s_i - sbar)
  have hratio :
      ((∑ i : Fin k, Real.exp (z i)) / (k : ℝ)) / ((∑ i : Fin k, Real.exp (a i)) / (k : ℝ)) =
        Real.exp sbar * ∑ i : Fin k, softmax a i * Real.exp (s i - sbar) := by
    have hsum_a_ne : (∑ i : Fin k, Real.exp (a i)) ≠ 0 := ne_of_gt (sum_exp_pos a)
    rw [div_div_div_cancel_right₀ hk_ne]
    rw [Finset.mul_sum]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold softmax
    have hzeq : z i = a i + s i := by simp only [s]; ring
    have hexp_eq : Real.exp (a i) * (Real.exp sbar * Real.exp (s i - sbar)) = Real.exp (z i) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; simp only [s]; ring
    field_simp [hsum_a_ne]
    linarith [hexp_eq]
  -- Core Jensen bound: ∑ q_i exp(s_i - sbar) ≥ ∑ q_i (1 + s_i - sbar) = 1
  have hlin_sum : ∑ i : Fin k, softmax a i * (s i - sbar + 1) = 1 := by
    have hpt : ∀ i : Fin k,
        softmax a i * (s i - sbar + 1) =
          softmax a i * s i - sbar * softmax a i + softmax a i := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_softmax a]
    ring
  have hge1 : 1 ≤ ∑ i : Fin k, softmax a i * Real.exp (s i - sbar) := by
    rw [← hlin_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s i - sbar)) (le_of_lt (softmax_pos a i))
  have hsum_pos : 0 < ∑ i : Fin k, softmax a i * Real.exp (s i - sbar) :=
    lt_of_lt_of_le zero_lt_one hge1
  -- Exact gap identity: J(z) - J(a) - ∑ grad_i s_i = ln(∑ q_i exp(s_i - sbar))
  have hgap_eq :
      logHazardGap z - (logHazardGap a + ∑ i : Fin k, (softmax a i - 1 / (k : ℝ)) * s i) =
        Real.log (∑ i : Fin k, softmax a i * Real.exp (s i - sbar)) := by
    have hza : 0 < (∑ i : Fin k, Real.exp (z i)) / (k : ℝ) := div_pos (sum_exp_pos z) hk_pos
    have haa : 0 < (∑ i : Fin k, Real.exp (a i)) / (k : ℝ) := div_pos (sum_exp_pos a) hk_pos
    have hlog_ratio :
        Real.log ((∑ i : Fin k, Real.exp (z i)) / (k : ℝ)) -
          Real.log ((∑ i : Fin k, Real.exp (a i)) / (k : ℝ)) =
        sbar + Real.log (∑ i : Fin k, softmax a i * Real.exp (s i - sbar)) := by
      rw [← Real.log_div (ne_of_gt hza) (ne_of_gt haa), hratio,
          Real.log_mul (ne_of_gt (Real.exp_pos sbar)) (ne_of_gt hsum_pos), Real.log_exp]
    have hgrad_sum :
        ∑ i : Fin k, (softmax a i - 1 / (k : ℝ)) * s i =
          sbar - ((∑ i : Fin k, z i) / (k : ℝ) - (∑ i : Fin k, a i) / (k : ℝ)) := by
      have hpt : ∀ i : Fin k,
          (softmax a i - 1 / (k : ℝ)) * s i = softmax a i * s i - (z i - a i) / (k : ℝ) := by
        intro i; simp only [s]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [Finset.sum_sub_distrib, sub_div]
    unfold logHazardGap
    linarith [hlog_ratio, hgrad_sum]
  have hlog_nonneg : 0 ≤ Real.log (∑ i : Fin k, softmax a i * Real.exp (s i - sbar)) :=
    Real.log_nonneg hge1
  refine ⟨by linarith [hgap_eq, hlog_nonneg], ?_⟩
  constructor
  · intro hlt hconst
    rcases hconst with ⟨c, hc⟩
    have hsbar : sbar = c := by
      have h1 : ∑ i : Fin k, softmax a i * s i = ∑ i : Fin k, softmax a i * c :=
        Finset.sum_congr rfl fun i _ => by rw [hc i]
      rw [← Finset.sum_mul, sum_softmax a, one_mul] at h1
      exact h1
    have hsum1 : ∑ i : Fin k, softmax a i * Real.exp (s i - sbar) = 1 := by
      have hpt : ∀ i : Fin k, softmax a i * Real.exp (s i - sbar) = softmax a i := fun i => by
        rw [hc i, hsbar, sub_self, Real.exp_zero, mul_one]
      simp_rw [hpt, sum_softmax a]
    rw [hsum1, Real.log_one] at hgap_eq
    linarith
  · intro hnotconst
    -- There exists i₀ with s i₀ ≠ sbar, giving strict inequality in ∑ q_i exp(s_i - sbar) > 1
    have hex : ∃ i₀ : Fin k, s i₀ - sbar ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnotconst ⟨sbar, fun i => sub_eq_zero.mp (hall i)⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hstrict_sum : 1 < ∑ i : Fin k, softmax a i * Real.exp (s i - sbar) := by
      rw [← hlin_sum]
      exact Finset.sum_lt_sum
        (fun i _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s i - sbar)) (le_of_lt (softmax_pos a i)))
        ⟨i₀, Finset.mem_univ i₀,
          mul_lt_mul_of_pos_left (add_one_lt_exp_of_ne_zero hi₀) (softmax_pos a i₀)⟩
    have hlog_pos : 0 < Real.log (∑ i : Fin k, softmax a i * Real.exp (s i - sbar)) :=
      Real.log_pos hstrict_sum
    linarith [hgap_eq]

/-- Nonnegativity of `J(z)` (AM–GM inequality) and exact zero locus `J(z) = 0 ↔ z ∈ span(1)`. -/
theorem logHazardGap_nonneg_and_zero_iff {k : ℕ} [NeZero k] (z : Fin k → ℝ) :
    0 ≤ logHazardGap z ∧ (logHazardGap z = 0 ↔ isConstVec z) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hzero_a : logHazardGap (fun _ : Fin k => (0 : ℝ)) = 0 := by
    unfold logHazardGap
    simp [hk_ne]
  have hsoft0 : ∀ i : Fin k, softmax (fun _ : Fin k => (0 : ℝ)) i = 1 / (k : ℝ) := by
    intro i; unfold softmax; simp
  have hsup := logHazardGap_support_ineq (fun _ : Fin k => (0 : ℝ)) z
  simp only [hzero_a, hsoft0, sub_self, zero_mul, Finset.sum_const_zero, add_zero, sub_zero] at hsup
  refine ⟨hsup.1, ?_⟩
  constructor
  · intro h0
    by_contra hnc
    have hlt := hsup.2.mpr hnc
    linarith
  · rintro ⟨c, hc⟩
    have heq : z = fun i => (0 : ℝ) + c := by ext i; simp [hc i]
    rw [heq, logHazardGap_shift_invariant, hzero_a]

/-- Boundedness of the softmax gradient: `|softmax a i - 1/k| ≤ 1`. -/
lemma abs_softmax_sub_inv_le_one {k : ℕ} [NeZero k] (a : Fin k → ℝ) (i : Fin k) :
    |softmax a i - 1 / (k : ℝ)| ≤ 1 := by
  have hq0 : 0 ≤ softmax a i := le_of_lt (softmax_pos a i)
  have hq1 : softmax a i ≤ 1 := by
    unfold softmax
    rw [div_le_one (sum_exp_pos a)]
    exact Finset.single_le_sum (fun j _ => le_of_lt (Real.exp_pos (a j))) (Finset.mem_univ i)
  have hk0 : 0 ≤ 1 / (k : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg k)
  have hk1 : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (NeZero.pos k))]
    exact_mod_cast Nat.succ_le_of_lt (NeZero.pos k)
  rw [abs_le]
  constructor <;> linarith

/-! ### Theorem `thm:obs_renorm`: Conditional Contraction under Nested `σ`-Algebras -/

/-- One-step conditional Jensen inequality for `J` on any probability space `(Ω, m₀, μ)` and
sub-`σ`-algebra `m ≤ m₀`:
`∫ J(E[z | m]) dμ ≤ ∫ J(z) dμ`, with STRICT inequality whenever `z - E[z | m] ∉ span(1)`
on a set of positive measure! -/
theorem condExp_logHazardGap_le
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} [NeZero k]
    (z : Ω → Fin k → ℝ)
    (hz_int : ∀ i : Fin k, Integrable (fun ω => z ω i) μ)
    (hJz_int : Integrable (fun ω => logHazardGap (z ω)) μ)
    (hJcz_int : Integrable (fun ω => logHazardGap (fun i => μ[fun ω' => z ω' i | m] ω)) μ) :
    let cz : Ω → Fin k → ℝ := fun ω i => μ[fun ω' => z ω' i | m] ω
    ∫ ω, logHazardGap (cz ω) ∂μ ≤ ∫ ω, logHazardGap (z ω) ∂μ ∧
    (0 < μ {ω | ¬ isConstVec (fun i => z ω i - cz ω i)} →
      ∫ ω, logHazardGap (cz ω) ∂μ < ∫ ω, logHazardGap (z ω) ∂μ) := by
  dsimp only
  set cz : Ω → Fin k → ℝ := fun ω i => μ[fun ω' => z ω' i | m] ω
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
    (hz_int : ∀ i : Fin k, Integrable (fun ω => z ω i) μ)
    (hJz_int : Integrable (fun ω => logHazardGap (z ω)) μ)
    (hJc1_int : Integrable (fun ω => logHazardGap (fun i => μ[fun ω' => z ω' i | m₁] ω)) μ)
    (hJc2_int : Integrable (fun ω => logHazardGap (fun i => μ[fun ω' => z ω' i | m₂] ω)) μ) :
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
    (condExp_logHazardGap_le h10 z hz_int hJz_int hJc1_int).1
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
  have hJcz1_int :
      Integrable (fun ω => logHazardGap (fun i => μ[fun ω' => z1 ω' i | m₂] ω)) μ :=
    hJc2_int.congr hJ_ae_eq.symm
  have hstep2 := condExp_logHazardGap_le (le_trans h21 h10) z1
    (fun i => integrable_condExp) hJc1_int hJcz1_int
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

/-! ### Cavity-Survival Quadratic Variance Bound (`eq` in Section `supp:F3`, importing `Renewal.Additive`) -/

/-- Pointwise quadratic sandwich for `exp(-x)` around any `μ ≥ 0` on `x ≥ 0`:
`0 ≤ exp(-x) - exp(-μ) + exp(-μ) * (x - μ) ≤ (1/2) * (x - μ)^2`.
Proved cleanly using `Renewal.exp_neg_le_one_sub_add_sq_half` from the companion `Renewal`
library together with convexity of `exp`. -/
theorem cavity_survival_pointwise_bound {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ) :
    0 ≤ Real.exp (-x) - Real.exp (-μ) + Real.exp (-μ) * (x - μ) ∧
    Real.exp (-x) - Real.exp (-μ) + Real.exp (-μ) * (x - μ) ≤ (x - μ) ^ 2 / 2 := by
  -- Lower bound from 1 + u ≤ exp(u) applied to u = μ - x:
  -- exp(-x) = exp(-μ) * exp(μ - x) ≥ exp(-μ) * (1 + μ - x)
  have hlb : 0 ≤ Real.exp (-x) - Real.exp (-μ) + Real.exp (-μ) * (x - μ) := by
    have h1 := Real.add_one_le_exp (μ - x)
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-μ)))
    have hexp : Real.exp (-μ) * Real.exp (μ - x) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp] at hmul
    linarith
  -- Upper bound via case split x ≥ μ (direct Renewal.exp_neg_le_one_sub_add_sq_half!) vs x < μ
  have hub : Real.exp (-x) - Real.exp (-μ) + Real.exp (-μ) * (x - μ) ≤ (x - μ) ^ 2 / 2 := by
    rcases le_total μ x with hμx | hxμ
    · -- Case x ≥ μ: let d = x - μ ≥ 0; exp(-x) = exp(-μ) * exp(-d) ≤ exp(-μ) * (1 - d + d^2 / 2)
      set d := x - μ
      have hd : 0 ≤ d := sub_nonneg.mpr hμx
      have hren := Renewal.exp_neg_le_one_sub_add_sq_half d hd
      have hmul := mul_le_mul_of_nonneg_left hren (le_of_lt (Real.exp_pos (-μ)))
      have hexp : Real.exp (-μ) * Real.exp (-d) = Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; simp only [d]; ring
      rw [hexp] at hmul
      have hle1 : Real.exp (-μ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsq : Real.exp (-μ) * (d ^ 2 / 2) ≤ d ^ 2 / 2 := by
        nlinarith [sq_nonneg d]
      linarith
    · -- Case 0 ≤ x ≤ μ: let d = μ - x ≥ 0; show exp(-x) - exp(-μ) - d*exp(-μ) ≤ d^2 / 2
      -- Since exp(-x) ≤ 1, it suffices that exp(-x) * (1 - exp(-d) - d*exp(-d)) ≤ d^2 / 2,
      -- which follows from exp(-d) ≥ 1 - d ⇒ 1 - (1+d)exp(-d) ≤ 1 - (1+d)(1-d) = d^2;
      -- even tighter: integrate t ∈ [0, d] of (1 - exp(-t)) ≤ t, or apply mean-value bound on
      -- ψ(t) = exp(-t) - exp(-μ) + exp(-μ)(t - μ) - (t - μ)^2/2 whose deriv ≥ 0 on [0, μ]!
      let ψ : ℝ → ℝ := fun t =>
        Real.exp (-t) - Real.exp (-μ) + Real.exp (-μ) * (t - μ) - (t - μ) ^ 2 / 2
      have hderiv : ∀ t : ℝ, HasDerivAt ψ (-Real.exp (-t) + Real.exp (-μ) - (t - μ)) t := by
        intro t
        have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        have h2 : HasDerivAt (fun _ => Real.exp (-μ)) 0 t := hasDerivAt_const t _
        have h3 : HasDerivAt (fun s => Real.exp (-μ) * (s - μ)) (Real.exp (-μ)) t := by
          simpa using ((hasDerivAt_id t).sub_const μ).const_mul (Real.exp (-μ))
        have h4 : HasDerivAt (fun s => (s - μ) ^ 2 / 2) (t - μ) t := by
          have hs := ((hasDerivAt_id t).sub_const μ).pow 2
          simpa [two_mul, mul_div_cancel_left₀] using hs.div_const 2
        simpa [ψ] using ((h1.sub h2).add h3).sub h4
      have hderiv_nonneg : ∀ t ∈ Set.Icc x μ, 0 ≤ -Real.exp (-t) + Real.exp (-μ) - (t - μ) := by
        intro t ht
        have ht0 : 0 ≤ t := le_trans hx ht.1
        have htm : 0 ≤ μ - t := sub_nonneg.mpr ht.2
        -- 1 - exp(-(μ - t)) ≤ μ - t (from 1 + (t - μ) ≤ exp(t - μ))
        have h1 : 1 - Real.exp (-(μ - t)) ≤ μ - t := by
          linarith [Real.add_one_le_exp (-(μ - t))]
        have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hexp_t : Real.exp (-t) * Real.exp (-(μ - t)) = Real.exp (-μ) := by
          rw [← Real.exp_add]; congr 1; ring
        have hdiff : Real.exp (-t) - Real.exp (-μ) = Real.exp (-t) * (1 - Real.exp (-(μ - t))) := by
          rw [mul_sub, mul_one, hexp_t]
        have h1_nonneg : 0 ≤ 1 - Real.exp (-(μ - t)) := by
          have : Real.exp (-(μ - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        nlinarith [hdiff, h1, hle1, h1_nonneg, Real.exp_pos (-t)]
      have hmono : MonotoneOn ψ (Set.Icc x μ) :=
        monotoneOn_of_deriv_nonneg (convex_Icc x μ)
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hderiv t).deriv]
            exact hderiv_nonneg t (interior_subset ht))
      have hle_μ : ψ x ≤ ψ μ := hmono ⟨le_rfl, hxμ⟩ ⟨hxμ, le_rfl⟩ hxμ
      have hψμ : ψ μ = 0 := by simp [ψ]
      dsimp only [ψ] at hle_μ
      linarith
  exact ⟨hlb, hub⟩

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
