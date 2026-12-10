import Mathlib

/-!
# Log-Sum-Exp Convexity, Softmax Hessian & Exponential Sandwiches (`Curvature.MathlibExt.LogSumExp`)

General-purpose finite-dimensional convex analysis for the normalized log-sum-exp /
AM–GM divergence functional `J(z) = ln((1/k) ∑_i exp(z_i)) - (1/k) ∑_i z_i`, together
with a self-contained pointwise quadratic exponential sandwich.

Main reusable results:
* `isConstVec`, `softmax`, `logHazardGap`.
* `logHazardGap_shift_invariant`: invariance under common shifts `z ↦ z + c • 1`.
* `softmax_hessian_quadForm_eq_var`: `vᵀ H(z) v = Var_q(v) ≥ 0`, vanishing iff `v ∈ span(1)`.
* `logHazardGap_support_ineq`: global strict supporting-hyperplane inequality
  `J(z) ≥ J(a) + ⟨softmax a - 1/k, z - a⟩` with strictness iff `z - a ∉ span(1)`.
* `logHazardGap_nonneg_and_zero_iff`: AM–GM nonnegativity and exact zero locus `span(1)`.
* `abs_softmax_sub_inv_le_one`: uniform gradient bound `|softmax a i - 1/k| ≤ 1`.
* `exp_neg_le_one_sub_add_sq_half`: `exp(-x) ≤ 1 - x + x^2 / 2` for `x ≥ 0`.
* `cavity_survival_pointwise_bound`: `0 ≤ exp(-x) - exp(-μ) + exp(-μ)(x - μ) ≤ (x - μ)^2 / 2`
  for all `x, μ ≥ 0`.
-/

namespace Curvature

open scoped BigOperators
open Finset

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

/-- Elementary strict inequality `1 + u < exp(u)` for `u ≠ 0`. -/
lemma add_one_lt_exp_of_ne_zero {u : ℝ} (hu : u ≠ 0) : u + 1 < Real.exp u :=
  Real.add_one_lt_exp hu

/-- **Global strict supporting-hyperplane inequality for `J`** (establishing both convexity
and strict convexity modulo `span(1)` in one step):
`J(z) ≥ J(a) + ∑_i (softmax a i - 1/k) * (z i - a i)`,
with strict inequality iff `z - a ∉ span(1)`. -/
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
    have hexp_eq : Real.exp (a i) * (Real.exp sbar * Real.exp (s i - sbar)) = Real.exp (z i) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; simp only [s]; ring
    field_simp [hsum_a_ne]
    linarith [hexp_eq]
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

/-- Second-order exponential upper bound: `exp(-x) ≤ 1 - x + x^2 / 2` for `x ≥ 0`. -/
theorem exp_neg_le_one_sub_add_sq_half (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let p : ℝ := 1 + x + x ^ 2 / 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hInv : (Real.exp x)⁻¹ ≤ p⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos x) hp).2 (by
      simpa [p] using Real.quadratic_le_exp_of_nonneg hx)
  rw [Real.exp_neg]
  refine hInv.trans ?_
  rw [show p⁻¹ = 1 / p by simp]
  apply (div_le_iff₀ hp).2
  dsimp [p]
  nlinarith [sq_nonneg (x ^ 2)]

/-- Pointwise quadratic sandwich for `exp(-x)` around any `μ ≥ 0` on `x ≥ 0`:
`0 ≤ exp(-x) - exp(-μ) + exp(-μ) * (x - μ) ≤ (1/2) * (x - μ)^2`. -/
theorem cavity_survival_pointwise_bound {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ) :
    0 ≤ Real.exp (-x) - Real.exp (-μ) + Real.exp (-μ) * (x - μ) ∧
    Real.exp (-x) - Real.exp (-μ) + Real.exp (-μ) * (x - μ) ≤ (x - μ) ^ 2 / 2 := by
  have hlb : 0 ≤ Real.exp (-x) - Real.exp (-μ) + Real.exp (-μ) * (x - μ) := by
    have h1 := Real.add_one_le_exp (μ - x)
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-μ)))
    have hexp : Real.exp (-μ) * Real.exp (μ - x) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp] at hmul
    linarith
  have hub : Real.exp (-x) - Real.exp (-μ) + Real.exp (-μ) * (x - μ) ≤ (x - μ) ^ 2 / 2 := by
    rcases le_total μ x with hμx | hxμ
    · set d := x - μ
      have hd : 0 ≤ d := sub_nonneg.mpr hμx
      have hren := exp_neg_le_one_sub_add_sq_half d hd
      have hmul := mul_le_mul_of_nonneg_left hren (le_of_lt (Real.exp_pos (-μ)))
      have hexp : Real.exp (-μ) * Real.exp (-d) = Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; simp only [d]; ring
      rw [hexp] at hmul
      have hle1 : Real.exp (-μ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsq : Real.exp (-μ) * (d ^ 2 / 2) ≤ d ^ 2 / 2 := by
        nlinarith [sq_nonneg d]
      linarith
    · let ψ : ℝ → ℝ := fun t =>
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

end Curvature
