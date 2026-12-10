import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Residual-memory decomposition on a finite probability space

This file isolates the finite algebra behind the persistent-field/empirical-field
dichotomy.  The four centering identities below are precisely the identities
satisfied when `u ∘ phase` and `v ∘ phase` are conditional expectations of
`U` and `V` given the persistent phase.
-/

open scoped BigOperators

namespace Renewal.ResidualMemory

variable {Ω Phase : Type*} [Fintype Ω]

def finiteExpectation (p : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * f ω

def finiteCovariance (p : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  finiteExpectation p (fun ω => f ω * g ω) -
    finiteExpectation p f * finiteExpectation p g

def phaseResponseCovariance (p : Ω → ℝ) (phase : Ω → Phase)
    (u v : Phase → ℝ) : ℝ :=
  finiteCovariance p (u ∘ phase) (v ∘ phase)

def empiricalResidual (p : Ω → ℝ) (phase : Ω → Phase)
    (U V : Ω → ℝ) (u v : Phase → ℝ) : ℝ :=
  finiteExpectation p fun ω =>
    (U ω - u (phase ω)) * (V ω - v (phase ω))

def weightedSecondMoment (p : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  finiteExpectation p fun ω => f ω ^ 2

structure ConditionalCentering (p : Ω → ℝ) (phase : Ω → Phase)
    (U V : Ω → ℝ) (u v : Phase → ℝ) : Prop where
  mean_left : finiteExpectation p U = finiteExpectation p (u ∘ phase)
  mean_right : finiteExpectation p V = finiteExpectation p (v ∘ phase)
  cross_left :
    finiteExpectation p (fun ω => u (phase ω) * (V ω - v (phase ω))) = 0
  cross_right :
    finiteExpectation p (fun ω => (U ω - u (phase ω)) * v (phase ω)) = 0

theorem covariance_decomposition (p : Ω → ℝ) (phase : Ω → Phase)
    (U V : Ω → ℝ) (u v : Phase → ℝ)
    (h : ConditionalCentering p phase U V u v) :
    finiteCovariance p U V =
      phaseResponseCovariance p phase u v + empiricalResidual p phase U V u v := by
  have hproduct :
      finiteExpectation p (fun ω => U ω * V ω) =
        finiteExpectation p (fun ω => u (phase ω) * v (phase ω)) +
          empiricalResidual p phase U V u v := by
    have hexpand :
        finiteExpectation p (fun ω => U ω * V ω) =
          finiteExpectation p (fun ω => u (phase ω) * v (phase ω)) +
          finiteExpectation p (fun ω => u (phase ω) * (V ω - v (phase ω))) +
          finiteExpectation p (fun ω => (U ω - u (phase ω)) * v (phase ω)) +
          empiricalResidual p phase U V u v := by
      simp only [finiteExpectation, empiricalResidual, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    rw [hexpand, h.cross_left, h.cross_right]
    ring
  rw [finiteCovariance, phaseResponseCovariance, finiteCovariance, hproduct,
    h.mean_left, h.mean_right]
  simp only [Function.comp_apply]
  ring

theorem abs_finiteExpectation_mul_le (p : Ω → ℝ) (f g : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) :
    |finiteExpectation p (fun ω => f ω * g ω)| ≤
      √(weightedSecondMoment p f) * √(weightedSecondMoment p g) := by
  let F : Ω → ℝ := fun ω => √(p ω) * f ω
  let G : Ω → ℝ := fun ω => √(p ω) * g ω
  have hproduct :
      finiteExpectation p (fun ω => f ω * g ω) = ∑ ω, F ω * G ω := by
    unfold finiteExpectation F G
    apply Finset.sum_congr rfl
    intro ω _
    calc
      p ω * (f ω * g ω) = (√(p ω)) ^ 2 * (f ω * g ω) := by
        rw [Real.sq_sqrt (hp ω)]
      _ = (√(p ω) * f ω) * (√(p ω) * g ω) := by ring
  have hleft : (∑ ω, F ω ^ 2) = weightedSecondMoment p f := by
    unfold weightedSecondMoment finiteExpectation F
    apply Finset.sum_congr rfl
    intro ω _
    rw [mul_pow, Real.sq_sqrt (hp ω)]
  have hright : (∑ ω, G ω ^ 2) = weightedSecondMoment p g := by
    unfold weightedSecondMoment finiteExpectation G
    apply Finset.sum_congr rfl
    intro ω _
    rw [mul_pow, Real.sq_sqrt (hp ω)]
  have hupper := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ F G
  have hlower := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun ω => -F ω) G
  rw [hproduct, abs_le]
  constructor
  · have hlower' :
        -(∑ ω, F ω * G ω) ≤
          √(weightedSecondMoment p f) * √(weightedSecondMoment p g) := by
        simpa [hleft, hright] using hlower
    linarith
  · simpa [hleft, hright] using hupper

theorem abs_empiricalResidual_le (p : Ω → ℝ) (phase : Ω → Phase)
    (U V : Ω → ℝ) (u v : Phase → ℝ) (a b : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hU : weightedSecondMoment p (fun ω => U ω - u (phase ω)) ≤ a ^ 2)
    (hV : weightedSecondMoment p (fun ω => V ω - v (phase ω)) ≤ b ^ 2) :
    |empiricalResidual p phase U V u v| ≤ a * b := by
  have hcs := abs_finiteExpectation_mul_le p
    (fun ω => U ω - u (phase ω)) (fun ω => V ω - v (phase ω)) hp
  have hsU :
      √(weightedSecondMoment p (fun ω => U ω - u (phase ω))) ≤ a := by
    calc
      _ ≤ √(a ^ 2) := Real.sqrt_le_sqrt hU
      _ = a := Real.sqrt_sq ha
  have hsV :
      √(weightedSecondMoment p (fun ω => V ω - v (phase ω))) ≤ b := by
    calc
      _ ≤ √(b ^ 2) := Real.sqrt_le_sqrt hV
      _ = b := Real.sqrt_sq hb
  exact hcs.trans (mul_le_mul hsU hsV (Real.sqrt_nonneg _) ha)

/-- The finite persistent-field/empirical-field dichotomy.  The covariance is
the covariance of the phase responses plus an empirical error controlled by
the conditional fluctuation radii. -/
theorem persistent_field_dichotomy (p : Ω → ℝ) (phase : Ω → Phase)
    (U V : Ω → ℝ) (u v : Phase → ℝ) (a b : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcenter : ConditionalCentering p phase U V u v)
    (hU : weightedSecondMoment p (fun ω => U ω - u (phase ω)) ≤ a ^ 2)
    (hV : weightedSecondMoment p (fun ω => V ω - v (phase ω)) ≤ b ^ 2) :
    ∃ error : ℝ,
      finiteCovariance p U V = phaseResponseCovariance p phase u v + error ∧
      |error| ≤ a * b := by
  refine ⟨empiricalResidual p phase U V u v,
    covariance_decomposition p phase U V u v hcenter, ?_⟩
  exact abs_empiricalResidual_le p phase U V u v a b hp ha hb hU hV

/-- If the persistent-field responses have zero covariance, all remaining
memory is empirical and therefore has the conditional-fluctuation bound. -/
theorem covariance_le_of_phase_response_eq_zero (p : Ω → ℝ)
    (phase : Ω → Phase) (U V : Ω → ℝ) (u v : Phase → ℝ) (a b : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcenter : ConditionalCentering p phase U V u v)
    (hphase : phaseResponseCovariance p phase u v = 0)
    (hU : weightedSecondMoment p (fun ω => U ω - u (phase ω)) ≤ a ^ 2)
    (hV : weightedSecondMoment p (fun ω => V ω - v (phase ω)) ≤ b ^ 2) :
    |finiteCovariance p U V| ≤ a * b := by
  rw [covariance_decomposition p phase U V u v hcenter, hphase, zero_add]
  exact abs_empiricalResidual_le p phase U V u v a b hp ha hb hU hV

lemma sqrt_geometric_variance_product (A B d r : ℝ) (lag : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d) (hr : 0 ≤ r) :
    √(A / d) * √(B * r ^ (2 * lag) / d) =
      √(A * B) / d * r ^ lag := by
  have hpow : √(r ^ (2 * lag)) = r ^ lag := by
    rw [two_mul, pow_add, ← pow_two, Real.sqrt_sq (pow_nonneg hr lag)]
  rw [Real.sqrt_div hA, Real.sqrt_div (mul_nonneg hB (pow_nonneg hr _)),
    Real.sqrt_mul hB, hpow, Real.sqrt_mul hA]
  have hsqd : (√d) ^ 2 = d := Real.sq_sqrt hd.le
  have hsqrtd : √d ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hd)
  rw [← hsqd]
  rw [Real.sqrt_sq (Real.sqrt_nonneg d)]
  field_simp

/-- Manuscript form of the dichotomy: conditional fluctuation variances of
order `A / d` and `B * r^(2*lag) / d` yield the stated geometric
`sqrt (A*B) / d` covariance error. -/
theorem persistent_field_dichotomy_geometric (p : Ω → ℝ)
    (phase : Ω → Phase) (U V : Ω → ℝ) (u v : Phase → ℝ)
    (A B d r : ℝ) (lag : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : 0 < d) (hr : 0 ≤ r)
    (hcenter : ConditionalCentering p phase U V u v)
    (hU : weightedSecondMoment p (fun ω => U ω - u (phase ω)) ≤ A / d)
    (hV : weightedSecondMoment p (fun ω => V ω - v (phase ω)) ≤
      B * r ^ (2 * lag) / d) :
    ∃ error : ℝ,
      finiteCovariance p U V = phaseResponseCovariance p phase u v + error ∧
      |error| ≤ √(A * B) / d * r ^ lag := by
  have hUd : 0 ≤ A / d := div_nonneg hA hd.le
  have hVd : 0 ≤ B * r ^ (2 * lag) / d :=
    div_nonneg (mul_nonneg hB (pow_nonneg hr _)) hd.le
  have hU' : weightedSecondMoment p (fun ω => U ω - u (phase ω)) ≤
      (√(A / d)) ^ 2 := by
    rwa [Real.sq_sqrt hUd]
  have hV' : weightedSecondMoment p (fun ω => V ω - v (phase ω)) ≤
      (√(B * r ^ (2 * lag) / d)) ^ 2 := by
    rwa [Real.sq_sqrt hVd]
  obtain ⟨error, heq, herror⟩ := persistent_field_dichotomy p phase U V u v
    (√(A / d)) (√(B * r ^ (2 * lag) / d)) hp
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hcenter hU' hV'
  exact ⟨error, heq,
    herror.trans_eq (sqrt_geometric_variance_product A B d r lag hA hB hd hr)⟩

theorem phase_response_ne_zero_of_bound_lt_covariance (p : Ω → ℝ)
    (phase : Ω → Phase) (U V : Ω → ℝ) (u v : Phase → ℝ) (a b : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcenter : ConditionalCentering p phase U V u v)
    (hU : weightedSecondMoment p (fun ω => U ω - u (phase ω)) ≤ a ^ 2)
    (hV : weightedSecondMoment p (fun ω => V ω - v (phase ω)) ≤ b ^ 2)
    (hlarge : a * b < |finiteCovariance p U V|) :
    phaseResponseCovariance p phase u v ≠ 0 := by
  intro hzero
  have hsmall := covariance_le_of_phase_response_eq_zero p phase U V u v a b
    hp ha hb hcenter hzero hU hV
  exact (not_lt_of_ge hsmall) hlarge

end Renewal.ResidualMemory
