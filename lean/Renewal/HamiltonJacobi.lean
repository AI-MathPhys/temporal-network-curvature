import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.MetricSpace.Bounded

/-! # Finite-dimensional Poisson primal--dual algebra

This module proves the pointwise Poisson entropy identity, its finite-sum
primal--dual form, and an abstract finite-dimensional Hamilton--Jacobi
subsolution certificate.  These are kernel proofs and do not use `PathLDP`.
-/

open scoped BigOperators ContDiff
open Finset MeasureTheory Filter Topology Bornology

namespace Renewal
namespace HamiltonJacobi

/-- Global second-order exponential remainder bound.  This is the scalar
Taylor estimate used by the finite-bin Hamiltonian consistency argument. -/
theorem abs_exp_sub_one_sub_id_le_global (x : ℝ) :
    |Real.exp x - 1 - x| ≤ Real.exp |x| * x ^ 2 / 2 := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := Real.exp) (x₀ := 0) (x := x) (n := 1) (Ne.symm hx)
        Real.contDiff_exp.contDiffOn
  have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) x) :=
    uniqueDiffOn_Icc (by grind)
  have hwithin : iteratedDerivWithin 1 Real.exp (Set.uIcc (0 : ℝ) x) 0 = 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      Real.contDiff_exp.contDiffAt Set.left_mem_uIcc]
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    simp
  have htaylor :
      taylorWithinEval Real.exp 1 (Set.uIcc (0 : ℝ) x) 0 x = 1 + x := by
    rw [taylorWithinEval_succ]
    simp [hwithin]
  have hiter : iteratedDeriv 2 Real.exp ξ = Real.exp ξ := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  have hrem' : Real.exp x - 1 - x = Real.exp ξ * x ^ 2 / 2 := by
    calc
      Real.exp x - 1 - x = Real.exp x - (1 + x) := by ring
      _ = Real.exp x -
          taylorWithinEval Real.exp 1 (Set.uIcc (0 : ℝ) x) 0 x := by
        rw [htaylor]
      _ = Real.exp ξ * x ^ 2 / 2 := by
        simpa [hiter] using hrem
  have hξle : ξ ≤ |x| := by
    rcases lt_or_gt_of_ne hx with hxneg | hxpos
    · rw [Set.uIoo_of_ge hxneg.le] at hξ
      have : ξ < 0 := hξ.2
      exact this.le.trans (abs_nonneg x)
    · rw [Set.uIoo_of_le hxpos.le] at hξ
      have hξx : ξ < x := hξ.2
      simpa [abs_of_pos hxpos] using hξx.le
  rw [hrem', abs_of_nonneg (by positivity)]
  gcongr

/-- Algebraic aggregation step in the manuscript's local quadratic
Hamilton--Jacobi exit certificate. Once Taylor's theorem and the Lyapunov
matrix inequality provide the displayed linear and nonlinear bounds, the
numerical certificate condition forces the complete Hamiltonian to be
nonpositive. -/
theorem quadratic_exit_hamiltonian_nonpos_of_bounds
    (kappa q0 Pnorm Cb radius Bxi Rstar ynorm linearPart nonlinearPart : ℝ)
    (hkappa : 0 ≤ kappa)
    (hlinear : linearPart ≤
      -kappa * q0 * ynorm ^ 2 +
        kappa * Pnorm * Cb * radius * ynorm ^ 2)
    (hnonlinear : nonlinearPart ≤
      2 * kappa ^ 2 * Pnorm ^ 2 * Bxi ^ 2 * Rstar *
        Real.exp (2 * kappa * Bxi * Pnorm * radius) * ynorm ^ 2)
    (hcertificate :
      Pnorm * Cb * radius +
          2 * kappa * Pnorm ^ 2 * Bxi ^ 2 * Rstar *
            Real.exp (2 * kappa * Bxi * Pnorm * radius) ≤ q0) :
    linearPart + nonlinearPart ≤ 0 := by
  have hscale : 0 ≤ kappa * ynorm ^ 2 :=
    mul_nonneg hkappa (sq_nonneg ynorm)
  have hscaled := mul_le_mul_of_nonneg_left hcertificate hscale
  have hscaled' :
      kappa * Pnorm * Cb * radius * ynorm ^ 2 +
          2 * kappa ^ 2 * Pnorm ^ 2 * Bxi ^ 2 * Rstar *
            Real.exp (2 * kappa * Bxi * Pnorm * radius) * ynorm ^ 2 ≤
        kappa * q0 * ynorm ^ 2 := by
    calc
      kappa * Pnorm * Cb * radius * ynorm ^ 2 +
          2 * kappa ^ 2 * Pnorm ^ 2 * Bxi ^ 2 * Rstar *
            Real.exp (2 * kappa * Bxi * Pnorm * radius) * ynorm ^ 2 =
          (kappa * ynorm ^ 2) *
            (Pnorm * Cb * radius +
              2 * kappa * Pnorm ^ 2 * Bxi ^ 2 * Rstar *
                Real.exp (2 * kappa * Bxi * Pnorm * radius)) := by ring
      _ ≤ (kappa * ynorm ^ 2) * q0 := hscaled
      _ = kappa * q0 * ynorm ^ 2 := by ring
  linarith

/-- One finite-volume aging channel differs from its continuum transport
derivative by the derivative-modulus error plus the exact exponential Taylor
remainder appearing in the manuscript. -/
theorem exp_difference_quotient_error
    (h Δ derivative omega L : ℝ)
    (hh : 0 < h) (hL : 0 ≤ L)
    (hlinear : |Δ / h - derivative| ≤ omega)
    (hDelta : |Δ| ≤ h * L) :
    |(Real.exp Δ - 1) / h - derivative| ≤
      omega + h / 2 * Real.exp (h * L) * L ^ 2 := by
  have hsquare : Δ ^ 2 ≤ (h * L) ^ 2 := by
    have := (sq_le_sq₀ (abs_nonneg Δ) (mul_nonneg hh.le hL)).mpr hDelta
    simpa [sq_abs] using this
  have hexp : Real.exp |Δ| ≤ Real.exp (h * L) :=
    Real.exp_le_exp.mpr hDelta
  have hrem :
      |(Real.exp Δ - 1 - Δ) / h| ≤
        h / 2 * Real.exp (h * L) * L ^ 2 := by
    rw [abs_div, abs_of_pos hh]
    calc
      |Real.exp Δ - 1 - Δ| / h ≤
          (Real.exp |Δ| * Δ ^ 2 / 2) / h := by
        exact div_le_div_of_nonneg_right
          (abs_exp_sub_one_sub_id_le_global Δ) hh.le
      _ ≤ (Real.exp (h * L) * (h * L) ^ 2 / 2) / h := by
        gcongr
      _ = h / 2 * Real.exp (h * L) * L ^ 2 := by
        field_simp [hh.ne']
  have hsplit :
      (Real.exp Δ - 1) / h - derivative =
        (Δ / h - derivative) + (Real.exp Δ - 1 - Δ) / h := by
    field_simp [hh.ne']
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hlinear hrem)

/-- Uniform finite-bin transport-Hamiltonian consistency after averaging
the channelwise Taylor estimate against an arbitrary probability vector.
The reset Hamiltonians cancel exactly in the manuscript, so this is the
entire remaining error term. -/
theorem finite_bin_transport_consistency
    (K : ℕ) (weights increment derivative : Fin K → ℝ)
    (h omega L : ℝ) (hh : 0 < h) (homega : 0 ≤ omega) (hL : 0 ≤ L)
    (hweights : ∀ j, 0 ≤ weights j)
    (hweightsSum : ∑ j, weights j ≤ 1)
    (hlinear : ∀ j, |increment j / h - derivative j| ≤ omega)
    (hincrement : ∀ j, |increment j| ≤ h * L) :
    |∑ j, weights j *
        ((Real.exp (increment j) - 1) / h - derivative j)| ≤
      omega + h / 2 * Real.exp (h * L) * L ^ 2 := by
  let E := omega + h / 2 * Real.exp (h * L) * L ^ 2
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  calc
    |∑ j, weights j *
        ((Real.exp (increment j) - 1) / h - derivative j)| ≤
        ∑ j, |weights j *
          ((Real.exp (increment j) - 1) / h - derivative j)| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ j, weights j *
        |(Real.exp (increment j) - 1) / h - derivative j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (hweights j)]
    _ ≤ ∑ j, weights j * E := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (exp_difference_quotient_error h (increment j) (derivative j)
          omega L hh hL (hlinear j) (hincrement j)) (hweights j)
    _ = (∑ j, weights j) * E := by
      rw [Finset.sum_mul]
    _ ≤ 1 * E := mul_le_mul_of_nonneg_right hweightsSum hE
    _ = E := one_mul E
    _ = omega + h / 2 * Real.exp (h * L) * L ^ 2 := rfl

/-- The derivative modulus and derivative sup norm supply both hypotheses
of the channelwise consistency estimate by the mean value theorem. -/
theorem difference_quotient_bounds_of_deriv_modulus
    (f : ℝ → ℝ) (a h omega L : ℝ)
    (hh : 0 < h) (hf : Differentiable ℝ f)
    (hmodulus : ∀ x y, |x - y| ≤ h →
      |deriv f x - deriv f y| ≤ omega)
    (hderiv : ∀ x, |deriv f x| ≤ L) :
    |(f (a + h) - f a) / h - deriv f a| ≤ omega ∧
      |f (a + h) - f a| ≤ h * L := by
  obtain ⟨c, hc, hcSlope⟩ := exists_deriv_eq_slope
    (a := a) (b := a + h) f (by linarith)
      hf.continuous.continuousOn hf.differentiableOn
  have hcSlope' : deriv f c = (f (a + h) - f a) / h := by
    simpa using hcSlope
  have hdist : |c - a| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hc.1.le)]
    linarith [hc.2]
  constructor
  · rw [← hcSlope']
    exact hmodulus c a hdist
  · have hinc : deriv f c * h = f (a + h) - f a :=
      (eq_div_iff hh.ne').mp hcSlope'
    rw [← hinc, abs_mul, abs_of_pos hh, mul_comm]
    exact mul_le_mul_of_nonneg_left (hderiv c) hh.le

/-- Interval version of the channelwise mean-value estimate.  Only
continuity on the capped age interval and differentiability in its interior
are needed; the derivative modulus and sup bound are likewise restricted to
that interval. -/
theorem difference_quotient_bounds_on_Icc
    (f : ℝ → ℝ) (A a h omega L : ℝ)
    (hh : 0 < h) (ha : a ∈ Set.Icc (0 : ℝ) A)
    (hah : a + h ∈ Set.Icc (0 : ℝ) A)
    (hfcont : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfdiff : DifferentiableOn ℝ f (Set.Ioo (0 : ℝ) A))
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |deriv f x - deriv f y| ≤ omega)
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) A, |deriv f x| ≤ L) :
    |(f (a + h) - f a) / h - deriv f a| ≤ omega ∧
      |f (a + h) - f a| ≤ h * L := by
  have hab : a < a + h := by linarith
  have hIcc : Set.Icc a (a + h) ⊆ Set.Icc (0 : ℝ) A := by
    intro x hx
    exact ⟨ha.1.trans hx.1, hx.2.trans hah.2⟩
  have hIoo : Set.Ioo a (a + h) ⊆ Set.Ioo (0 : ℝ) A := by
    intro x hx
    exact ⟨ha.1.trans_lt hx.1, hx.2.trans_le hah.2⟩
  obtain ⟨c, hc, hcSlope⟩ := exists_deriv_eq_slope
    (a := a) (b := a + h) f hab
      (hfcont.mono hIcc) (hfdiff.mono hIoo)
  have hcSlope' : deriv f c = (f (a + h) - f a) / h := by
    simpa using hcSlope
  have hcIcc : c ∈ Set.Icc (0 : ℝ) A := hIcc ⟨hc.1.le, hc.2.le⟩
  have hdist : |c - a| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hc.1.le)]
    linarith [hc.2]
  constructor
  · rw [← hcSlope']
    exact hmodulus c hcIcc a ha hdist
  · have hinc : deriv f c * h = f (a + h) - f a :=
      (eq_div_iff hh.ne').mp hcSlope'
    rw [← hinc, abs_mul, abs_of_pos hh, mul_comm]
    exact mul_le_mul_of_nonneg_left (hderiv c hcIcc) hh.le

/-- Manuscript-form finite-bin transport consistency for a differentiable
test function.  A global modulus bound for `f'` at mesh scale `h` and a
global derivative bound imply the exact displayed consistency error for
every probability vector. -/
theorem finite_bin_transport_consistency_of_deriv_modulus
    (K : ℕ) (weights ages : Fin K → ℝ) (f : ℝ → ℝ)
    (h omega L : ℝ) (hh : 0 < h) (homega : 0 ≤ omega) (hL : 0 ≤ L)
    (hf : Differentiable ℝ f)
    (hweights : ∀ j, 0 ≤ weights j)
    (hweightsSum : ∑ j, weights j ≤ 1)
    (hmodulus : ∀ x y, |x - y| ≤ h →
      |deriv f x - deriv f y| ≤ omega)
    (hderiv : ∀ x, |deriv f x| ≤ L) :
    |∑ j, weights j *
        ((Real.exp (f (ages j + h) - f (ages j)) - 1) / h -
          deriv f (ages j))| ≤
      omega + h / 2 * Real.exp (h * L) * L ^ 2 := by
  apply finite_bin_transport_consistency K weights
    (fun j ↦ f (ages j + h) - f (ages j))
    (fun j ↦ deriv f (ages j)) h omega L hh homega hL hweights hweightsSum
  · intro j
    exact (difference_quotient_bounds_of_deriv_modulus f (ages j) h omega L
      hh hf hmodulus hderiv).1
  · intro j
    exact (difference_quotient_bounds_of_deriv_modulus f (ages j) h omega L
      hh hf hmodulus hderiv).2

/-- Full finite-bin Hamiltonian consistency when the finite and continuum
reset contributions agree exactly.  The `Fin (K + 1)` probability vector
includes the capped tail state; only its first `K` coordinates contribute to
aging, so their total mass is merely at most one. -/
theorem finite_bin_hamiltonian_consistency_of_equal_reset
    (K : ℕ) (weights : Fin (K + 1) → ℝ) (ages : Fin K → ℝ)
    (f : ℝ → ℝ) (reset h omega L : ℝ)
    (hh : 0 < h) (homega : 0 ≤ omega) (hL : 0 ≤ L)
    (hf : Differentiable ℝ f)
    (hweights : ∀ j, 0 ≤ weights j)
    (hweightsSum : ∑ j, weights j = 1)
    (hmodulus : ∀ x y, |x - y| ≤ h →
      |deriv f x - deriv f y| ≤ omega)
    (hderiv : ∀ x, |deriv f x| ≤ L) :
    |((1 / h) * ∑ j : Fin K,
          weights j.castSucc *
            (Real.exp (f (ages j + h) - f (ages j)) - 1) + reset) -
        ((∑ j : Fin K, weights j.castSucc * deriv f (ages j)) + reset)| ≤
      omega + h / 2 * Real.exp (h * L) * L ^ 2 := by
  have hpartial : ∑ j : Fin K, weights j.castSucc ≤ 1 := by
    rw [← hweightsSum, Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (hweights (Fin.last K))
  have heq :
      ((1 / h) * ∑ j : Fin K,
          weights j.castSucc *
            (Real.exp (f (ages j + h) - f (ages j)) - 1) + reset) -
        ((∑ j : Fin K, weights j.castSucc * deriv f (ages j)) + reset) =
      ∑ j : Fin K, weights j.castSucc *
        ((Real.exp (f (ages j + h) - f (ages j)) - 1) / h -
          deriv f (ages j)) := by
    rw [add_sub_add_right_eq_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hh.ne']
  rw [heq]
  exact finite_bin_transport_consistency_of_deriv_modulus K
    (fun j ↦ weights j.castSucc) ages f h omega L hh homega hL hf
    (fun j ↦ hweights j.castSucc) hpartial hmodulus hderiv

/-- Literal capped-interval form of uniform finite-bin Hamiltonian
consistency.  The finite model has no aging transition out of the tail bin;
the continuum tail contribution is displayed explicitly and vanishes by the
manuscript boundary condition `f'(A) = 0`. -/
theorem finite_bin_hamiltonian_consistency_on_Icc
    (K : ℕ) (weights : Fin (K + 1) → ℝ) (ages : Fin K → ℝ)
    (f : ℝ → ℝ) (A reset h omega L : ℝ)
    (hh : 0 < h) (homega : 0 ≤ omega) (hL : 0 ≤ L)
    (hfcont : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfdiff : DifferentiableOn ℝ f (Set.Ioo (0 : ℝ) A))
    (hages : ∀ j, ages j ∈ Set.Icc (0 : ℝ) A)
    (hnext : ∀ j, ages j + h ∈ Set.Icc (0 : ℝ) A)
    (hweights : ∀ j, 0 ≤ weights j)
    (hweightsSum : ∑ j, weights j = 1)
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |deriv f x - deriv f y| ≤ omega)
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) A, |deriv f x| ≤ L)
    (htail : deriv f A = 0) :
    |((1 / h) * ∑ j : Fin K,
          weights j.castSucc *
            (Real.exp (f (ages j + h) - f (ages j)) - 1) + reset) -
        (((∑ j : Fin K, weights j.castSucc * deriv f (ages j)) +
            weights (Fin.last K) * deriv f A) + reset)| ≤
      omega + h / 2 * Real.exp (h * L) * L ^ 2 := by
  have hpartial : ∑ j : Fin K, weights j.castSucc ≤ 1 := by
    rw [← hweightsSum, Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (hweights (Fin.last K))
  have htransport :
      |∑ j : Fin K, weights j.castSucc *
          ((Real.exp (f (ages j + h) - f (ages j)) - 1) / h -
            deriv f (ages j))| ≤
        omega + h / 2 * Real.exp (h * L) * L ^ 2 := by
    apply finite_bin_transport_consistency K
      (fun j ↦ weights j.castSucc)
      (fun j ↦ f (ages j + h) - f (ages j))
      (fun j ↦ deriv f (ages j)) h omega L hh homega hL
      (fun j ↦ hweights j.castSucc) hpartial
    · intro j
      exact (difference_quotient_bounds_on_Icc f A (ages j) h omega L
        hh (hages j) (hnext j) hfcont hfdiff hmodulus hderiv).1
    · intro j
      exact (difference_quotient_bounds_on_Icc f A (ages j) h omega L
        hh (hages j) (hnext j) hfcont hfdiff hmodulus hderiv).2
  have heq :
      ((1 / h) * ∑ j : Fin K,
          weights j.castSucc *
            (Real.exp (f (ages j + h) - f (ages j)) - 1) + reset) -
        (((∑ j : Fin K, weights j.castSucc * deriv f (ages j)) +
            weights (Fin.last K) * deriv f A) + reset) =
      ∑ j : Fin K, weights j.castSucc *
        ((Real.exp (f (ages j + h) - f (ages j)) - 1) / h -
          deriv f (ages j)) := by
    rw [htail, mul_zero, add_zero, add_sub_add_right_eq_sub,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hh.ne']
  rw [heq]
  exact htransport

/-- Poisson relative entropy cost for positive intensities. -/
noncomputable def poissonCost (u q : ℝ) : ℝ :=
  u * Real.log (u / q) - u + q

/-- The entropy density can be written using the globally continuous
extension `u ↦ u log u`.  The identity includes `u = 0`; only the
reference intensity must be nonzero. -/
theorem poissonCost_eq_mulLog {u q : ℝ} (hq : q ≠ 0) :
    poissonCost u q =
      u * Real.log u - u * Real.log q - u + q := by
  by_cases hu : u = 0
  · subst u
    simp [poissonCost]
  · rw [poissonCost, Real.log_div hu hq]
    ring

/-- Joint continuity of the Poisson entropy density at every point with
nonzero reference intensity, including the controlled endpoint `u = 0`. -/
theorem continuousAt_poissonCost {u q : ℝ} (hq : q ≠ 0) :
    ContinuousAt (fun pair : ℝ × ℝ => poissonCost pair.1 pair.2) (u, q) := by
  let extended : ℝ × ℝ → ℝ := fun pair =>
    pair.1 * Real.log pair.1 - pair.1 * Real.log pair.2 - pair.1 + pair.2
  have hextended : ContinuousAt extended (u, q) := by
    dsimp [extended]
    exact ((Real.continuous_mul_log.comp continuous_fst).continuousAt.sub
      (continuousAt_fst.mul
        ((Real.continuousAt_log hq).comp' continuousAt_snd))).sub
          continuousAt_fst |>.add continuousAt_snd
  apply hextended.congr
  filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hq)] with pair hpair
  exact (poissonCost_eq_mulLog hpair).symm

/-- Measurability of a Poisson cost density with a pointwise nonzero
reference intensity. -/
theorem measurable_poissonCost_comp
    {X : Type*} [MeasurableSpace X] (u q : X → ℝ)
    (hu : Measurable u) (hq : Measurable q) (hq0 : ∀ x, q x ≠ 0) :
    Measurable (fun x ↦ poissonCost (u x) (q x)) := by
  have hmeas : Measurable (fun x ↦
      u x * Real.log (u x) - u x * Real.log (q x) - u x + q x) := by
    fun_prop
  rw [show (fun x ↦ poissonCost (u x) (q x)) = fun x ↦
      u x * Real.log (u x) - u x * Real.log (q x) - u x + q x by
    funext x
    exact poissonCost_eq_mulLog (hq0 x)]
  exact hmeas

/-- Poisson relative entropy is nonnegative for nonnegative `u` and positive
reference intensity `q`. -/
theorem poissonCost_nonneg {u q : ℝ} (hu : 0 ≤ u) (hq : 0 < q) :
    0 ≤ poissonCost u q := by
  have hbase := Real.self_sub_one_le_mul_log (div_nonneg hu hq.le)
  have hinner : 0 ≤ (u / q) * Real.log (u / q) - u / q + 1 := by
    linarith
  have heq : poissonCost u q =
      q * ((u / q) * Real.log (u / q) - u / q + 1) := by
    unfold poissonCost
    field_simp [hq.ne']
  rw [heq]
  exact mul_nonneg hq.le hinner

/-- The Poisson entropy density vanishes exactly at the uncontrolled
intensity, including the endpoint `u = 0`. -/
theorem poissonCost_eq_zero_iff {u q : ℝ} (hu : 0 ≤ u) (hq : 0 < q) :
    poissonCost u q = 0 ↔ u = q := by
  constructor
  · intro hzero
    have hratio0 : 0 ≤ u / q := div_nonneg hu hq.le
    by_contra hne
    have hratioNe : u / q ≠ 1 := by
      intro hratio
      apply hne
      exact (div_eq_one_iff_eq hq.ne').mp hratio
    have hstrict := Real.self_sub_one_lt_mul_log hratio0 hratioNe
    have hinner : 0 < (u / q) * Real.log (u / q) - u / q + 1 := by
      linarith
    have heq : poissonCost u q =
        q * ((u / q) * Real.log (u / q) - u / q + 1) := by
      unfold poissonCost
      field_simp [hq.ne']
    have hpos : 0 < poissonCost u q := by
      rw [heq]
      exact mul_pos hq hinner
    linarith
  · rintro rfl
    simp [poissonCost, hq.ne']

/-- Dimensionless Poisson entropy left by a logarithmic tilt residual `r`:
`poissonCost (v * exp r) v = v * exponentialResidual r`. -/
noncomputable def exponentialResidual (r : ℝ) : ℝ :=
  Real.exp r * r - Real.exp r + 1

theorem exponentialResidual_hasDerivAt (r : ℝ) :
    HasDerivAt exponentialResidual (r * Real.exp r) r := by
  unfold exponentialResidual
  convert ((Real.hasDerivAt_exp r).mul (hasDerivAt_id r)).sub
      (Real.hasDerivAt_exp r) |>.add_const 1 using 1
  all_goals simp only [id_eq]
  all_goals ring

theorem exponentialResidual_second_hasDerivAt (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * Real.exp x) (Real.exp r * (1 + r)) r := by
  convert (hasDerivAt_id r).mul (Real.hasDerivAt_exp r) using 1
  all_goals simp only [id_eq]
  all_goals ring

theorem iteratedDeriv_two_exponentialResidual (r : ℝ) :
    iteratedDeriv 2 exponentialResidual r = Real.exp r * (1 + r) := by
  rw [show 2 = 1 + 1 by omega, iteratedDeriv_succ]
  have hfirst : iteratedDeriv 1 exponentialResidual =
      fun x : ℝ ↦ x * Real.exp x := by
    funext x
    rw [show 1 = 0 + 1 by omega, iteratedDeriv_succ]
    simpa using (exponentialResidual_hasDerivAt x).deriv
  rw [hfirst]
  exact (exponentialResidual_second_hasDerivAt r).deriv

/-- Scalar quadratic residual estimate used by the manuscript's a posteriori
primal--dual bound. -/
theorem exponentialResidual_quadratic_bound
    {r R : ℝ} (hR : 0 ≤ R) (hr : |r| ≤ R) :
    0 ≤ exponentialResidual r ∧
      exponentialResidual r ≤
        (Real.exp R * (1 + R) / 2) * r ^ 2 := by
  have hnonneg : 0 ≤ exponentialResidual r := by
    have hentropy := Real.self_sub_one_le_mul_log (Real.exp_pos r).le
    rw [Real.log_exp] at hentropy
    unfold exponentialResidual
    linarith
  refine ⟨hnonneg, ?_⟩
  by_cases hr0 : r = 0
  · simp [hr0, exponentialResidual]
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := exponentialResidual) (x₀ := 0) (x := r) (n := 1)
        (Ne.symm hr0) (by
          apply (show ContDiff ℝ 2 exponentialResidual by
            unfold exponentialResidual
            fun_prop).contDiffOn)
  have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) r) :=
    uniqueDiffOn_Icc (by grind)
  have hwithin :
      iteratedDerivWithin 1 exponentialResidual (Set.uIcc (0 : ℝ) r) 0 = 0 := by
    have hc1 : ContDiffAt ℝ 1 exponentialResidual 0 :=
      (show ContDiff ℝ 2 exponentialResidual by
        unfold exponentialResidual
        fun_prop).contDiffAt.of_le (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hc1 Set.left_mem_uIcc]
    rw [show 1 = 0 + 1 by omega, iteratedDeriv_succ]
    simpa using (exponentialResidual_hasDerivAt 0).deriv
  have htaylor :
      taylorWithinEval exponentialResidual 1 (Set.uIcc (0 : ℝ) r) 0 r = 0 := by
    rw [taylorWithinEval_succ]
    simp [hwithin, exponentialResidual]
  have hrem' :
      exponentialResidual r = Real.exp ξ * (1 + ξ) * r ^ 2 / 2 := by
    calc
      exponentialResidual r = exponentialResidual r - 0 := by ring
      _ = exponentialResidual r -
          taylorWithinEval exponentialResidual 1 (Set.uIcc (0 : ℝ) r) 0 r := by
        rw [htaylor]
      _ = iteratedDeriv 2 exponentialResidual ξ * r ^ 2 / 2 := by
        simpa using hrem
      _ = Real.exp ξ * (1 + ξ) * r ^ 2 / 2 := by
        rw [iteratedDeriv_two_exponentialResidual]
  have hξle : ξ ≤ R := by
    rcases lt_or_gt_of_ne hr0 with hrneg | hrpos
    · rw [Set.uIoo_of_ge hrneg.le] at hξ
      exact hξ.2.le.trans hR
    · rw [Set.uIoo_of_le hrpos.le] at hξ
      exact hξ.2.le.trans (le_abs_self r) |>.trans hr
  have hsecond : Real.exp ξ * (1 + ξ) ≤ Real.exp R * (1 + R) := by
    by_cases hfactor : 0 ≤ 1 + ξ
    · exact mul_le_mul (Real.exp_le_exp.mpr hξle) (by linarith)
        hfactor (Real.exp_pos R).le
    · have hleft : Real.exp ξ * (1 + ξ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ξ).le (le_of_not_ge hfactor)
      have hright : 0 ≤ Real.exp R * (1 + R) :=
        mul_nonneg (Real.exp_pos R).le (by linarith)
      exact hleft.trans hright
  rw [hrem']
  nlinarith [sq_nonneg r]

/-- Exact Poisson-cost form of a logarithmic tilt residual. -/
theorem poissonCost_exponentialResidual {v : ℝ} (hv : 0 < v) (r : ℝ) :
    poissonCost (v * Real.exp r) v = v * exponentialResidual r := by
  have hratio : (v * Real.exp r) / v = Real.exp r := by
    field_simp [hv.ne']
  rw [poissonCost, hratio, Real.log_exp]
  unfold exponentialResidual
  ring

/-- Measure-valued quadratic a posteriori primal--dual gap bound.  The
nominal tilted intensity is `q * exp p`, while `residual` is the logarithmic
control mismatch.  Taking the control to be `q * exp (p + residual)` gives
exactly the manuscript's path-integrated estimate. -/
theorem integral_poisson_tilt_quadratic_gap
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q p residual : Ω → ℝ) (R : ℝ)
    (hR : 0 ≤ R)
    (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hresidual : ∀ᵐ x ∂μ, |residual x| ≤ R)
    (hgapIntegrable : Integrable
      (fun x ↦ poissonCost
        (q x * Real.exp (p x + residual x))
        (q x * Real.exp (p x))) μ)
    (hquadraticIntegrable : Integrable
      (fun x ↦ q x * Real.exp (p x) * residual x ^ 2) μ) :
    0 ≤ ∫ x, poissonCost
        (q x * Real.exp (p x + residual x))
        (q x * Real.exp (p x)) ∂μ ∧
      (∫ x, poissonCost
          (q x * Real.exp (p x + residual x))
          (q x * Real.exp (p x)) ∂μ) ≤
        (Real.exp R * (1 + R) / 2) *
          ∫ x, q x * Real.exp (p x) * residual x ^ 2 ∂μ := by
  have hpoint : ∀ᵐ x ∂μ,
      0 ≤ poissonCost
          (q x * Real.exp (p x + residual x))
          (q x * Real.exp (p x)) ∧
        poissonCost
            (q x * Real.exp (p x + residual x))
            (q x * Real.exp (p x)) ≤
          (Real.exp R * (1 + R) / 2) *
            (q x * Real.exp (p x) * residual x ^ 2) := by
    filter_upwards [hq, hresidual] with x hqx hrx
    have hvx : 0 < q x * Real.exp (p x) :=
      mul_pos hqx (Real.exp_pos (p x))
    have hcontrol :
        q x * Real.exp (p x + residual x) =
          (q x * Real.exp (p x)) * Real.exp (residual x) := by
      rw [Real.exp_add]
      ring
    rw [hcontrol, poissonCost_exponentialResidual hvx]
    obtain ⟨hlower, hupper⟩ :=
      exponentialResidual_quadratic_bound hR hrx
    constructor
    · exact mul_nonneg hvx.le hlower
    · nlinarith [hvx.le, sq_nonneg (residual x)]
  constructor
  · exact integral_nonneg_of_ae (hpoint.mono fun _ hx ↦ hx.1)
  · rw [← integral_const_mul]
    exact integral_mono_ae hgapIntegrable
      (hquadraticIntegrable.const_mul (Real.exp R * (1 + R) / 2))
      (hpoint.mono fun _ hx ↦ hx.2)

/-- Exact pointwise exponential-tilt gap identity. -/
theorem poissonCost_tilt_gap {u q p : ℝ} (hu : 0 < u) (hq : 0 < q) :
    poissonCost u q - u * p + q * (Real.exp p - 1) =
      poissonCost u (q * Real.exp p) := by
  have hu0 := hu.ne'
  have hq0 := hq.ne'
  have hep0 := (Real.exp_pos p).ne'
  simp only [poissonCost]
  rw [Real.log_div hu0 hq0]
  rw [Real.log_div hu0 (mul_ne_zero hq0 hep0)]
  rw [Real.log_mul hq0 hep0, Real.log_exp]
  ring

/-- Pointwise Poisson Fenchel inequality. -/
theorem poisson_fenchel {u q p : ℝ} (hu : 0 < u) (hq : 0 < q) :
    u * p - q * (Real.exp p - 1) ≤ poissonCost u q := by
  have hgap := poissonCost_nonneg hu.le (mul_pos hq (Real.exp_pos p))
  have hid := poissonCost_tilt_gap hu hq (p := p)
  linarith

/-- Fenchel's inequality remains valid at the degenerate controlled intensity
`u = 0`. This endpoint is essential for path controls that switch individual
Poisson channels off. -/
theorem poisson_fenchel_nonneg {u q p : ℝ} (hu : 0 ≤ u) (hq : 0 < q) :
    u * p - q * (Real.exp p - 1) ≤ poissonCost u q := by
  rcases hu.eq_or_lt with rfl | hu
  · simp only [zero_mul, zero_div, Real.log_zero, poissonCost]
    nlinarith [mul_pos hq (Real.exp_pos p)]
  · exact poisson_fenchel hu hq

/-- Every fixed positive Hamiltonian tilt gives an explicit coercive upper
bound on a controlled intensity whose Poisson cost is bounded. -/
theorem control_le_of_poissonCost_le
    {u q C p : ℝ} (hu : 0 ≤ u) (hq : 0 < q) (hp : 0 < p)
    (hcost : poissonCost u q ≤ C) :
    u ≤ (C + q * (Real.exp p - 1)) / p := by
  have hfenchel := poisson_fenchel_nonneg (u := u) (q := q) (p := p) hu hq
  rw [le_div_iff₀ hp]
  linarith

/-- For fixed positive nominal intensity, the Poisson cost is coercive as
the controlled intensity tends to infinity. -/
theorem tendsto_poissonCost_atTop (q : ℝ) (hq : 0 < q) :
    Tendsto (fun u ↦ poissonCost u q) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (b + q * (Real.exp 1 - 1))] with u hu hub
  have hfenchel := poisson_fenchel_nonneg
    (u := u) (q := q) (p := 1) hu hq
  norm_num at hfenchel
  linarith

/-- The Poisson Fenchel bound is attained by the logarithmic intensity
ratio. -/
theorem poisson_fenchel_attained {u q : ℝ} (hu : 0 < u) (hq : 0 < q) :
    u * Real.log (u / q) - q * (Real.exp (Real.log (u / q)) - 1) =
      poissonCost u q := by
  have hratio : 0 < u / q := div_pos hu hq
  rw [Real.exp_log hratio]
  unfold poissonCost
  field_simp [hq.ne']
  ring

/-- Exact scalar Fenchel duality including the nonattained endpoint `u = 0`.
The Poisson cost is the least upper bound of all exponential tilts. -/
theorem poissonCost_isLUB_dual {u q : ℝ} (hu : 0 ≤ u) (hq : 0 < q) :
    IsLUB (Set.range fun p : ℝ =>
      u * p - q * (Real.exp p - 1)) (poissonCost u q) := by
  refine ⟨?_, ?_⟩
  · rintro value ⟨p, rfl⟩
    exact poisson_fenchel_nonneg hu hq
  · intro bound hbound
    rcases hu.eq_or_lt with rfl | huPos
    · have hcost : poissonCost 0 q = q := by simp [poissonCost]
      rw [hcost]
      by_contra hnle
      have hbq : bound < q := lt_of_not_ge hnle
      let r : ℝ := (q - bound) / (2 * q)
      have hr : 0 < r := by
        dsimp [r]
        positivity
      have hmember :
          0 * Real.log r - q * (Real.exp (Real.log r) - 1) ≤ bound :=
        hbound ⟨Real.log r, rfl⟩
      rw [Real.exp_log hr] at hmember
      dsimp [r] at hmember
      have hq0 : q ≠ 0 := hq.ne'
      field_simp [hq0] at hmember
      linarith
    · have hmember :
          u * Real.log (u / q) -
              q * (Real.exp (Real.log (u / q)) - 1) ≤ bound :=
        hbound ⟨Real.log (u / q), rfl⟩
      rw [poisson_fenchel_attained huPos hq] at hmember
      exact hmember

/-- Consequently the scalar Poisson cost is literally the supremum of its
Hamiltonian dual family. -/
theorem csSup_poissonDual_eq_cost {u q : ℝ} (hu : 0 ≤ u) (hq : 0 < q) :
    sSup (Set.range fun p : ℝ => u * p - q * (Real.exp p - 1)) =
      poissonCost u q :=
  (poissonCost_isLUB_dual hu hq).csSup_eq (Set.range_nonempty _)

/-- A finite logarithmic tilt that is exact for positive controls and is
within `ε` of the nonattained zero-control optimum. -/
noncomputable def poissonApproxTilt (ε u q : ℝ) : ℝ :=
  if u = 0 then Real.log (ε / q) else Real.log (u / q)

theorem poisson_dual_approx_ge_cost_sub {ε u q : ℝ}
    (hε : 0 < ε) (hu : 0 ≤ u) (hq : 0 < q) :
    poissonCost u q - ε ≤
      u * poissonApproxTilt ε u q -
        q * (Real.exp (poissonApproxTilt ε u q) - 1) := by
  by_cases hzero : u = 0
  · subst u
    have hratio : 0 < ε / q := div_pos hε hq
    rw [poissonApproxTilt, if_pos rfl, Real.exp_log hratio]
    simp only [zero_mul, poissonCost, zero_div, Real.log_zero]
    field_simp [hq.ne']
    ring_nf
    exact le_rfl
  · have huPos : 0 < u := lt_of_le_of_ne hu (Ne.symm hzero)
    rw [poissonApproxTilt, if_neg hzero,
      poisson_fenchel_attained huPos hq]
    linarith

variable {Jump : Type*} [Fintype Jump]

/-- Cost of a finite family of controlled Poisson channels. -/
noncomputable def action (u q : Jump → ℝ) : ℝ :=
  ∑ a, poissonCost (u a) (q a)

/-- The finite-channel action is jointly continuous wherever all reference
intensities are nonzero.  Controlled channels may vanish. -/
theorem continuousAt_action (u q : Jump → ℝ) (hq : ∀ a, q a ≠ 0) :
    ContinuousAt
      (fun pair : (Jump → ℝ) × (Jump → ℝ) => action pair.1 pair.2)
      (u, q) := by
  classical
  have hterm (a : Jump) :
      ContinuousAt
        (fun pair : (Jump → ℝ) × (Jump → ℝ) =>
          poissonCost (pair.1 a) (pair.2 a)) (u, q) := by
    have hmap : Continuous
        (fun pair : (Jump → ℝ) × (Jump → ℝ) =>
          (pair.1 a, pair.2 a)) :=
      ((continuous_apply a).comp continuous_fst).prodMk
        ((continuous_apply a).comp continuous_snd)
    simpa only [Function.comp_apply] using
      (continuousAt_poissonCost (u := u a) (q := q a) (hq a)).comp_of_eq
        hmap.continuousAt rfl
  have hsum : ∀ s : Finset Jump,
      ContinuousAt
        (fun pair : (Jump → ℝ) × (Jump → ℝ) =>
          ∑ a ∈ s, poissonCost (pair.1 a) (pair.2 a)) (u, q) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const :
        ContinuousAt
          (fun _pair : (Jump → ℝ) × (Jump → ℝ) => (0 : ℝ)) (u, q))
    | @insert a s ha ih =>
        simpa [Finset.sum_insert ha] using (hterm a).add ih
  simpa [action] using hsum Finset.univ

theorem lowerSemicontinuousAt_action (u q : Jump → ℝ)
    (hq : ∀ a, q a ≠ 0) :
    LowerSemicontinuousAt
      (fun pair : (Jump → ℝ) × (Jump → ℝ) => action pair.1 pair.2)
      (u, q) :=
  (continuousAt_action u q hq).lowerSemicontinuousAt

theorem action_nonneg (u q : Jump → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hq : ∀ a, 0 < q a) :
    0 ≤ action u q := by
  unfold action
  exact Finset.sum_nonneg fun a _ => poissonCost_nonneg (hu a) (hq a)

/-- A finite action sublevel controls every channel explicitly.  This is the
finite-dimensional equicoercivity estimate used in compact-containment
arguments for controlled paths. -/
theorem control_component_le_of_action_le
    (u q : Jump → ℝ) (C p : ℝ)
    (hu : ∀ a, 0 ≤ u a) (hq : ∀ a, 0 < q a) (hp : 0 < p)
    (hcost : action u q ≤ C) (a : Jump) :
    u a ≤ (C + q a * (Real.exp p - 1)) / p := by
  have hterm : poissonCost (u a) (q a) ≤ action u q := by
    unfold action
    exact Finset.single_le_sum
      (fun b _ ↦ poissonCost_nonneg (hu b) (hq b)) (Finset.mem_univ a)
  exact control_le_of_poissonCost_le (hu a) (hq a) hp (hterm.trans hcost)

/-- A finite Poisson action has zero cost exactly when every controlled
channel equals its reference intensity. -/
theorem action_eq_zero_iff (u q : Jump → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hq : ∀ a, 0 < q a) :
    action u q = 0 ↔ u = q := by
  constructor
  · intro hzero
    funext a
    have htermNonneg : 0 ≤ poissonCost (u a) (q a) :=
      poissonCost_nonneg (hu a) (hq a)
    have htermLe : poissonCost (u a) (q a) ≤ action u q := by
      unfold action
      exact Finset.single_le_sum
        (fun b _ => poissonCost_nonneg (hu b) (hq b)) (Finset.mem_univ a)
    have htermZero : poissonCost (u a) (q a) = 0 := by
      apply le_antisymm
      · simpa [hzero] using htermLe
      · exact htermNonneg
    exact (poissonCost_eq_zero_iff (hu a) (hq a)).mp htermZero
  · rintro rfl
    unfold action
    apply Finset.sum_eq_zero
    intro a ha
    exact (poissonCost_eq_zero_iff (hq a).le (hq a)).mpr rfl

/-- Time-discretized path action for finitely many controlled segments. -/
noncomputable def discretePathAction (n : ℕ)
    (u q : Fin n → Jump → ℝ) : ℝ :=
  ∑ i, action (u i) (q i)

/-- Joint continuity, hence lower semicontinuity, of every finite
time-discretized path action on the positive-reference domain. -/
theorem continuousAt_discretePathAction (n : ℕ)
    (u q : Fin n → Jump → ℝ) (hq : ∀ i a, q i a ≠ 0) :
    ContinuousAt
      (fun pair : (Fin n → Jump → ℝ) × (Fin n → Jump → ℝ) =>
        discretePathAction n pair.1 pair.2) (u, q) := by
  classical
  have hsegment (i : Fin n) :
      ContinuousAt
        (fun pair : (Fin n → Jump → ℝ) × (Fin n → Jump → ℝ) =>
          action (pair.1 i) (pair.2 i)) (u, q) := by
    have hmap : Continuous
        (fun pair : (Fin n → Jump → ℝ) × (Fin n → Jump → ℝ) =>
          (pair.1 i, pair.2 i)) :=
      ((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd)
    simpa only [Function.comp_apply] using
      (continuousAt_action (u i) (q i) (hq i)).comp_of_eq
        hmap.continuousAt rfl
  have hsum : ∀ s : Finset (Fin n),
      ContinuousAt
        (fun pair : (Fin n → Jump → ℝ) × (Fin n → Jump → ℝ) =>
          ∑ i ∈ s, action (pair.1 i) (pair.2 i)) (u, q) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const :
        ContinuousAt
          (fun _pair : (Fin n → Jump → ℝ) ×
              (Fin n → Jump → ℝ) => (0 : ℝ)) (u, q))
    | @insert i s hi ih =>
        simpa [Finset.sum_insert hi] using (hsegment i).add ih
  simpa [discretePathAction] using hsum Finset.univ

theorem lowerSemicontinuousAt_discretePathAction (n : ℕ)
    (u q : Fin n → Jump → ℝ) (hq : ∀ i a, q i a ≠ 0) :
    LowerSemicontinuousAt
      (fun pair : (Fin n → Jump → ℝ) × (Fin n → Jump → ℝ) =>
        discretePathAction n pair.1 pair.2) (u, q) :=
  (continuousAt_discretePathAction n u q hq).lowerSemicontinuousAt

theorem continuous_discretePathAction_left (n : ℕ)
    (q : Fin n → Jump → ℝ) (hq : ∀ i a, q i a ≠ 0) :
    Continuous (fun u ↦ discretePathAction n u q) := by
  classical
  have heq :
      (fun u : Fin n → Jump → ℝ ↦ discretePathAction n u q) =
        (fun u : Fin n → Jump → ℝ ↦
          ∑ i : Fin n, ∑ a : Jump,
            (u i a * Real.log (u i a) - u i a * Real.log (q i a) -
              u i a + q i a)) := by
    funext u
    unfold discretePathAction action
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    exact poissonCost_eq_mulLog (hq i a)
  rw [heq]
  fun_prop

/-- Every channel at every time slice of a finite path-action sublevel is
explicitly bounded. -/
theorem control_path_component_le_of_discretePathAction_le
    (n : ℕ) (u q : Fin n → Jump → ℝ) (C p : ℝ)
    (hu : ∀ i a, 0 ≤ u i a) (hq : ∀ i a, 0 < q i a)
    (hp : 0 < p) (hcost : discretePathAction n u q ≤ C)
    (i : Fin n) (a : Jump) :
    u i a ≤ (C + q i a * (Real.exp p - 1)) / p := by
  have hsegment : action (u i) (q i) ≤ discretePathAction n u q := by
    unfold discretePathAction
    exact Finset.single_le_sum
      (fun j _ ↦ action_nonneg (u j) (q j) (hu j) (hq j))
      (Finset.mem_univ i)
  exact control_component_le_of_action_le (u i) (q i) C p
    (hu i) (hq i) hp (hsegment.trans hcost) a

/-- A finite path action is nonnegative on nonnegative controls with
positive nominal intensities. -/
theorem discretePathAction_nonneg (n : ℕ)
    (u q : Fin n → Jump → ℝ)
    (hu : ∀ i a, 0 ≤ u i a) (hq : ∀ i a, 0 < q i a) :
    0 ≤ discretePathAction n u q := by
  unfold discretePathAction
  exact Finset.sum_nonneg fun i _ ↦ action_nonneg (u i) (q i) (hu i) (hq i)

/-- Nonnegative controls in a finite path-action sublevel. -/
def discretePathActionSublevel (n : ℕ) (q : Fin n → Jump → ℝ)
    (C : ℝ) : Set (Fin n → Jump → ℝ) :=
  {u | (∀ i a, 0 ≤ u i a) ∧ discretePathAction n u q ≤ C}

/-- Finite path-action sublevels are compact.  This closes the
finite-dimensional goodness/equicoercivity step, rather than merely proving
pointwise coercive estimates. -/
theorem isCompact_discretePathActionSublevel (n : ℕ)
    (q : Fin n → Jump → ℝ) (C : ℝ) (hq : ∀ i a, 0 < q i a) :
    IsCompact (discretePathActionSublevel n q C) := by
  classical
  rw [Metric.isCompact_iff_isClosed_bounded]
  constructor
  · have hnonneg : IsClosed
        {u : Fin n → Jump → ℝ | ∀ i a, 0 ≤ u i a} := by
      have heq :
          {u : Fin n → Jump → ℝ | ∀ i a, 0 ≤ u i a} =
            ⋂ i, ⋂ a, {u : Fin n → Jump → ℝ | 0 ≤ u i a} := by
        ext u
        simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun a ↦
        isClosed_le continuous_const
          ((continuous_apply a).comp (continuous_apply i))
    have haction : IsClosed
        {u : Fin n → Jump → ℝ | discretePathAction n u q ≤ C} :=
      isClosed_le (continuous_discretePathAction_left n q
        (fun i a ↦ (hq i a).ne')) continuous_const
    change IsClosed
      ({u : Fin n → Jump → ℝ | ∀ i a, 0 ≤ u i a} ∩
        {u : Fin n → Jump → ℝ | discretePathAction n u q ≤ C})
    exact hnonneg.inter haction
  · rw [← forall_isBounded_image_eval_iff]
    intro i
    rw [← forall_isBounded_image_eval_iff]
    intro a
    let B := (C + q i a * (Real.exp 1 - 1)) / 1
    refine (Metric.isBounded_Icc (0 : ℝ) B).subset ?_
    rintro value ⟨ui, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨hu.1 i a,
      control_path_component_le_of_discretePathAction_le n u q C 1
        hu.1 hq zero_lt_one hu.2 i a⟩

/-- Every nonempty closed constraint set of nonnegative finite controls
attains its path-action infimum.  Coercivity first restricts the problem to
the compact sublevel through one feasible control, after which continuity
gives an actual minimizer. -/
theorem exists_isMinOn_discretePathAction_of_isClosed
    (n : ℕ) (q : Fin n → Jump → ℝ)
    (A : Set (Fin n → Jump → ℝ))
    (hq : ∀ i a, 0 < q i a) (hAClosed : IsClosed A)
    (hANonempty : A.Nonempty)
    (hAnonneg : ∀ u ∈ A, ∀ i a, 0 ≤ u i a) :
    ∃ u ∈ A, IsMinOn (fun v ↦ discretePathAction n v q) A u := by
  classical
  obtain ⟨u₀, hu₀A⟩ := hANonempty
  let C := discretePathAction n u₀ q
  let S := A ∩ discretePathActionSublevel n q C
  have hu₀S : u₀ ∈ S := by
    refine ⟨hu₀A, ?_⟩
    exact ⟨hAnonneg u₀ hu₀A, le_rfl⟩
  have hSCompact : IsCompact S := by
    exact (isCompact_discretePathActionSublevel n q C hq).inter_left hAClosed
  have hcontinuous := continuous_discretePathAction_left n q
    (fun i a ↦ (hq i a).ne')
  obtain ⟨u, huS, hminS⟩ :=
    hSCompact.exists_isMinOn ⟨u₀, hu₀S⟩ hcontinuous.continuousOn
  refine ⟨u, huS.1, ?_⟩
  intro v hvA
  by_cases hvC : discretePathAction n v q ≤ C
  · exact hminS ⟨hvA, hAnonneg v hvA, hvC⟩
  · exact huS.2.2.trans (le_of_lt (lt_of_not_ge hvC))

/-- Exact zero-cost dynamics on a finite path: every segment and jump
channel must use its nominal intensity. -/
theorem discretePathAction_eq_zero_iff (n : ℕ)
    (u q : Fin n → Jump → ℝ)
    (hu : ∀ i a, 0 ≤ u i a) (hq : ∀ i a, 0 < q i a) :
    discretePathAction n u q = 0 ↔ u = q := by
  constructor
  · intro hzero
    funext i
    have hsegmentNonneg : 0 ≤ action (u i) (q i) :=
      action_nonneg (u i) (q i) (hu i) (hq i)
    have hsegmentLe : action (u i) (q i) ≤ discretePathAction n u q := by
      unfold discretePathAction
      exact Finset.single_le_sum
        (fun j _ => action_nonneg (u j) (q j) (hu j) (hq j))
        (Finset.mem_univ i)
    have hsegmentZero : action (u i) (q i) = 0 := by
      apply le_antisymm
      · simpa [hzero] using hsegmentLe
      · exact hsegmentNonneg
    exact (action_eq_zero_iff (u i) (q i) (hu i) (hq i)).mp hsegmentZero
  · intro heq
    subst u
    unfold discretePathAction
    apply Finset.sum_eq_zero
    intro i _hi
    exact (action_eq_zero_iff (q i) (q i) (fun a => (hq i a).le) (hq i)).mpr rfl

/-- A nonempty closed constraint set of nonnegative controls that excludes
the nominal path has a strictly positive, attained action barrier. -/
theorem exists_pos_isMinOn_discretePathAction_of_isClosed
    (n : ℕ) (q : Fin n → Jump → ℝ)
    (A : Set (Fin n → Jump → ℝ))
    (hq : ∀ i a, 0 < q i a) (hAClosed : IsClosed A)
    (hANonempty : A.Nonempty)
    (hAnonneg : ∀ u ∈ A, ∀ i a, 0 ≤ u i a)
    (hqNotMem : q ∉ A) :
    ∃ u ∈ A, 0 < discretePathAction n u q ∧
      IsMinOn (fun v ↦ discretePathAction n v q) A u := by
  obtain ⟨u, huA, hmin⟩ := exists_isMinOn_discretePathAction_of_isClosed
    n q A hq hAClosed hANonempty hAnonneg
  have hnonneg := discretePathAction_nonneg n u q (hAnonneg u huA) hq
  have hpos : 0 < discretePathAction n u q := by
    apply lt_of_le_of_ne hnonneg
    intro hzero
    have huq : u = q :=
      (discretePathAction_eq_zero_iff n u q (hAnonneg u huA) hq).mp
        hzero.symm
    exact hqNotMem (huq ▸ huA)
  exact ⟨u, huA, hpos, hmin⟩

/-- Hamiltonian contribution of finite Poisson jump channels. -/
noncomputable def jumpHamiltonian (q p : Jump → ℝ) : ℝ :=
  ∑ a, q a * (Real.exp (p a) - 1)

/-- Pairing of controlled jump fluxes with co-state increments. -/
def controlPairing (u p : Jump → ℝ) : ℝ :=
  ∑ a, u a * p a

/-- Exact finite-dimensional primal--dual gap. -/
theorem finite_primal_dual_gap (u q p : Jump → ℝ)
    (hu : ∀ a, 0 < u a) (hq : ∀ a, 0 < q a) :
    action u q - (controlPairing u p - jumpHamiltonian q p) =
      ∑ a, poissonCost (u a) (q a * Real.exp (p a)) := by
  simp only [action, controlPairing, jumpHamiltonian]
  calc
    (∑ a, poissonCost (u a) (q a)) -
        ((∑ a, u a * p a) - ∑ a, q a * (Real.exp (p a) - 1)) =
      ((∑ a, poissonCost (u a) (q a)) - ∑ a, u a * p a) +
        ∑ a, q a * (Real.exp (p a) - 1) := by ring
    _ = (∑ a, (poissonCost (u a) (q a) - u a * p a)) +
        ∑ a, q a * (Real.exp (p a) - 1) := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ a, ((poissonCost (u a) (q a) - u a * p a) +
        q a * (Real.exp (p a) - 1)) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ a, poissonCost (u a) (q a * Real.exp (p a)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact poissonCost_tilt_gap (hu a) (hq a)

/-- Exact finite-channel gap allowing controlled channels to be switched off. -/
theorem finite_primal_dual_gap_nonneg (u q p : Jump → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hq : ∀ a, 0 < q a) :
    action u q - (controlPairing u p - jumpHamiltonian q p) =
      ∑ a, poissonCost (u a) (q a * Real.exp (p a)) := by
  simp only [action, controlPairing, jumpHamiltonian]
  calc
    (∑ a, poissonCost (u a) (q a)) -
        ((∑ a, u a * p a) - ∑ a, q a * (Real.exp (p a) - 1)) =
      ∑ a, (poissonCost (u a) (q a) -
        (u a * p a - q a * (Real.exp (p a) - 1))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ = ∑ a, poissonCost (u a) (q a * Real.exp (p a)) := by
      apply Finset.sum_congr rfl
      intro a _
      rcases (hu a).eq_or_lt with hua | hua
      · rw [← hua]
        simp [poissonCost]
        ring
      · calc
          poissonCost (u a) (q a) -
              (u a * p a - q a * (Real.exp (p a) - 1)) =
            poissonCost (u a) (q a) - u a * p a +
              q a * (Real.exp (p a) - 1) := by ring
          _ = poissonCost (u a) (q a * Real.exp (p a)) :=
            poissonCost_tilt_gap hua (hq a)

/-- Time-integrated finite-channel primal--dual gap and exact calibration.
A finite-bin model is obtained by taking `Jump` to be the disjoint union of
aging and reset channels; `hpathDual` is the controlled continuity-equation
chain rule for the co-state pairing. -/
theorem integral_finite_primal_dual_gap_and_calibration
    {Time : Type*} [MeasurableSpace Time] (μ : Measure Time)
    (u q p : Time → Jump → ℝ) (pathDual : ℝ)
    (hpathDual : pathDual =
      ∫ t, controlPairing (u t) (p t) - jumpHamiltonian (q t) (p t) ∂μ)
    (hu : ∀ᵐ t ∂μ, ∀ a, 0 ≤ u t a)
    (hq : ∀ᵐ t ∂μ, ∀ a, 0 < q t a)
    (haction : Integrable (fun t ↦ action (u t) (q t)) μ)
    (hdual : Integrable (fun t ↦
      controlPairing (u t) (p t) - jumpHamiltonian (q t) (p t)) μ)
    (hgap : Integrable (fun t ↦
      ∑ a, poissonCost (u t a) (q t a * Real.exp (p t a))) μ) :
    ((∫ t, action (u t) (q t) ∂μ) - pathDual =
        ∫ t, ∑ a, poissonCost (u t a)
          (q t a * Real.exp (p t a)) ∂μ) ∧
      0 ≤ (∫ t, action (u t) (q t) ∂μ) - pathDual ∧
      ((∫ t, action (u t) (q t) ∂μ) - pathDual = 0 ↔
        ∀ᵐ t ∂μ, ∀ a, u t a = q t a * Real.exp (p t a)) := by
  have hexact :
      (∫ t, action (u t) (q t) ∂μ) - pathDual =
        ∫ t, ∑ a, poissonCost (u t a)
          (q t a * Real.exp (p t a)) ∂μ := by
    rw [hpathDual, ← integral_sub haction hdual]
    apply integral_congr_ae
    filter_upwards [hu, hq] with t hut hqt
    exact finite_primal_dual_gap_nonneg (u t) (q t) (p t) hut hqt
  have hsumNonneg : ∀ᵐ t ∂μ,
      0 ≤ ∑ a, poissonCost (u t a)
        (q t a * Real.exp (p t a)) := by
    filter_upwards [hu, hq] with t hut hqt
    exact Finset.sum_nonneg fun a _ ↦
      poissonCost_nonneg (hut a) (mul_pos (hqt a) (Real.exp_pos (p t a)))
  refine ⟨hexact, ?_, ?_⟩
  · rw [hexact]
    exact integral_nonneg_of_ae hsumNonneg
  · rw [hexact, integral_eq_zero_iff_of_nonneg_ae hsumNonneg hgap]
    constructor
    · intro hzero
      filter_upwards [hzero, hu, hq] with t hzt hut hqt
      intro a
      have hcomponent :
          poissonCost (u t a) (q t a * Real.exp (p t a)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦
          poissonCost_nonneg (hut b)
            (mul_pos (hqt b) (Real.exp_pos (p t b))))).mp hzt a
          (Finset.mem_univ a)
      exact (poissonCost_eq_zero_iff (hut a)
        (mul_pos (hqt a) (Real.exp_pos (p t a)))).mp hcomponent
    · intro heq
      filter_upwards [heq, hq] with t het hqt
      apply Finset.sum_eq_zero
      intro a _
      rw [het a]
      exact (poissonCost_eq_zero_iff
        (mul_pos (hqt a) (Real.exp_pos (p t a))).le
        (mul_pos (hqt a) (Real.exp_pos (p t a)))).mpr rfl

/-- Exact entropy calibration of the exponentially tilted finite-channel
flux.  This is the pointwise algebra in the canonical-bridge action formula:
when `uα = rα exp(p·ξα)`, the Hamiltonian dual integrand equals the
Poisson relative-entropy integrand exactly. -/
theorem finite_dual_eq_action_of_exponential_tilt
    (u q p : Jump → ℝ) (hu : ∀ a, 0 < u a) (hq : ∀ a, 0 < q a)
    (htilt : ∀ a, u a = q a * Real.exp (p a)) :
    controlPairing u p - jumpHamiltonian q p = action u q := by
  have hgap := finite_primal_dual_gap u q p hu hq
  have hzero : ∑ a, poissonCost (u a) (q a * Real.exp (p a)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _ha
    rw [← htilt a]
    exact (poissonCost_eq_zero_iff (hu a).le (hu a)).2 rfl
  linarith

/-- Integrated canonical-bridge entropy calibration.  No integrability
side condition is needed for this equality because the two integrands agree
pointwise before integration. -/
theorem integral_finite_dual_eq_action_of_exponential_tilt
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u q p : Ω → Jump → ℝ)
    (hu : ∀ x a, 0 < u x a) (hq : ∀ x a, 0 < q x a)
    (htilt : ∀ x a, u x a = q x a * Real.exp (p x a)) :
    (∫ x, controlPairing (u x) (p x) - jumpHamiltonian (q x) (p x) ∂μ) =
      ∫ x, action (u x) (q x) ∂μ := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦
    finite_dual_eq_action_of_exponential_tilt (u x) (q x) (p x)
      (hu x) (hq x) (htilt x)

/-! ### Classical finite-channel canonical bridges -/

/-- Controlled reaction drift generated by finite channel fluxes. -/
def reactionDrift {State : Type*} [AddCommMonoid State] [Module ℝ State]
    (increment : Jump → State) (u : Jump → ℝ) : State :=
  ∑ a, u a • increment a

/-- Co-state increment seen by one reaction channel. -/
noncomputable def reactionMomentumIncrement
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    (momentum : State) (increment : Jump → State) (a : Jump) : ℝ :=
  @inner ℝ State _ momentum (increment a)

/-- Characteristic controlled-path semantics for a finite reaction system. -/
def IsReactionControlledPath
    {State : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]
    (path : ℝ → State) (increment : Jump → State) (u : ℝ → Jump → ℝ) : Prop :=
  ∀ t, HasDerivAt path (reactionDrift increment (u t)) t

/-- The first canonical equation makes the exponentially tilted channel
fluxes an admissible controlled path. -/
theorem canonical_tilted_flux_isReactionControlledPath
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    (path momentum : ℝ → State) (increment : Jump → State)
    (q : ℝ → Jump → ℝ)
    (hcanonical : ∀ t, HasDerivAt path
      (reactionDrift increment (fun a ↦ q t a * Real.exp
        (reactionMomentumIncrement (momentum t) increment a))) t) :
    IsReactionControlledPath path increment
      (fun t a ↦ q t a * Real.exp
        (reactionMomentumIncrement (momentum t) increment a)) := by
  intro t
  exact hcanonical t

theorem reactionPairing_eq_controlPairing
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    (momentum : State) (increment : Jump → State) (u : Jump → ℝ) :
    @inner ℝ State _ momentum (reactionDrift increment u) =
      controlPairing u (reactionMomentumIncrement momentum increment) := by
  simp only [reactionDrift, reactionMomentumIncrement, controlPairing,
    inner_sum, real_inner_smul_right]

/-- The classical canonical integrand `p · xdot - H` after substituting the
first canonical equation. -/
noncomputable def canonicalBridgeIntegrand
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    (momentum : State) (increment : Jump → State) (u q : Jump → ℝ) : ℝ :=
  @inner ℝ State _ momentum (reactionDrift increment u) -
    jumpHamiltonian q (reactionMomentumIncrement momentum increment)

theorem canonicalBridgeIntegrand_eq_action_of_exponential_tilt
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    (momentum : State) (increment : Jump → State) (u q : Jump → ℝ)
    (hu : ∀ a, 0 < u a) (hq : ∀ a, 0 < q a)
    (htilt : ∀ a, u a = q a * Real.exp
      (reactionMomentumIncrement momentum increment a)) :
    canonicalBridgeIntegrand momentum increment u q = action u q := by
  unfold canonicalBridgeIntegrand
  rw [reactionPairing_eq_controlPairing]
  exact finite_dual_eq_action_of_exponential_tilt u q
    (reactionMomentumIncrement momentum increment) hu hq htilt

theorem integral_canonicalBridgeIntegrand_eq_entropyAction
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    (μ : Measure ℝ) (momentum : ℝ → State) (increment : Jump → State)
    (u q : ℝ → Jump → ℝ)
    (hu : ∀ t a, 0 < u t a) (hq : ∀ t a, 0 < q t a)
    (htilt : ∀ t a, u t a = q t a * Real.exp
      (reactionMomentumIncrement (momentum t) increment a)) :
    (∫ t, canonicalBridgeIntegrand (momentum t) increment (u t) (q t) ∂μ) =
      ∫ t, action (u t) (q t) ∂μ := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦
    canonicalBridgeIntegrand_eq_action_of_exponential_tilt
      (momentum t) increment (u t) (q t) (hu t) (hq t) (htilt t)

/-- Along a classical canonical trajectory, the Hamiltonian derivative
vanishes by the two canonical equations.  The assumption `hchain` is the
ordinary finite-dimensional chain rule for the displayed Hamiltonian and
gradients. -/
theorem canonical_energy_constant_on_Icc
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    (energy : ℝ → ℝ) (gradState gradMomentum : ℝ → State) (T : ℝ)
    (_hT : 0 ≤ T)
    (hchain : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt energy
        (@inner ℝ State _ (gradState t) (gradMomentum t) +
          @inner ℝ State _ (gradMomentum t) (-gradState t)) t) :
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
      energy s = energy t := by
  have hzero : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt energy 0 t := by
    intro t ht
    convert hchain t ht using 1
    rw [inner_neg_right]
    rw [real_inner_comm (gradMomentum t) (gradState t)]
    ring
  intro s hs t ht
  rcases le_total s t with hst | hts
  · have hcont : ContinuousOn energy (Set.Icc s t) := by
      intro x hx
      exact (hzero x ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩).continuousAt.continuousWithinAt
    have hright : ∀ x ∈ Set.Ico s t,
        HasDerivWithinAt energy 0 (Set.Ici x) x := by
      intro x hx
      exact (hzero x ⟨hs.1.trans hx.1, hx.2.le.trans ht.2⟩).hasDerivWithinAt
    exact (constant_of_has_deriv_right_zero hcont hright t
      (Set.right_mem_Icc.mpr hst)).symm
  · have hcont : ContinuousOn energy (Set.Icc t s) := by
      intro x hx
      exact (hzero x ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩).continuousAt.continuousWithinAt
    have hright : ∀ x ∈ Set.Ico t s,
        HasDerivWithinAt energy 0 (Set.Ici x) x := by
      intro x hx
      exact (hzero x ⟨ht.1.trans hx.1, hx.2.le.trans hs.2⟩).hasDerivWithinAt
    exact constant_of_has_deriv_right_zero hcont hright s
      (Set.right_mem_Icc.mpr hts)

/-- Finite-dimensional dual value never exceeds the controlled action. -/
theorem finite_dual_le_action (u q p : Jump → ℝ)
    (hu : ∀ a, 0 < u a) (hq : ∀ a, 0 < q a) :
    controlPairing u p - jumpHamiltonian q p ≤ action u q := by
  rw [← sub_nonneg]
  rw [finite_primal_dual_gap u q p hu hq]
  exact Finset.sum_nonneg fun a _ =>
    poissonCost_nonneg (hu a).le (mul_pos (hq a) (Real.exp_pos (p a)))

/-- Finite-dimensional weak duality allowing controlled channels to be
switched off. -/
theorem finite_dual_le_action_nonneg (u q p : Jump → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hq : ∀ a, 0 < q a) :
    controlPairing u p - jumpHamiltonian q p ≤ action u q := by
  unfold controlPairing jumpHamiltonian action
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun a _ => poisson_fenchel_nonneg (hu a) (hq a)

/-- Simultaneous finite-channel approximation of the Poisson dual optimum. -/
theorem finite_dual_approx_ge_action_sub (u q : Jump → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hq : ∀ a, 0 < q a) {ε : ℝ} (hε : 0 < ε) :
    action u q - (Fintype.card Jump : ℝ) * ε ≤
      controlPairing u (fun a => poissonApproxTilt ε (u a) (q a)) -
        jumpHamiltonian q (fun a => poissonApproxTilt ε (u a) (q a)) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    poisson_dual_approx_ge_cost_sub hε (hu a) (hq a)
  simpa [action, controlPairing, jumpHamiltonian,
    Finset.sum_sub_distrib] using hsum

/-- Exact finite Poisson strong duality, including channels with zero
controlled intensity. -/
theorem action_isLUB_dual (u q : Jump → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hq : ∀ a, 0 < q a) :
    IsLUB (Set.range fun p : Jump → ℝ =>
      controlPairing u p - jumpHamiltonian q p) (action u q) := by
  refine ⟨?_, ?_⟩
  · rintro value ⟨p, rfl⟩
    exact finite_dual_le_action_nonneg u q p hu hq
  · intro bound hbound
    by_contra hnle
    have hba : bound < action u q := lt_of_not_ge hnle
    let n : ℝ := Fintype.card Jump
    let ε : ℝ := (action u q - bound) / (n + 1)
    have hn : 0 ≤ n := by dsimp [n]; positivity
    have hden : 0 < n + 1 := by linarith
    have hε : 0 < ε := div_pos (sub_pos.mpr hba) hden
    have happrox := finite_dual_approx_ge_action_sub u q hu hq hε
    have hstrict : bound < action u q - n * ε := by
      dsimp [ε]
      rw [div_eq_mul_inv]
      have hden0 : n + 1 ≠ 0 := hden.ne'
      field_simp [hden0]
      nlinarith
    have hupper := hbound ⟨(fun a => poissonApproxTilt ε (u a) (q a)), rfl⟩
    dsimp [n] at happrox hstrict
    linarith

theorem csSup_finitePoissonDual_eq_action (u q : Jump → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hq : ∀ a, 0 < q a) :
    sSup (Set.range fun p : Jump → ℝ =>
      controlPairing u p - jumpHamiltonian q p) = action u q :=
  (action_isLUB_dual u q hu hq).csSup_eq (Set.range_nonempty _)

/-- Exact finite-dimensional dual attainment at the componentwise
logarithmic intensity ratio. -/
theorem finite_dual_attained (u q : Jump → ℝ)
    (hu : ∀ a, 0 < u a) (hq : ∀ a, 0 < q a) :
    controlPairing u (fun a => Real.log (u a / q a)) -
        jumpHamiltonian q (fun a => Real.log (u a / q a)) =
      action u q := by
  unfold controlPairing jumpHamiltonian action
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  exact poisson_fenchel_attained (hu a) (hq a)

/-- A finite-dimensional Hamiltonian including a deterministic transport
pairing. -/
noncomputable def hamiltonian (transport : ℝ) (q p : Jump → ℝ) : ℝ :=
  transport + jumpHamiltonian q p

/-- Hamilton--Jacobi subsolution certificate for one controlled segment.
`chainRule` is the finite-dimensional chain rule for the candidate potential;
the remaining inequality is proved from Poisson Fenchel duality. -/
theorem subsolution_segment_lower_bound
    (u q p : Jump → ℝ) (transport potentialInitial potentialFinal : ℝ)
    (hu : ∀ a, 0 < u a) (hq : ∀ a, 0 < q a)
    (chainRule : potentialFinal - potentialInitial =
      transport + controlPairing u p)
    (subsolution : hamiltonian transport q p ≤ 0) :
    potentialFinal - potentialInitial ≤ action u q := by
  have hdual := finite_dual_le_action u q p hu hq
  unfold hamiltonian at subsolution
  rw [chainRule]
  linarith

/-- Summed Hamilton--Jacobi certificate along a finite sequence of controlled
segments. -/
theorem subsolution_path_lower_bound (n : ℕ)
    (segmentAction potential : ℕ → ℝ)
    (hsegment : ∀ k < n,
      potential (k + 1) - potential k ≤ segmentAction k) :
    potential n - potential 0 ≤
      ∑ k ∈ Finset.range n, segmentAction k := by
  have hsum := Finset.sum_le_sum fun k hk => hsegment k (Finset.mem_range.mp hk)
  rwa [Finset.sum_range_sub] at hsum

section IntegratedAction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Poisson entropy action integrated over an arbitrary control space (for
the path LDP this space is time times age). -/
noncomputable def integratedPoissonAction (μ : Measure Ω)
    (u q : Ω → ℝ) : ℝ :=
  ∫ x, poissonCost (u x) (q x) ∂μ

/-- Fatou lower semicontinuity of the nonnegative Poisson action density
under pointwise convergence of controls.  The statement is in `ENNReal`, so
it remains valid even when the limiting action is infinite. -/
theorem lintegral_poissonCost_le_liminf
    (μ : Measure Ω) (u : ℕ → Ω → ℝ) (uLimit q : Ω → ℝ)
    (huMeas : ∀ n, Measurable (u n))
    (hqMeas : Measurable q) (hq : ∀ x, 0 < q x)
    (hconv : ∀ x, Tendsto (fun n ↦ u n x) atTop (nhds (uLimit x))) :
    ∫⁻ x, ENNReal.ofReal (poissonCost (uLimit x) (q x)) ∂μ ≤
      liminf (fun n ↦
        ∫⁻ x, ENNReal.ofReal (poissonCost (u n x) (q x)) ∂μ) atTop := by
  have hcostMeas (n : ℕ) : Measurable
      (fun x ↦ poissonCost (u n x) (q x)) :=
    measurable_poissonCost_comp (u n) q (huMeas n) hqMeas
      (fun x ↦ (hq x).ne')
  have hfatou := lintegral_liminf_le (μ := μ) (u := atTop)
    (fun n ↦ ENNReal.measurable_ofReal.comp (hcostMeas n))
  have hpoint (x : Ω) : Tendsto
      (fun n ↦ ENNReal.ofReal (poissonCost (u n x) (q x))) atTop
      (nhds (ENNReal.ofReal (poissonCost (uLimit x) (q x)))) := by
    have hpair : Tendsto (fun n ↦ (u n x, q x)) atTop
        (nhds (uLimit x, q x)) := (hconv x).prodMk_nhds tendsto_const_nhds
    have hcost := (continuousAt_poissonCost (u := uLimit x) (q := q x)
      (hq x).ne').tendsto.comp hpair
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcost
  have hliminf (x : Ω) : liminf
      (fun n ↦ ENNReal.ofReal (poissonCost (u n x) (q x))) atTop =
      ENNReal.ofReal (poissonCost (uLimit x) (q x)) :=
    (hpoint x).liminf_eq
  simpa only [Function.comp_apply, hliminf] using hfatou

/-- An integrated action sublevel gives an explicit `L¹` bound on the
controlled intensity.  This is the continuum analogue of finite-channel
equicoercivity and is a basic compact-containment estimate. -/
theorem integral_control_le_of_integratedPoissonAction_le
    (μ : Measure Ω) (u q : Ω → ℝ) (C p : ℝ)
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hp : 0 < p) (huInt : Integrable u μ) (hqInt : Integrable q μ)
    (haction : Integrable (fun x ↦ poissonCost (u x) (q x)) μ)
    (hcost : integratedPoissonAction μ u q ≤ C) :
    ∫ x, u x ∂μ ≤
      (C + (Real.exp p - 1) * ∫ x, q x ∂μ) / p := by
  have hleft : Integrable
      (fun x ↦ u x * p - q x * (Real.exp p - 1)) μ :=
    (huInt.mul_const p).sub (hqInt.mul_const (Real.exp p - 1))
  have hineq : ∀ᵐ x ∂μ,
      u x * p - q x * (Real.exp p - 1) ≤ poissonCost (u x) (q x) := by
    filter_upwards [hu, hq] with x hux hqx
    exact poisson_fenchel_nonneg hux hqx
  have hintegrated := integral_mono_ae hleft haction hineq
  rw [integral_sub (huInt.mul_const p) (hqInt.mul_const (Real.exp p - 1)),
    integral_mul_const, integral_mul_const] at hintegrated
  unfold integratedPoissonAction at hcost
  rw [le_div_iff₀ hp]
  nlinarith

/-- Integrated Hamiltonian dual functional associated with a measurable
Poisson control tilt. -/
noncomputable def integratedPoissonDual (μ : Measure Ω)
    (u q p : Ω → ℝ) : ℝ :=
  ∫ x, u x * p x - q x * (Real.exp (p x) - 1) ∂μ

noncomputable def integratedControlPairing (μ : Measure Ω)
    (u p : Ω → ℝ) : ℝ :=
  ∫ x, u x * p x ∂μ

noncomputable def integratedJumpHamiltonian (μ : Measure Ω)
    (q p : Ω → ℝ) : ℝ :=
  ∫ x, q x * (Real.exp (p x) - 1) ∂μ

noncomputable def integratedHamiltonian (μ : Measure Ω)
    (transport : ℝ) (q p : Ω → ℝ) : ℝ :=
  transport + integratedJumpHamiltonian μ q p

theorem integratedPoissonDual_eq_pairing_sub_hamiltonian
    (μ : Measure Ω) (u q p : Ω → ℝ)
    (hpairing : Integrable (fun x => u x * p x) μ)
    (hjump : Integrable (fun x => q x * (Real.exp (p x) - 1)) μ) :
    integratedPoissonDual μ u q p =
      integratedControlPairing μ u p - integratedJumpHamiltonian μ q p := by
  unfold integratedPoissonDual integratedControlPairing integratedJumpHamiltonian
  exact integral_sub hpairing hjump

/-- Continuum Poisson Fenchel inequality on an arbitrary control space. The
statement exposes the two integrability conditions required by the Bochner
integral and allows vanishing controlled intensities. -/
theorem integratedPoissonDual_le_action
    (μ : Measure Ω) (u q p : Ω → ℝ)
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hdual : Integrable
      (fun x => u x * p x - q x * (Real.exp (p x) - 1)) μ)
    (haction : Integrable (fun x => poissonCost (u x) (q x)) μ) :
    integratedPoissonDual μ u q p ≤ integratedPoissonAction μ u q := by
  unfold integratedPoissonDual integratedPoissonAction
  apply integral_mono_ae hdual haction
  filter_upwards [hu, hq] with x hux hqx
  exact poisson_fenchel_nonneg hux hqx

/-- Exact integrated controlled-path primal--dual gap on an arbitrary
occupation measure.  In the continuum age model the control space is
time--age and `p` is the reset increment of the test field; the controlled
weak equation identifies the pathwise dual with `integratedPoissonDual`.
The theorem also gives the exact almost-everywhere equality criterion. -/
theorem integratedPoisson_primal_dual_gap
    (μ : Measure Ω) (u q p : Ω → ℝ)
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hq : ∀ᵐ x ∂μ, 0 < q x)
    (haction : Integrable (fun x ↦ poissonCost (u x) (q x)) μ)
    (hdual : Integrable
      (fun x ↦ u x * p x - q x * (Real.exp (p x) - 1)) μ)
    (hgap : Integrable
      (fun x ↦ poissonCost (u x) (q x * Real.exp (p x))) μ) :
    (integratedPoissonAction μ u q - integratedPoissonDual μ u q p =
        integratedPoissonAction μ u (fun x ↦ q x * Real.exp (p x))) ∧
      0 ≤ integratedPoissonAction μ u q - integratedPoissonDual μ u q p ∧
      (integratedPoissonAction μ u q - integratedPoissonDual μ u q p = 0 ↔
        u =ᵐ[μ] fun x ↦ q x * Real.exp (p x)) := by
  have hexact :
      integratedPoissonAction μ u q - integratedPoissonDual μ u q p =
        integratedPoissonAction μ u (fun x ↦ q x * Real.exp (p x)) := by
    unfold integratedPoissonAction integratedPoissonDual
    rw [← integral_sub haction hdual]
    apply integral_congr_ae
    filter_upwards [hu, hq] with x hux hqx
    rcases hux.eq_or_lt with hux0 | huxpos
    · rw [← hux0]
      simp [poissonCost]
      ring
    · calc
        poissonCost (u x) (q x) -
            (u x * p x - q x * (Real.exp (p x) - 1)) =
          poissonCost (u x) (q x) - u x * p x +
            q x * (Real.exp (p x) - 1) := by ring
        _ = poissonCost (u x) (q x * Real.exp (p x)) :=
          poissonCost_tilt_gap huxpos hqx
  have hgapNonneg :
      0 ≤ᵐ[μ] fun x ↦ poissonCost (u x) (q x * Real.exp (p x)) := by
    filter_upwards [hu, hq] with x hux hqx
    exact poissonCost_nonneg hux (mul_pos hqx (Real.exp_pos (p x)))
  refine ⟨hexact, ?_, ?_⟩
  · rw [hexact]
    exact integral_nonneg_of_ae hgapNonneg
  · rw [hexact]
    unfold integratedPoissonAction
    rw [integral_eq_zero_iff_of_nonneg_ae hgapNonneg hgap]
    constructor
    · intro hzero
      filter_upwards [hzero, hu, hq] with x hx hux hqx
      exact (poissonCost_eq_zero_iff hux
        (mul_pos hqx (Real.exp_pos (p x)))).mp hx
    · intro heq
      filter_upwards [heq, hq] with x hx hqx
      rw [hx]
      exact (poissonCost_eq_zero_iff
        (mul_pos hqx (Real.exp_pos (p x))).le
        (mul_pos hqx (Real.exp_pos (p x)))).mpr rfl

/-- Controlled-path presentation of `integratedPoisson_primal_dual_gap`.
The single identity `hpathDual` is exactly what the controlled weak equation
and the time-dependent test-field chain rule provide for an admissible path. -/
theorem controlledPath_primal_dual_gap
    (μ : Measure Ω) (u q p : Ω → ℝ) (pathDual : ℝ)
    (hpathDual : pathDual = integratedPoissonDual μ u q p)
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hq : ∀ᵐ x ∂μ, 0 < q x)
    (haction : Integrable (fun x ↦ poissonCost (u x) (q x)) μ)
    (hdual : Integrable
      (fun x ↦ u x * p x - q x * (Real.exp (p x) - 1)) μ)
    (hgap : Integrable
      (fun x ↦ poissonCost (u x) (q x * Real.exp (p x))) μ) :
    (integratedPoissonAction μ u q - pathDual =
        integratedPoissonAction μ u (fun x ↦ q x * Real.exp (p x))) ∧
      0 ≤ integratedPoissonAction μ u q - pathDual ∧
      (integratedPoissonAction μ u q - pathDual = 0 ↔
        u =ᵐ[μ] fun x ↦ q x * Real.exp (p x)) := by
  rw [hpathDual]
  exact integratedPoisson_primal_dual_gap μ u q p hu hq haction hdual hgap

/-- For strictly positive controls, the logarithmic likelihood-ratio tilt
attains the continuum Poisson action pointwise and hence after integration. -/
theorem integratedPoissonDual_logRatio_eq_action
    (μ : Measure Ω) (u q : Ω → ℝ)
    (hu : ∀ᵐ x ∂μ, 0 < u x) (hq : ∀ᵐ x ∂μ, 0 < q x) :
    integratedPoissonDual μ u q (fun x => Real.log (u x / q x)) =
      integratedPoissonAction μ u q := by
  unfold integratedPoissonDual integratedPoissonAction
  apply integral_congr_ae
  filter_upwards [hu, hq] with x hux hqx
  exact poisson_fenchel_attained hux hqx

/-- On a finite control measure, the explicit recovery tilt remains
integrable even when the controlled intensity vanishes.  Its dual integrand
is squeezed between the action density and that density minus `ε`. -/
theorem integrable_poissonApproxDual
    (μ : Measure Ω) [IsFiniteMeasure μ] (u q : Ω → ℝ) (ε : ℝ)
    (huMeas : Measurable u) (hqMeas : Measurable q)
    (hu : ∀ x, 0 ≤ u x) (hq : ∀ x, 0 < q x) (hε : 0 < ε)
    (haction : Integrable (fun x => poissonCost (u x) (q x)) μ) :
    Integrable (fun x =>
      u x * poissonApproxTilt ε (u x) (q x) -
        q x * (Real.exp (poissonApproxTilt ε (u x) (q x)) - 1)) μ := by
  let dual := fun x =>
    u x * poissonApproxTilt ε (u x) (q x) -
      q x * (Real.exp (poissonApproxTilt ε (u x) (q x)) - 1)
  have htilt : Measurable (fun x => poissonApproxTilt ε (u x) (q x)) := by
    unfold poissonApproxTilt
    apply Measurable.ite (measurableSet_eq_fun huMeas measurable_const)
    · fun_prop
    · fun_prop
  have hdualMeas : Measurable dual := by
    dsimp [dual]
    fun_prop
  have hdom : ∀ x, |dual x| ≤ |poissonCost (u x) (q x)| + ε := by
    intro x
    have hcost0 := poissonCost_nonneg (hu x) (hq x)
    have hupper := poisson_fenchel_nonneg
      (p := poissonApproxTilt ε (u x) (q x)) (hu x) (hq x)
    have hlower := poisson_dual_approx_ge_cost_sub hε (hu x) (hq x)
    rw [abs_of_nonneg hcost0]
    rw [abs_le]
    constructor <;> linarith
  apply Integrable.mono (haction.norm.add (integrable_const ε))
    hdualMeas.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hε.le)]
    exact hdom x

/-- Integrated recovery estimate including the zero-intensity endpoint.  The
only loss is `ε` times the total mass of the control measure. -/
theorem integratedPoissonDual_approx_ge_action_sub
    (μ : Measure Ω) [IsFiniteMeasure μ] (u q : Ω → ℝ) (ε : ℝ)
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hq : ∀ᵐ x ∂μ, 0 < q x) (hε : 0 < ε)
    (hdual : Integrable (fun x =>
      u x * poissonApproxTilt ε (u x) (q x) -
        q x * (Real.exp (poissonApproxTilt ε (u x) (q x)) - 1)) μ)
    (haction : Integrable (fun x => poissonCost (u x) (q x)) μ) :
    integratedPoissonAction μ u q - μ.real Set.univ * ε ≤
      integratedPoissonDual μ u q
        (fun x => poissonApproxTilt ε (u x) (q x)) := by
  have hleft : Integrable (fun x => poissonCost (u x) (q x) - ε) μ :=
    haction.sub (integrable_const ε)
  have hineq : ∀ᵐ x ∂μ,
      poissonCost (u x) (q x) - ε ≤
        u x * poissonApproxTilt ε (u x) (q x) -
          q x * (Real.exp (poissonApproxTilt ε (u x) (q x)) - 1) := by
    filter_upwards [hu, hq] with x hux hqx
    exact poisson_dual_approx_ge_cost_sub hε hux hqx
  have hint := integral_mono_ae hleft hdual hineq
  rw [integral_sub haction (integrable_const ε), integral_const] at hint
  simpa [integratedPoissonAction, integratedPoissonDual, mul_comm] using hint

/-- Values of the integrated Hamiltonian dual over precisely those tilts for
which the dual integrand is Bochner integrable. -/
def integrablePoissonDualValues (μ : Measure Ω) (u q : Ω → ℝ) : Set ℝ :=
  {value | ∃ p : Ω → ℝ,
    Integrable (fun x => u x * p x - q x * (Real.exp (p x) - 1)) μ ∧
    value = integratedPoissonDual μ u q p}

/-- Exact continuum Poisson duality on a finite control measure, including
sets where the controlled intensity is zero.  The supremum is restricted only
by the mathematically necessary integrability of the dual integrand. -/
theorem integratedPoissonAction_isLUB_dual
    (μ : Measure Ω) [IsFiniteMeasure μ] (u q : Ω → ℝ)
    (huMeas : Measurable u) (hqMeas : Measurable q)
    (hu : ∀ x, 0 ≤ u x) (hq : ∀ x, 0 < q x)
    (haction : Integrable (fun x => poissonCost (u x) (q x)) μ) :
    IsLUB (integrablePoissonDualValues μ u q)
      (integratedPoissonAction μ u q) := by
  refine ⟨?_, ?_⟩
  · rintro value ⟨p, hp, rfl⟩
    exact integratedPoissonDual_le_action μ u q p
      (ae_of_all _ hu) (ae_of_all _ hq) hp haction
  · intro bound hbound
    by_contra hnle
    have hba : bound < integratedPoissonAction μ u q := lt_of_not_ge hnle
    let mass := μ.real Set.univ
    let ε := (integratedPoissonAction μ u q - bound) / (mass + 1)
    have hmass : 0 ≤ mass := by
      dsimp [mass]
      positivity
    have hden : 0 < mass + 1 := by linarith
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    let p : Ω → ℝ := fun x => poissonApproxTilt ε (u x) (q x)
    have hp : Integrable
        (fun x => u x * p x - q x * (Real.exp (p x) - 1)) μ := by
      dsimp [p]
      exact integrable_poissonApproxDual μ u q ε huMeas hqMeas hu hq hε haction
    have hmember : integratedPoissonDual μ u q p ≤ bound :=
      hbound ⟨p, hp, rfl⟩
    have happ := integratedPoissonDual_approx_ge_action_sub μ u q ε
      (ae_of_all _ hu) (ae_of_all _ hq) hε hp haction
    have hidentity :
        integratedPoissonAction μ u q - mass * ε - bound = ε := by
      dsimp [ε]
      field_simp [ne_of_gt hden]
      ring
    have hstrict : bound < integratedPoissonAction μ u q - mass * ε := by
      rw [← sub_pos, hidentity]
      exact hε
    change integratedPoissonAction μ u q - mass * ε ≤
      integratedPoissonDual μ u q p at happ
    linarith

/-- Supremum form of the preceding exact integrated duality theorem. -/
theorem csSup_integrablePoissonDualValues_eq_action
    (μ : Measure Ω) [IsFiniteMeasure μ] (u q : Ω → ℝ)
    (huMeas : Measurable u) (hqMeas : Measurable q)
    (hu : ∀ x, 0 ≤ u x) (hq : ∀ x, 0 < q x)
    (haction : Integrable (fun x => poissonCost (u x) (q x)) μ) :
    sSup (integrablePoissonDualValues μ u q) =
      integratedPoissonAction μ u q := by
  apply (integratedPoissonAction_isLUB_dual μ u q huMeas hqMeas hu hq
    haction).csSup_eq
  refine ⟨0, fun _ => 0, ?_, ?_⟩
  · simp
  · simp [integratedPoissonDual]

/-- Continuum Hamilton--Jacobi subsolution certificate. A chain rule for the
candidate potential and a nonpositive integrated Hamiltonian force every
controlled path to pay at least the potential increase. -/
theorem integrated_subsolution_lower_bound
    (μ : Measure Ω) (u q p : Ω → ℝ)
    (transport potentialInitial potentialFinal : ℝ)
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hpairing : Integrable (fun x => u x * p x) μ)
    (hjump : Integrable (fun x => q x * (Real.exp (p x) - 1)) μ)
    (haction : Integrable (fun x => poissonCost (u x) (q x)) μ)
    (chainRule : potentialFinal - potentialInitial =
      transport + integratedControlPairing μ u p)
    (subsolution : integratedHamiltonian μ transport q p ≤ 0) :
    potentialFinal - potentialInitial ≤ integratedPoissonAction μ u q := by
  have hdualInt : Integrable
      (fun x => u x * p x - q x * (Real.exp (p x) - 1)) μ :=
    hpairing.sub hjump
  have hfenchel := integratedPoissonDual_le_action μ u q p hu hq
    hdualInt haction
  have hdualEq := integratedPoissonDual_eq_pairing_sub_hamiltonian
    μ u q p hpairing hjump
  unfold integratedHamiltonian at subsolution
  rw [hdualEq] at hfenchel
  rw [chainRule]
  linarith

/-- Taking the infimum of a pathwise Hamilton--Jacobi certificate gives the
endpoint-set barrier bound `inf_B Phi - sup_A Phi`.  The explicit boundedness
and nonemptiness hypotheses are exactly those required for real-valued
conditional infima and suprema. -/
theorem quasipotential_ge_potential_endpoint_gap
    {State Path : Type*} (A B : Set State) (potential : State → ℝ)
    (initial final : Path → State) (action : Path → ℝ)
    (admissible : Path → Prop)
    (hpathExists : ∃ path, admissible path)
    (hActionBelow : BddBelow {value | ∃ path, admissible path ∧ action path = value})
    (hPotentialAAbove : BddAbove (potential '' A))
    (hPotentialBBelow : BddBelow (potential '' B))
    (hendpoints : ∀ path, admissible path →
      initial path ∈ A ∧ final path ∈ B)
    (hcertificate : ∀ path, admissible path →
      potential (final path) - potential (initial path) ≤ action path) :
    sInf (potential '' B) - sSup (potential '' A) ≤
      sInf {value | ∃ path, admissible path ∧ action path = value} := by
  have hActionNonempty :
      {value | ∃ path, admissible path ∧ action path = value}.Nonempty := by
    obtain ⟨path, hpath⟩ := hpathExists
    exact ⟨action path, path, hpath, rfl⟩
  apply (le_csInf_iff hActionBelow hActionNonempty).2
  intro value hvalue
  obtain ⟨path, hpath, rfl⟩ := hvalue
  have hends := hendpoints path hpath
  have hfinal : sInf (potential '' B) ≤ potential (final path) :=
    csInf_le hPotentialBBelow ⟨final path, hends.2, rfl⟩
  have hinitial : potential (initial path) ≤ sSup (potential '' A) :=
    le_csSup hPotentialAAbove ⟨initial path, hends.1, rfl⟩
  exact (sub_le_sub hfinal hinitial).trans (hcertificate path hpath)

/-- The integrated continuum action has zero cost exactly when the control
equals the nominal intensity almost everywhere. -/
theorem integratedPoissonAction_eq_zero_iff
    (μ : Measure Ω) (u q : Ω → ℝ)
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hint : Integrable (fun x => poissonCost (u x) (q x)) μ) :
    integratedPoissonAction μ u q = 0 ↔ u =ᵐ[μ] q := by
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ poissonCost (u x) (q x) := by
    filter_upwards [hu, hq] with x hux hqx
    exact poissonCost_nonneg hux hqx
  rw [integratedPoissonAction,
    integral_eq_zero_iff_of_nonneg_ae hnonneg hint]
  constructor
  · intro hzero
    filter_upwards [hu, hq, hzero] with x hux hqx hcost
    exact (poissonCost_eq_zero_iff hux hqx).mp hcost
  · intro heq
    filter_upwards [hu, hq, heq] with x hux hqx heqx
    exact (poissonCost_eq_zero_iff hux hqx).mpr heqx

/-- Zero entropy cost turns every controlled weak balance into the nominal
weak age equation: the controlled reset intensity `u` can be replaced by
the physical intensity `q` in every integrable test pairing.  This is the
measure-theoretic core of the manuscript's zero-cost/age-PDE corollary. -/
theorem zero_action_controlled_balance_eq_nominal
    (μ : Measure Ω) (u q jump : Ω → ℝ)
    (hu : ∀ᵐ x ∂μ, 0 ≤ u x) (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hint : Integrable (fun x => poissonCost (u x) (q x)) μ)
    (hzero : integratedPoissonAction μ u q = 0)
    (initial final transport : ℝ)
    (hcontrolled :
      final =
        initial + transport + ∫ x, u x * jump x ∂μ) :
    final =
      initial + transport + ∫ x, q x * jump x ∂μ := by
  have heq :
      u =ᵐ[μ] q :=
    (integratedPoissonAction_eq_zero_iff μ u q hu hq hint).mp hzero
  rw [hcontrolled]
  congr 1
  apply integral_congr_ae
  filter_upwards [heq] with x hx
  rw [hx]

/-- Abstract dual-to-primal liminf transfer.  If every finite action
dominates each sampled dual functional, every sampled dual converges, and the
continuum action is the supremum of the limiting dual values, then the
manuscript's liminf lower bound holds in its equivalent epsilon/eventual
form.  Thus the remaining model-specific work is exactly convergence of the
sampled path duals. -/
theorem action_liminf_lower_bound_of_dual_convergence
    {Test : Type*} [Nonempty Test]
    (finiteAction : ℕ → ℝ) (finiteDual : ℕ → Test → ℝ)
    (continuumDual : Test → ℝ) (continuumAction : ℝ)
    (hfinite : ∀ n p, finiteDual n p ≤ finiteAction n)
    (hconverges : ∀ p, Tendsto (fun n ↦ finiteDual n p) atTop
      (nhds (continuumDual p)))
    (hsup : continuumAction = sSup (Set.range continuumDual)) :
    ∀ ε > 0, Filter.Eventually
      (fun n ↦ continuumAction - ε < finiteAction n) atTop := by
  intro ε hε
  have hlt : continuumAction - ε / 2 < sSup (Set.range continuumDual) := by
    rw [← hsup]
    linarith
  obtain ⟨value, ⟨p, rfl⟩, hp⟩ :=
    exists_lt_of_lt_csSup (Set.range_nonempty continuumDual) hlt
  have hnear : Filter.Eventually
      (fun n ↦ continuumDual p - ε / 2 < finiteDual n p) atTop :=
    (hconverges p).eventually (eventually_gt_nhds (by linarith))
  filter_upwards [hnear] with n hn
  exact lt_of_lt_of_le (by linarith) (hfinite n p)

/-- Concrete weak-topology version of the dual-to-primal liminf argument.
Weak convergence of finite control measures automatically gives convergence
of every bounded continuous sampled dual integrand; no abstract convergence
hypothesis remains. -/
theorem action_liminf_lower_bound_of_weak_measure_convergence
    {Ξ Test : Type*} [MeasurableSpace Ξ] [TopologicalSpace Ξ]
    [OpensMeasurableSpace Ξ] [Nonempty Test]
    (controlMeasure : ℕ → FiniteMeasure Ξ) (limitMeasure : FiniteMeasure Ξ)
    (dualIntegrand : Test → BoundedContinuousFunction Ξ ℝ)
    (finiteAction : ℕ → ℝ) (continuumAction : ℝ)
    (hcontrol : Tendsto controlMeasure atTop (nhds limitMeasure))
    (hfinite : ∀ n p,
      ∫ x, dualIntegrand p x ∂(controlMeasure n : Measure Ξ) ≤
        finiteAction n)
    (hsup : continuumAction = sSup (Set.range fun p ↦
      ∫ x, dualIntegrand p x ∂(limitMeasure : Measure Ξ))) :
    ∀ ε > 0, Filter.Eventually
      (fun n ↦ continuumAction - ε < finiteAction n) atTop := by
  apply action_liminf_lower_bound_of_dual_convergence finiteAction
    (fun n p ↦ ∫ x, dualIntegrand p x ∂(controlMeasure n : Measure Ξ))
    (fun p ↦ ∫ x, dualIntegrand p x ∂(limitMeasure : Measure Ξ))
    continuumAction hfinite
  · intro p
    exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hcontrol)
      (dualIntegrand p)
  · exact hsup

/-- Actions of admissible paths having one prescribed duration. -/
def fixedTimeActionSet {Path : Type*} (duration action : Path → ℝ)
    (admissible : Path → Prop) (T : ℝ) : Set ℝ :=
  {value | ∃ path, admissible path ∧ duration path = T ∧ action path = value}

/-- The minimal action among paths of duration `T`. -/
noncomputable def fixedTimeMinimalAction {Path : Type*} (duration action : Path → ℝ)
    (admissible : Path → Prop) (T : ℝ) : ℝ :=
  sInf (fixedTimeActionSet duration action admissible T)

/-- The variable-time quasipotential of an admissible path family. -/
noncomputable def pathQuasipotential {Path : Type*} (action : Path → ℝ)
    (admissible : Path → Prop) : ℝ :=
  sInf {value | ∃ path, admissible path ∧ action path = value}

/-- A displayed classical bridge is an admissible competitor in the
variable-time quasipotential, hence gives an upper bound on it. -/
theorem pathQuasipotential_le_of_admissible
    {Path : Type*} (action : Path → ℝ) (admissible : Path → Prop)
    (hbelow : BddBelow {value | ∃ path, admissible path ∧ action path = value})
    (bridge : Path) (hbridge : admissible bridge) :
    pathQuasipotential action admissible ≤ action bridge := by
  apply csInf_le hbelow
  exact ⟨bridge, hbridge, rfl⟩

/-- Complete finite classical-bridge proposition: the first canonical
equation gives an admissible exponentially tilted control, its canonical
action is exactly the Poisson entropy action, it is a variational upper-bound
competitor, and the Hamiltonian energy is constant along the bridge. -/
theorem canonical_bridge_action_and_exact_entropy_calibration
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {Path : Type*} (μ : Measure ℝ)
    (path momentum : ℝ → State) (increment : Jump → State)
    (q : ℝ → Jump → ℝ)
    (bridge : Path) (pathAction : Path → ℝ) (admissible : Path → Prop)
    (hbelow : BddBelow
      {value | ∃ candidate, admissible candidate ∧ pathAction candidate = value})
    (hq : ∀ t a, 0 < q t a)
    (hcanonical : ∀ t, HasDerivAt path
      (reactionDrift increment (fun a ↦ q t a * Real.exp
        (reactionMomentumIncrement (momentum t) increment a))) t)
    (hbridgeAdmissible :
      IsReactionControlledPath path increment
        (fun t a ↦ q t a * Real.exp
          (reactionMomentumIncrement (momentum t) increment a)) →
      admissible bridge)
    (hbridgeAction : pathAction bridge =
      ∫ t, canonicalBridgeIntegrand (momentum t) increment
        (fun a ↦ q t a * Real.exp
          (reactionMomentumIncrement (momentum t) increment a))
        (q t) ∂μ)
    (energy : ℝ → ℝ) (gradState gradMomentum : ℝ → State)
    (T : ℝ) (hT : 0 ≤ T)
    (hchain : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt energy
        (@inner ℝ State _ (gradState t) (gradMomentum t) +
          @inner ℝ State _ (gradMomentum t) (-gradState t)) t) :
    IsReactionControlledPath path increment
        (fun t a ↦ q t a * Real.exp
          (reactionMomentumIncrement (momentum t) increment a)) ∧
      (∫ t, canonicalBridgeIntegrand (momentum t) increment
          (fun a ↦ q t a * Real.exp
            (reactionMomentumIncrement (momentum t) increment a))
          (q t) ∂μ) =
        ∫ t, action
          (fun a ↦ q t a * Real.exp
            (reactionMomentumIncrement (momentum t) increment a))
          (q t) ∂μ ∧
      pathQuasipotential pathAction admissible ≤
        ∫ t, action
          (fun a ↦ q t a * Real.exp
            (reactionMomentumIncrement (momentum t) increment a))
          (q t) ∂μ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        energy s = energy t := by
  let u : ℝ → Jump → ℝ := fun t a ↦ q t a * Real.exp
    (reactionMomentumIncrement (momentum t) increment a)
  have hu : ∀ t a, 0 < u t a := fun t a ↦
    mul_pos (hq t a) (Real.exp_pos _)
  have htilt : ∀ t a, u t a = q t a * Real.exp
      (reactionMomentumIncrement (momentum t) increment a) := fun _ _ ↦ rfl
  have hcontrolled : IsReactionControlledPath path increment u := by
    exact canonical_tilted_flux_isReactionControlledPath
      path momentum increment q hcanonical
  have hcalibration := integral_canonicalBridgeIntegrand_eq_entropyAction
    μ momentum increment u q hu hq htilt
  refine ⟨hcontrolled, hcalibration, ?_, ?_⟩
  · calc
      pathQuasipotential pathAction admissible ≤ pathAction bridge :=
        pathQuasipotential_le_of_admissible pathAction admissible hbelow
          bridge (hbridgeAdmissible hcontrolled)
      _ = ∫ t, canonicalBridgeIntegrand (momentum t) increment (u t) (q t) ∂μ :=
        hbridgeAction
      _ = ∫ t, action (u t) (q t) ∂μ := hcalibration
  · exact canonical_energy_constant_on_Icc energy gradState gradMomentum
      T hT hchain

/-- Zero-cost waiting at an equilibrium makes the fixed-time minimal action
antitone.  Its large-time limit is exactly the variable-time quasipotential.

The hypothesis `hwait` is the precise path-level content of the manuscript's
assumption that the initial set contains a deterministic equilibrium: a path
of duration `S` can be prefixed by `T - S` units of equilibrium waiting
without changing its action. -/
theorem finiteTimeMinimalAction_antitone_and_tendsto_quasipotential
    {Path : Type*} (duration action : Path → ℝ)
    (admissible : Path → Prop)
    (hDurationPos : ∀ path, admissible path → 0 < duration path)
    (hFixedNonempty : ∀ T : {T : ℝ // 0 < T},
      (fixedTimeActionSet duration action admissible T.1).Nonempty)
    (hActionBelow : BddBelow {value | ∃ path, admissible path ∧ action path = value})
    (hwait : ∀ {S T : {T : ℝ // 0 < T}}, S ≤ T →
      ∀ path, admissible path → duration path = S.1 →
      ∃ waited, admissible waited ∧ duration waited = T.1 ∧
        action waited = action path) :
    Antitone (fun T : {T : ℝ // 0 < T} ↦
      fixedTimeMinimalAction duration action admissible T.1) ∧
      Tendsto (fun T : {T : ℝ // 0 < T} ↦
        fixedTimeMinimalAction duration action admissible T.1) atTop
        (nhds (pathQuasipotential action admissible)) := by
  let fixedSet := fixedTimeActionSet duration action admissible
  let J : {T : ℝ // 0 < T} → ℝ := fun T ↦
    fixedTimeMinimalAction duration action admissible T.1
  let allActions : Set ℝ :=
    {value | ∃ path, admissible path ∧ action path = value}
  have hsubset : ∀ T, fixedSet T ⊆ allActions := by
    intro T value hvalue
    obtain ⟨path, hpath, -, haction⟩ := hvalue
    exact ⟨path, hpath, haction⟩
  have hFixedBelow : ∀ T, BddBelow (fixedSet T) :=
    fun T ↦ hActionBelow.mono (hsubset T)
  have hanti : Antitone J := by
    intro S T hST
    apply le_csInf (hFixedNonempty S)
    intro value hvalue
    obtain ⟨path, hpath, hduration, haction⟩ := hvalue
    obtain ⟨waited, hwaited, hwaitedDuration, hwaitedAction⟩ :=
      hwait hST path hpath hduration
    apply csInf_le (hFixedBelow T.1)
    exact ⟨waited, hwaited, hwaitedDuration, hwaitedAction.trans haction⟩
  have hAllNonempty : allActions.Nonempty := by
    obtain ⟨value, hvalue⟩ := hFixedNonempty ⟨1, by positivity⟩
    exact ⟨value, hsubset 1 hvalue⟩
  have hRangeBelow : BddBelow (Set.range J) := by
    obtain ⟨lower, hlower⟩ := hActionBelow
    refine ⟨lower, ?_⟩
    intro value hvalue
    obtain ⟨T, rfl⟩ := hvalue
    apply le_csInf (hFixedNonempty T)
    intro candidate hcandidate
    exact hlower (hsubset T.1 hcandidate)
  have hInfEq : sInf (Set.range J) = pathQuasipotential action admissible := by
    apply le_antisymm
    · apply le_csInf hAllNonempty
      intro value hvalue
      obtain ⟨path, hpath, rfl⟩ := hvalue
      let T : {T : ℝ // 0 < T} := ⟨duration path, hDurationPos path hpath⟩
      exact (csInf_le hRangeBelow ⟨T, rfl⟩).trans
        (csInf_le (hFixedBelow (duration path)) ⟨path, hpath, rfl, rfl⟩)
    · apply le_csInf (Set.range_nonempty J)
      intro value hvalue
      obtain ⟨T, rfl⟩ := hvalue
      apply le_csInf (hFixedNonempty T)
      intro candidate hcandidate
      exact csInf_le hActionBelow (hsubset T.1 hcandidate)
  refine ⟨hanti, ?_⟩
  have htendsto : Tendsto J atTop (nhds (sInf (Set.range J))) := by
    simpa only [sInf_range] using tendsto_atTop_ciInf hanti hRangeBelow
  rw [hInfEq] at htendsto
  exact htendsto

end IntegratedAction

/-! ## Convex repair of approximate Hamilton--Jacobi subsolutions -/

/-- Mixing coefficient that exactly balances a nonnegative numerical defect
against a strictly negative calibrator margin. -/
noncomputable def repairWeight (ε σ : ℝ) : ℝ :=
  ε / (σ + ε)

/-- The manuscript's convex-repair theorem in an arbitrary real momentum
space. A Hamiltonian defect at most `ε` is repaired by mixing with a
calibrator of margin `σ`; convexity makes the repaired momentum an exact
subsolution. -/
theorem convex_repair_subsolution
    {State Momentum : Type*} [AddCommMonoid Momentum] [Module ℝ Momentum]
    (hamiltonian : State → Momentum → ℝ)
    (numerical calibrator : State → Momentum)
    (ε σ : ℝ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hconvex : ∀ state, ConvexOn ℝ Set.univ (hamiltonian state))
    (hnumerical : ∀ state, hamiltonian state (numerical state) ≤ ε)
    (hcalibrator : ∀ state, hamiltonian state (calibrator state) ≤ -σ) :
    ∀ state,
      hamiltonian state
          ((1 - repairWeight ε σ) • numerical state +
            repairWeight ε σ • calibrator state) ≤ 0 := by
  intro state
  have hden : 0 < σ + ε := by linarith
  have hαnonneg : 0 ≤ repairWeight ε σ := by
    exact div_nonneg hε hden.le
  have hαle : repairWeight ε σ ≤ 1 := by
    rw [repairWeight, div_le_one hden]
    linarith
  have hconvexBound := (hconvex state).2
    (Set.mem_univ (numerical state)) (Set.mem_univ (calibrator state))
    (sub_nonneg.mpr hαle) hαnonneg (by ring)
  calc
    hamiltonian state
        ((1 - repairWeight ε σ) • numerical state +
          repairWeight ε σ • calibrator state) ≤
        (1 - repairWeight ε σ) • hamiltonian state (numerical state) +
          repairWeight ε σ • hamiltonian state (calibrator state) := hconvexBound
    _ ≤ (1 - repairWeight ε σ) * ε + repairWeight ε σ * (-σ) := by
      simp only [smul_eq_mul]
      gcongr
      · exact hnumerical state
      · exact hcalibrator state
    _ = 0 := by
      rw [repairWeight]
      field_simp [hden.ne']
      ring

/-! ## Explicit strict envelope calibrator -/

/-- A strict-convex zero-energy branch is strictly negative at every proper
positive rescaling of its nonzero root. -/
theorem strictConvex_scaled_zero_lt
    (f : ℝ → ℝ) (root β : ℝ)
    (hconvex : StrictConvexOn ℝ (Set.Ici 0) f)
    (hrootPos : 0 < root) (hβPos : 0 < β) (hβlt : β < 1)
    (hzero : f 0 = 0) (hroot : f root = 0) :
    f (β * root) < 0 := by
  have hstrict := hconvex.2
    (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    (show root ∈ Set.Ici 0 by exact hrootPos.le)
    hrootPos.ne (sub_pos.mpr hβlt) hβPos (by ring)
  simpa only [smul_eq_mul, zero_mul, add_zero, hzero, hroot, mul_zero,
    zero_add] using hstrict

/-- Uniform compact form of the manuscript's explicit envelope calibrator.
The maximizing parameter realizes the supremum in the displayed definition
of the strict margin, and strict convexity makes its negative a positive
uniform constant. -/
theorem explicit_strict_envelope_calibrator
    {Param : Type*} [TopologicalSpace Param]
    (K : Set Param) (H : Param → ℝ → ℝ) (root : Param → ℝ) (β : ℝ)
    (hKCompact : IsCompact K) (hKNonempty : K.Nonempty)
    (hscaledContinuous : ContinuousOn (fun m ↦ H m (β * root m)) K)
    (hconvex : ∀ m ∈ K, StrictConvexOn ℝ (Set.Ici 0) (H m))
    (hrootPos : ∀ m ∈ K, 0 < root m)
    (hzero : ∀ m ∈ K, H m 0 = 0)
    (hroot : ∀ m ∈ K, H m (root m) = 0)
    (hβPos : 0 < β) (hβlt : β < 1) :
    ∃ maximizer ∈ K,
      0 < -(H maximizer (β * root maximizer)) ∧
        (∀ m ∈ K,
          H m (β * root m) ≤
            -(-(H maximizer (β * root maximizer)))) := by
  obtain ⟨maximizer, hmaximizer, hmax⟩ :=
    hKCompact.exists_isMaxOn hKNonempty hscaledContinuous
  have hnegative : H maximizer (β * root maximizer) < 0 :=
    strictConvex_scaled_zero_lt (H maximizer) (root maximizer) β
      (hconvex maximizer hmaximizer) (hrootPos maximizer hmaximizer)
      hβPos hβlt (hzero maximizer hmaximizer) (hroot maximizer hmaximizer)
  refine ⟨maximizer, hmaximizer, neg_pos.mpr hnegative, ?_⟩
  intro m hm
  simpa using hmax hm

/-- Profile-level form of the explicit calibrator.  Any Hamiltonian dominated
by the scalar envelope inherits the same compact uniform negative margin. -/
theorem explicit_strict_envelope_calibrator_for_profiles
    {Param State : Type*} [TopologicalSpace Param]
    (K : Set Param) (H : Param → ℝ → ℝ) (root : Param → ℝ) (β : ℝ)
    (mean : State → Param) (profileHamiltonian : State → ℝ)
    (hKCompact : IsCompact K) (hKNonempty : K.Nonempty)
    (hscaledContinuous : ContinuousOn (fun m ↦ H m (β * root m)) K)
    (hconvex : ∀ m ∈ K, StrictConvexOn ℝ (Set.Ici 0) (H m))
    (hrootPos : ∀ m ∈ K, 0 < root m)
    (hzero : ∀ m ∈ K, H m 0 = 0)
    (hroot : ∀ m ∈ K, H m (root m) = 0)
    (hβPos : 0 < β) (hβlt : β < 1)
    (henvelope : ∀ state, mean state ∈ K →
      profileHamiltonian state ≤ H (mean state) (β * root (mean state))) :
    ∃ σ > 0, ∀ state, mean state ∈ K → profileHamiltonian state ≤ -σ := by
  obtain ⟨maximizer, hmaximizer, hmargin, huniform⟩ :=
    explicit_strict_envelope_calibrator K H root β hKCompact hKNonempty
      hscaledContinuous hconvex hrootPos hzero hroot hβPos hβlt
  refine ⟨-(H maximizer (β * root maximizer)), hmargin, ?_⟩
  intro state hstate
  exact (henvelope state hstate).trans (huniform (mean state) hstate)

/-! ## The nonzero root of a strictly convex scalar envelope -/

/-- A continuous strictly convex function that vanishes at zero, is negative
at some positive point, and is coercive at `+∞` has exactly one positive
zero.  This is the pointwise existence-and-uniqueness core of the manuscript's
adaptive-envelope root lemma. -/
theorem existsUnique_positive_zero_of_strictConvex_coercive
    (f : ℝ → ℝ)
    (hcontinuous : Continuous f)
    (hstrict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hzero : f 0 = 0)
    (hnegative : ∃ x, 0 < x ∧ f x < 0)
    (hcoercive : Tendsto f atTop atTop) :
    ∃! root : ℝ, 0 < root ∧ f root = 0 := by
  obtain ⟨x, hxPos, hfxNeg⟩ := hnegative
  have heventually := tendsto_atTop.1 hcoercive (0 : ℝ)
  have hlarge : ∀ᶠ y in atTop, x < y :=
    eventually_gt_atTop x
  obtain ⟨y, hfyNonneg, hxy⟩ := (heventually.and hlarge).exists
  have hxyLe : x ≤ y := hxy.le
  have hzeroBetween : (0 : ℝ) ∈ Set.Icc (f x) (f y) :=
    ⟨hfxNeg.le, hfyNonneg⟩
  obtain ⟨root, hrootMem, hrootZero⟩ :=
    (intermediate_value_Icc hxyLe hcontinuous.continuousOn hzeroBetween)
  have hrootPos : 0 < root := by
    have hxr : x ≤ root := hrootMem.1
    exact hxPos.trans_le hxr
  refine ⟨root, ⟨hrootPos, hrootZero⟩, ?_⟩
  intro other hother
  rcases hother with ⟨hotherPos, hotherZero⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hotherRoot | hrootOther
  · have hinside : other ∈ openSegment ℝ 0 root := by
      rw [openSegment_eq_Ioo hrootPos]
      exact ⟨hotherPos, hotherRoot⟩
    have hlt := hstrict.lt_on_openSegment
      (show (0 : ℝ) ∈ Set.Ici 0 by simp)
      (show root ∈ Set.Ici 0 by exact hrootPos.le)
      (ne_of_lt hrootPos) hinside
    rw [hzero, hrootZero, max_self] at hlt
    exact (hotherZero ▸ hlt).false
  · have hinside : root ∈ openSegment ℝ 0 other := by
      rw [openSegment_eq_Ioo hotherPos]
      exact ⟨hrootPos, hrootOther⟩
    have hlt := hstrict.lt_on_openSegment
      (show (0 : ℝ) ∈ Set.Ici 0 by simp)
      (show other ∈ Set.Ici 0 by exact hotherPos.le)
      (ne_of_lt hotherPos) hinside
    rw [hzero, hotherZero, max_self] at hlt
    exact (hrootZero ▸ hlt).false

/-- At the unique positive zero, any classical derivative is strictly
positive.  Strict convexity makes the terminal derivative larger than the
positive secant slope from a negative interior point. -/
theorem positive_derivative_at_positive_zero_of_strictConvex
    (f : ℝ → ℝ) (root derivative : ℝ)
    (hstrict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hrootPos : 0 < root) (hrootZero : f root = 0)
    (hnegative : ∃ x, 0 < x ∧ x < root ∧ f x < 0)
    (hderivative : HasDerivAt f derivative root) :
    0 < derivative := by
  obtain ⟨x, hxPos, hxRoot, hfxNeg⟩ := hnegative
  have hslopePos : 0 < slope f x root := by
    rw [slope_def_field, hrootZero]
    positivity
  exact hslopePos.trans (hstrict.slope_lt_of_hasDerivAt
    (show x ∈ Set.Ici 0 by exact hxPos.le)
    (show root ∈ Set.Ici 0 by exact hrootPos.le)
    hxRoot hderivative)

/-- A negative derivative at the zero endpoint supplies the negative interior
point required by the coercive root theorem. -/
theorem exists_positive_point_strictly_negative_of_deriv_zero_neg
    (f : ℝ → ℝ) (derivative : ℝ)
    (hzero : f 0 = 0)
    (hderivative : HasDerivAt f derivative 0)
    (hderivativeNeg : derivative < 0) :
    ∃ x, 0 < x ∧ f x < 0 := by
  have hslopeRight : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (nhds derivative) :=
    hderivative.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have hslopeNeg : ∀ᶠ x in 𝓝[>] (0 : ℝ), slope f 0 x < 0 :=
    hslopeRight.eventually (Iio_mem_nhds hderivativeNeg)
  obtain ⟨x, hslope, hxPos⟩ :=
    (hslopeNeg.and (self_mem_nhdsWithin :
      ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x ∈ Set.Ioi 0)).exists
  refine ⟨x, hxPos, ?_⟩
  rw [slope_def_field, hzero, sub_zero, sub_zero] at hslope
  rcases (div_neg_iff.mp hslope) with hwrong | hright
  · exact (not_lt_of_ge hxPos.le hwrong.2).elim
  · exact hright.1

/-- Pointwise form of the manuscript's nonzero-momentum lemma, including the
negative initial drift and the positive velocity at the unique uphill root. -/
theorem existsUnique_positive_zero_with_positive_derivative
    (f derivative : ℝ → ℝ) (derivativeAtZero : ℝ)
    (hcontinuous : Continuous f)
    (hstrict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hzero : f 0 = 0)
    (hderivativeZero : HasDerivAt f derivativeAtZero 0)
    (hderivativeZeroNeg : derivativeAtZero < 0)
    (hcoercive : Tendsto f atTop atTop)
    (hderivative : ∀ x, 0 < x → HasDerivAt f (derivative x) x) :
    ∃! root : ℝ, 0 < root ∧ f root = 0 ∧ 0 < derivative root := by
  obtain ⟨x, hxPos, hfxNeg⟩ :=
    exists_positive_point_strictly_negative_of_deriv_zero_neg
      f derivativeAtZero hzero hderivativeZero hderivativeZeroNeg
  obtain ⟨root, hroot, hrootUnique⟩ :=
    existsUnique_positive_zero_of_strictConvex_coercive f hcontinuous hstrict
      hzero ⟨x, hxPos, hfxNeg⟩ hcoercive
  have hxRoot : x < root := by
    by_contra hnot
    have hrootLe : root ≤ x := le_of_not_gt hnot
    have hrootNeX : root ≠ x := by
      intro heq
      rw [heq] at hroot
      linarith [hroot.2]
    have hrootLt : root < x := lt_of_le_of_ne hrootLe hrootNeX
    have hinside : root ∈ openSegment ℝ 0 x := by
      rw [openSegment_eq_Ioo hxPos]
      exact ⟨hroot.1, hrootLt⟩
    have hlt := hstrict.lt_on_openSegment
      (show (0 : ℝ) ∈ Set.Ici 0 by simp)
      (show x ∈ Set.Ici 0 by exact hxPos.le)
      (ne_of_lt hxPos) hinside
    rw [hzero, max_eq_left hfxNeg.le] at hlt
    linarith [hroot.2]
  have hrootDerivative : 0 < derivative root :=
    positive_derivative_at_positive_zero_of_strictConvex f root (derivative root)
      hstrict hroot.1 hroot.2 ⟨x, hxPos, hxRoot, hfxNeg⟩
      (hderivative root hroot.1)
  refine ⟨root, ⟨hroot.1, hroot.2, hrootDerivative⟩, ?_⟩
  intro other hother
  exact hrootUnique other ⟨hother.1, hother.2.1⟩

/-- Strict convexity fixes the sign between the zero endpoint and a positive
zero. -/
theorem strictConvex_negative_between_positive_zeros
    (f : ℝ → ℝ) (root x : ℝ)
    (hstrict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hzero : f 0 = 0) (hrootPos : 0 < root) (hrootZero : f root = 0)
    (hxPos : 0 < x) (hxRoot : x < root) :
    f x < 0 := by
  have hinside : x ∈ openSegment ℝ 0 root := by
    rw [openSegment_eq_Ioo hrootPos]
    exact ⟨hxPos, hxRoot⟩
  have hlt := hstrict.lt_on_openSegment
    (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    (show root ∈ Set.Ici 0 by exact hrootPos.le)
    (ne_of_lt hrootPos) hinside
  simpa [hzero, hrootZero] using hlt

/-- A positive derivative at a positive zero forces strict positivity to its
right. -/
theorem strictConvex_positive_after_positive_zero
    (f : ℝ → ℝ) (root x derivative : ℝ)
    (hstrict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hrootPos : 0 < root) (hrootZero : f root = 0)
    (hxRoot : root < x)
    (hderivative : HasDerivAt f derivative root)
    (hderivativePos : 0 < derivative) :
    0 < f x := by
  have hslopePos : 0 < slope f root x :=
    hderivativePos.trans (hstrict.lt_slope_of_hasDerivAt
      (show root ∈ Set.Ici 0 by exact hrootPos.le)
      (show x ∈ Set.Ici 0 by exact (hrootPos.trans hxRoot).le)
      hxRoot hderivative)
  rw [slope_def_field, hrootZero, sub_zero] at hslopePos
  rcases (div_pos_iff.mp hslopePos) with hright | hwrong
  · exact hright.1
  · exact (not_lt_of_ge (sub_pos.mpr hxRoot).le hwrong.2).elim

/-- Continuity of a supplied family of positive convex roots.  This packages
the local-uniform/uniqueness argument used in the manuscript: joint
continuity preserves one negative point to the left and one positive point to
the right, which traps every nearby unique root. -/
theorem continuous_positive_root_of_jointlyContinuous_strictConvex
    (H : ℝ → ℝ → ℝ) (root derivative : ℝ → ℝ)
    (hHContinuous : Continuous (Function.uncurry H))
    (hstrict : ∀ M, StrictConvexOn ℝ (Set.Ici 0) (H M))
    (hzero : ∀ M, H M 0 = 0)
    (hrootPos : ∀ M, 0 < root M)
    (hrootZero : ∀ M, H M (root M) = 0)
    (hderivative : ∀ M, HasDerivAt (H M) (derivative M) (root M))
    (hderivativePos : ∀ M, 0 < derivative M) :
    Continuous root := by
  rw [continuous_iff_continuousAt]
  intro M
  rw [Metric.continuousAt_iff]
  intro ε hε
  let e : ℝ := min (ε / 2) (root M / 2)
  have hePos : 0 < e := by
    exact lt_min (half_pos hε) (half_pos (hrootPos M))
  have heLtEps : e < ε :=
    (min_le_left _ _).trans_lt (half_lt_self hε)
  have hlowerPos : 0 < root M - e := by
    have heLe : e ≤ root M / 2 := min_le_right _ _
    linarith [hrootPos M]
  have hlowerNeg : H M (root M - e) < 0 :=
    strictConvex_negative_between_positive_zeros (H M) (root M) (root M - e)
      (hstrict M) (hzero M) (hrootPos M) (hrootZero M) hlowerPos (by linarith)
  have hupperPos : 0 < H M (root M + e) :=
    strictConvex_positive_after_positive_zero (H M) (root M) (root M + e)
      (derivative M) (hstrict M) (hrootPos M) (hrootZero M) (by linarith)
      (hderivative M) (hderivativePos M)
  have hlowerContinuous : Continuous (fun N ↦ H N (root M - e)) := by
    simpa [Function.uncurry] using
      hHContinuous.comp (continuous_id.prodMk continuous_const)
  have hupperContinuous : Continuous (fun N ↦ H N (root M + e)) := by
    simpa [Function.uncurry] using
      hHContinuous.comp (continuous_id.prodMk continuous_const)
  have hlowerEventually : ∀ᶠ N in nhds M, H N (root M - e) < 0 :=
    hlowerContinuous.continuousAt.eventually_lt continuousAt_const hlowerNeg
  have hupperEventually : ∀ᶠ N in nhds M, 0 < H N (root M + e) :=
    continuousAt_const.eventually_lt hupperContinuous.continuousAt hupperPos
  obtain ⟨δ, hδPos, hδ⟩ := Metric.mem_nhds_iff.mp
    (show {N : ℝ | H N (root M - e) < 0 ∧ 0 < H N (root M + e)} ∈ nhds M by
      exact hlowerEventually.and hupperEventually)
  refine ⟨δ, hδPos, ?_⟩
  intro N hNM
  have hsigns := hδ hNM
  change H N (root M - e) < 0 ∧ 0 < H N (root M + e) at hsigns
  have hlowerRoot : root M - e < root N := by
    by_contra hnot
    have hrootLe : root N ≤ root M - e := le_of_not_gt hnot
    rcases hrootLe.eq_or_lt with heq | hlt
    · have hfalse := hsigns.1
      rw [← heq, hrootZero N] at hfalse
      exact (lt_irrefl 0 hfalse).elim
    · have hpositive := strictConvex_positive_after_positive_zero
        (H N) (root N) (root M - e) (derivative N)
        (hstrict N) (hrootPos N) (hrootZero N) hlt
        (hderivative N) (hderivativePos N)
      linarith [hsigns.1]
  have hrootUpper : root N < root M + e := by
    by_contra hnot
    have hupperLe : root M + e ≤ root N := le_of_not_gt hnot
    rcases hupperLe.eq_or_lt with heq | hlt
    · have hfalse := hsigns.2
      rw [heq, hrootZero N] at hfalse
      exact (lt_irrefl 0 hfalse).elim
    · have hupperAgePos : 0 < root M + e :=
        (hrootPos M).trans (lt_add_of_pos_right _ hePos)
      have hnegative := strictConvex_negative_between_positive_zeros
        (H N) (root N) (root M + e) (hstrict N) (hzero N)
        (hrootPos N) (hrootZero N) hupperAgePos hlt
      linarith [hsigns.2]
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

/-- Once continuity has identified the chosen global root with Mathlib's
local implicit branch, the branch inherits the full `C^k` regularity of the
joint Hamiltonian. -/
theorem contDiffAt_positive_root_of_implicit
    (H : ℝ → ℝ → ℝ) (root : ℝ → ℝ) (M : ℝ) (n : ℕ∞ω)
    (hrootContinuous : Continuous root)
    (hrootZero : ∀ N, H N (root N) = 0)
    (hcontDiff : ContDiffAt ℝ n (Function.uncurry H) (M, root M))
    (hn : n ≠ 0)
    (hinvertible :
      (fderiv ℝ (Function.uncurry H) (M, root M) ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible) :
    ContDiffAt ℝ n root M := by
  let implicitRoot : ℝ → ℝ := hcontDiff.implicitFunction hn hinvertible
  have himplicitContDiff : ContDiffAt ℝ n implicitRoot M := by
    exact hcontDiff.contDiffAt_implicitFunction hn hinvertible
  have hpair : Tendsto (fun N : ℝ ↦ (N, root N)) (nhds M)
      (nhds (M, root M)) :=
    tendsto_id.prodMk_nhds hrootContinuous.continuousAt
  have hiff := hpair.eventually
    (hcontDiff.eventually_apply_eq_iff_implicitFunction hn hinvertible)
  have heq : root =ᶠ[nhds M] implicitRoot := by
    filter_upwards [hiff] with N hN
    have hvalue : Function.uncurry H (N, root N) =
        Function.uncurry H (M, root M) := by
      simp only [Function.uncurry_apply_pair, hrootZero]
    exact (hN.mp hvalue).symm
  exact himplicitContDiff.congr_of_eventuallyEq heq

/-- Full abstract envelope-root package.  The hypotheses are the precise Lean
counterpart of the manuscript's regular scalar-uphill assumptions.  It
constructs the unique positive root, proves its continuity and positive
velocity, and supplies the `C^k` upgrade whenever the joint equation is
`C^k` and its momentum derivative is invertible at the roots. -/
theorem unique_envelope_zero_root
    (H derivative : ℝ → ℝ → ℝ) (derivativeAtZero : ℝ → ℝ)
    (hHContinuous : Continuous (Function.uncurry H))
    (hstrict : ∀ M, StrictConvexOn ℝ (Set.Ici 0) (H M))
    (hzero : ∀ M, H M 0 = 0)
    (hderivativeZero : ∀ M, HasDerivAt (H M) (derivativeAtZero M) 0)
    (hderivativeZeroNeg : ∀ M, derivativeAtZero M < 0)
    (hcoercive : ∀ M, Tendsto (H M) atTop atTop)
    (hderivative : ∀ M x, 0 < x → HasDerivAt (H M) (derivative M x) x) :
    ∃ root : ℝ → ℝ,
      Continuous root ∧
      (∀ M, 0 < root M ∧ H M (root M) = 0 ∧
        0 < derivative M (root M) ∧
        ∀ other, 0 < other → H M other = 0 → other = root M) ∧
      (∀ (n : ℕ∞ω), n ≠ 0 →
        (∀ M, ContDiffAt ℝ n (Function.uncurry H) (M, root M)) →
        (∀ M,
          (fderiv ℝ (Function.uncurry H) (M, root M) ∘L
            ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible) →
        ContDiff ℝ n root) := by
  have hsectionContinuous : ∀ M, Continuous (H M) := by
    intro M
    simpa [Function.uncurry] using
      hHContinuous.comp (continuous_const.prodMk continuous_id)
  have hexists : ∀ M, ∃! root : ℝ, 0 < root ∧ H M root = 0 := by
    intro M
    exact existsUnique_positive_zero_of_strictConvex_coercive
      (H M) (hsectionContinuous M) (hstrict M) (hzero M)
      (exists_positive_point_strictly_negative_of_deriv_zero_neg
        (H M) (derivativeAtZero M) (hzero M) (hderivativeZero M)
        (hderivativeZeroNeg M)) (hcoercive M)
  let root : ℝ → ℝ := fun M ↦ Classical.choose (hexists M)
  have hrootBase : ∀ M, 0 < root M ∧ H M (root M) = 0 := by
    intro M
    exact (Classical.choose_spec (hexists M)).1
  have hrootUnique : ∀ M other,
      0 < other → H M other = 0 → other = root M := by
    intro M other hotherPos hotherZero
    exact (Classical.choose_spec (hexists M)).2 other
      ⟨hotherPos, hotherZero⟩
  have hrootDerivativePos : ∀ M, 0 < derivative M (root M) := by
    intro M
    obtain ⟨candidate, hcandidate, _⟩ :=
      existsUnique_positive_zero_with_positive_derivative
        (H M) (derivative M) (derivativeAtZero M)
        (hsectionContinuous M) (hstrict M) (hzero M)
        (hderivativeZero M) (hderivativeZeroNeg M) (hcoercive M)
        (hderivative M)
    have hcandidateEq : candidate = root M :=
      hrootUnique M candidate hcandidate.1 hcandidate.2.1
    simpa [← hcandidateEq] using hcandidate.2.2
  have hroot : ∀ M,
      0 < root M ∧ H M (root M) = 0 ∧ 0 < derivative M (root M) := by
    intro M
    exact ⟨(hrootBase M).1, (hrootBase M).2, hrootDerivativePos M⟩
  have hrootContinuous : Continuous root :=
    continuous_positive_root_of_jointlyContinuous_strictConvex
      H root (fun M ↦ derivative M (root M)) hHContinuous hstrict hzero
      (fun M ↦ (hroot M).1) (fun M ↦ (hroot M).2.1)
      (fun M ↦ hderivative M (root M) (hroot M).1)
      (fun M ↦ (hroot M).2.2)
  refine ⟨root, hrootContinuous, ?_, ?_⟩
  · intro M
    exact ⟨(hroot M).1, (hroot M).2.1, (hroot M).2.2,
      hrootUnique M⟩
  · intro n hn hcontDiff hinvertible
    rw [contDiff_iff_contDiffAt]
    intro M
    exact contDiffAt_positive_root_of_implicit H root M n hrootContinuous
      (fun N ↦ (hroot N).2.1) (hcontDiff M) hn (hinvertible M)

/-! ## Compact-parameter form of the envelope root theorem -/

/-- One-sided endpoint derivative version of the negative-interior-point
lemma. -/
theorem exists_positive_point_strictly_negative_of_derivWithin_zero_neg
    (f : ℝ → ℝ) (derivative : ℝ)
    (hzero : f 0 = 0)
    (hderivative : HasDerivWithinAt f derivative (Set.Ici 0) 0)
    (hderivativeNeg : derivative < 0) :
    ∃ x, 0 < x ∧ f x < 0 := by
  have hfreq : ∃ᶠ x in 𝓝[>] (0 : ℝ), slope f 0 x < 0 :=
    hderivative.liminf_right_slope_le hderivativeNeg
  obtain ⟨x, hslope, hx⟩ :=
    (hfreq.and_eventually (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] 0,
      x ∈ Set.Ioi 0)).exists
  refine ⟨x, hx, ?_⟩
  rw [slope_def_field, hzero, sub_zero, sub_zero] at hslope
  rcases (div_neg_iff.mp hslope) with hwrong | hright
  · exact (not_lt_of_ge hx.le hwrong.2).elim
  · exact hright.1

/-- The positive convex root argument needs continuity only on the
nonnegative momentum half-line. -/
theorem existsUnique_positive_zero_of_strictConvex_coercive_on_Ici
    (f : ℝ → ℝ)
    (hcontinuous : ContinuousOn f (Set.Ici 0))
    (hstrict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hzero : f 0 = 0)
    (hnegative : ∃ x, 0 < x ∧ f x < 0)
    (hcoercive : Tendsto f atTop atTop) :
    ∃! root : ℝ, 0 < root ∧ f root = 0 := by
  obtain ⟨x, hxPos, hfxNeg⟩ := hnegative
  have heventually := tendsto_atTop.1 hcoercive (0 : ℝ)
  have hlarge : ∀ᶠ y in atTop, x < y := eventually_gt_atTop x
  obtain ⟨y, hfyNonneg, hxy⟩ := (heventually.and hlarge).exists
  have hxyLe : x ≤ y := hxy.le
  have hzeroBetween : (0 : ℝ) ∈ Set.Icc (f x) (f y) :=
    ⟨hfxNeg.le, hfyNonneg⟩
  have hIcc : Set.Icc x y ⊆ Set.Ici (0 : ℝ) := by
    intro z hz
    exact hxPos.le.trans hz.1
  obtain ⟨root, hrootMem, hrootZero⟩ :=
    intermediate_value_Icc hxyLe (hcontinuous.mono hIcc) hzeroBetween
  have hrootPos : 0 < root := hxPos.trans_le hrootMem.1
  refine ⟨root, ⟨hrootPos, hrootZero⟩, ?_⟩
  intro other hother
  by_contra hne
  rcases lt_or_gt_of_ne hne with hotherRoot | hrootOther
  · have hinside : other ∈ openSegment ℝ 0 root := by
      rw [openSegment_eq_Ioo hrootPos]
      exact ⟨hother.1, hotherRoot⟩
    have hlt := hstrict.lt_on_openSegment (by simp) hrootPos.le
      (ne_of_lt hrootPos) hinside
    rw [hzero, hrootZero, max_self] at hlt
    exact (hother.2 ▸ hlt).false
  · have hinside : root ∈ openSegment ℝ 0 other := by
      rw [openSegment_eq_Ioo hother.1]
      exact ⟨hrootPos, hrootOther⟩
    have hlt := hstrict.lt_on_openSegment (by simp) hother.1.le
      (ne_of_lt hother.1) hinside
    rw [hzero, hother.2, max_self] at hlt
    exact (hrootZero ▸ hlt).false

/-- Continuous clipping onto a nonempty closed interval. -/
noncomputable def clipIcc (A S x : ℝ) : ℝ := max A (min S x)

theorem clipIcc_mem (A S x : ℝ) (hAS : A ≤ S) : clipIcc A S x ∈ Set.Icc A S := by
  constructor
  · exact le_max_left _ _
  · unfold clipIcc
    exact max_le hAS (min_le_left _ _)

theorem clipIcc_eq (A S x : ℝ) (hx : x ∈ Set.Icc A S) : clipIcc A S x = x := by
  unfold clipIcc
  rw [min_eq_right hx.2, max_eq_right hx.1]

theorem continuous_clipIcc (A S : ℝ) : Continuous (clipIcc A S) := by
  unfold clipIcc
  fun_prop

/-- Exact compact-interval version of the manuscript's unique positive
zero-energy momentum lemma.  Joint continuity is required only on the
parameter interval (and all nonnegative momenta); the proof clips the
parameter outside that interval and then invokes the global convex-root
construction.  The final clause is the relative `C^k` implicit-function
statement, including interval endpoints. -/
theorem unique_envelope_zero_root_on_Icc_of_ambient_continuity
    (H derivative : ℝ → ℝ → ℝ) (derivativeAtZero : ℝ → ℝ) (A S : ℝ)
    (hAS : A ≤ S)
    (hHContinuous : ContinuousOn (Function.uncurry H)
      (Set.Icc A S ×ˢ Set.univ))
    (hstrict : ∀ M ∈ Set.Icc A S, StrictConvexOn ℝ (Set.Ici 0) (H M))
    (hzero : ∀ M ∈ Set.Icc A S, H M 0 = 0)
    (hderivativeZero : ∀ M ∈ Set.Icc A S,
      HasDerivAt (H M) (derivativeAtZero M) 0)
    (hderivativeZeroNeg : ∀ M ∈ Set.Icc A S, derivativeAtZero M < 0)
    (hcoercive : ∀ M ∈ Set.Icc A S, Tendsto (H M) atTop atTop)
    (hderivative : ∀ M ∈ Set.Icc A S, ∀ x, 0 < x →
      HasDerivAt (H M) (derivative M x) x) :
    ∃ root : ℝ → ℝ,
      Continuous root ∧
      (∀ M ∈ Set.Icc A S,
        0 < root M ∧ H M (root M) = 0 ∧
          0 < derivative M (root M) ∧
          ∀ other, 0 < other → H M other = 0 → other = root M) ∧
      (∀ (n : ℕ∞ω), n ≠ 0 →
        (∀ M ∈ Set.Icc A S,
          ContDiffAt ℝ n (Function.uncurry H) (M, root M)) →
        (∀ M ∈ Set.Icc A S,
          (fderiv ℝ (Function.uncurry H) (M, root M) ∘L
            ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible) →
        ContDiffOn ℝ n root (Set.Icc A S)) := by
  let Hc : ℝ → ℝ → ℝ := fun M θ ↦ H (clipIcc A S M) θ
  let Dc : ℝ → ℝ → ℝ := fun M θ ↦ derivative (clipIcc A S M) θ
  let D0c : ℝ → ℝ := fun M ↦ derivativeAtZero (clipIcc A S M)
  have hmap : ∀ z : ℝ × ℝ,
      (clipIcc A S z.1, z.2) ∈ Set.Icc A S ×ˢ Set.univ := by
    intro z
    exact ⟨clipIcc_mem A S z.1 hAS, Set.mem_univ _⟩
  have hHcContinuous : Continuous (Function.uncurry Hc) := by
    have hpair : Continuous (fun z : ℝ × ℝ ↦ (clipIcc A S z.1, z.2)) :=
      ((continuous_clipIcc A S).comp continuous_fst).prodMk continuous_snd
    simpa [Hc, Function.uncurry] using
      hHContinuous.comp_continuous hpair hmap
  have hcMem (M : ℝ) : clipIcc A S M ∈ Set.Icc A S :=
    clipIcc_mem A S M hAS
  obtain ⟨root, hrootContinuous, hroot, _⟩ := unique_envelope_zero_root
    Hc Dc D0c hHcContinuous
    (fun M ↦ hstrict _ (hcMem M))
    (fun M ↦ hzero _ (hcMem M))
    (fun M ↦ hderivativeZero _ (hcMem M))
    (fun M ↦ hderivativeZeroNeg _ (hcMem M))
    (fun M ↦ hcoercive _ (hcMem M))
    (fun M x hx ↦ hderivative _ (hcMem M) x hx)
  refine ⟨root, hrootContinuous, ?_, ?_⟩
  · intro M hM
    have hclip : clipIcc A S M = M := clipIcc_eq A S M hM
    simpa [Hc, Dc, hclip] using hroot M
  · intro n hn hcontDiff hinvertible M hM
    let implicitRoot : ℝ → ℝ :=
      (hcontDiff M hM).implicitFunction hn (hinvertible M hM)
    have himplicit : ContDiffAt ℝ n implicitRoot M :=
      (hcontDiff M hM).contDiffAt_implicitFunction hn (hinvertible M hM)
    have hpair : Tendsto (fun N : ℝ ↦ (N, root N)) (𝓝[Set.Icc A S] M)
        (𝓝 (M, root M)) :=
      (continuousWithinAt_id.prodMk_nhds
        hrootContinuous.continuousAt.continuousWithinAt)
    have hiff := hpair.eventually
      ((hcontDiff M hM).eventually_apply_eq_iff_implicitFunction
        hn (hinvertible M hM))
    have heq : root =ᶠ[𝓝[Set.Icc A S] M] implicitRoot := by
      filter_upwards [hiff, self_mem_nhdsWithin] with N hN hNI
      have hrootN := hroot N
      have hclip : clipIcc A S N = N := clipIcc_eq A S N hNI
      have hNzero : H N (root N) = 0 := by
        simpa only [Hc, hclip] using hrootN.2.1
      have hMzero : H M (root M) = 0 := by
        have hMroot := hroot M
        simpa only [Hc, clipIcc_eq A S M hM] using hMroot.2.1
      have hvalue : Function.uncurry H (N, root N) =
          Function.uncurry H (M, root M) := by
        simp only [Function.uncurry_apply_pair]
        rw [hNzero, hMzero]
      exact (hN.mp hvalue).symm
    exact himplicit.contDiffWithinAt.congr_of_eventuallyEq heq
      (heq.self_of_nhdsWithin hM)

/-- Manuscript-faithful compact-interval root theorem.  The Hamiltonian is
required to be jointly continuous only on `I × [0,∞)`, and its derivative at
the boundary momentum zero is one-sided. -/
theorem unique_envelope_zero_root_on_Icc
    (H derivative : ℝ → ℝ → ℝ) (derivativeAtZero : ℝ → ℝ) (A S : ℝ)
    (_hAS : A ≤ S)
    (hHContinuous : ContinuousOn (Function.uncurry H)
      (Set.Icc A S ×ˢ Set.Ici (0 : ℝ)))
    (hstrict : ∀ M ∈ Set.Icc A S, StrictConvexOn ℝ (Set.Ici 0) (H M))
    (hzero : ∀ M ∈ Set.Icc A S, H M 0 = 0)
    (hderivativeZero : ∀ M ∈ Set.Icc A S,
      HasDerivWithinAt (H M) (derivativeAtZero M) (Set.Ici 0) 0)
    (hderivativeZeroNeg : ∀ M ∈ Set.Icc A S, derivativeAtZero M < 0)
    (hcoercive : ∀ M ∈ Set.Icc A S, Tendsto (H M) atTop atTop)
    (hderivative : ∀ M ∈ Set.Icc A S, ∀ x, 0 < x →
      HasDerivAt (H M) (derivative M x) x) :
    ∃ root : ℝ → ℝ,
      ContinuousOn root (Set.Icc A S) ∧
      (∀ M ∈ Set.Icc A S,
        0 < root M ∧ H M (root M) = 0 ∧
          0 < derivative M (root M) ∧
          ∀ other, 0 < other → H M other = 0 → other = root M) ∧
      (∀ (n : ℕ∞ω), n ≠ 0 →
        (∀ M ∈ Set.Icc A S,
          ContDiffAt ℝ n (Function.uncurry H) (M, root M)) →
        (∀ M ∈ Set.Icc A S,
          (fderiv ℝ (Function.uncurry H) (M, root M) ∘L
            ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible) →
        ContDiffOn ℝ n root (Set.Icc A S)) := by
  have hsection : ∀ M ∈ Set.Icc A S, ContinuousOn (H M) (Set.Ici 0) := by
    intro M hM
    have hpair : ContinuousOn (fun θ : ℝ ↦ (M, θ)) (Set.Ici 0) :=
      continuousOn_const.prodMk continuousOn_id
    simpa [Function.uncurry] using hHContinuous.comp' hpair
      (fun θ hθ ↦ ⟨hM, hθ⟩)
  have hexists : ∀ M ∈ Set.Icc A S,
      ∃! root : ℝ, 0 < root ∧ H M root = 0 := by
    intro M hM
    exact existsUnique_positive_zero_of_strictConvex_coercive_on_Ici
      (H M) (hsection M hM) (hstrict M hM) (hzero M hM)
      (exists_positive_point_strictly_negative_of_derivWithin_zero_neg
        (H M) (derivativeAtZero M) (hzero M hM)
        (hderivativeZero M hM) (hderivativeZeroNeg M hM))
      (hcoercive M hM)
  let root : ℝ → ℝ := fun M ↦
    if hM : M ∈ Set.Icc A S then Classical.choose (hexists M hM) else 1
  have hrootBase : ∀ M ∈ Set.Icc A S, 0 < root M ∧ H M (root M) = 0 := by
    intro M hM
    simp only [root, dif_pos hM]
    exact (Classical.choose_spec (hexists M hM)).1
  have hrootUnique : ∀ M ∈ Set.Icc A S, ∀ other,
      0 < other → H M other = 0 → other = root M := by
    intro M hM other hotherPos hotherZero
    simp only [root, dif_pos hM]
    exact (Classical.choose_spec (hexists M hM)).2 other
      ⟨hotherPos, hotherZero⟩
  have hrootDerivativePos : ∀ M ∈ Set.Icc A S,
      0 < derivative M (root M) := by
    intro M hM
    obtain ⟨x, hxPos, hfxNeg⟩ :=
      exists_positive_point_strictly_negative_of_derivWithin_zero_neg
        (H M) (derivativeAtZero M) (hzero M hM)
        (hderivativeZero M hM) (hderivativeZeroNeg M hM)
    have hxRoot : x < root M := by
      by_contra hnot
      have hrootLe : root M ≤ x := le_of_not_gt hnot
      rcases hrootLe.eq_or_lt with heq | hlt
      · rw [← heq, (hrootBase M hM).2] at hfxNeg
        exact (lt_irrefl 0 hfxNeg).elim
      · have hinside : root M ∈ openSegment ℝ 0 x := by
          rw [openSegment_eq_Ioo hxPos]
          exact ⟨(hrootBase M hM).1, hlt⟩
        have hltValue := (hstrict M hM).lt_on_openSegment (by simp)
          hxPos.le (ne_of_lt hxPos) hinside
        rw [hzero M hM, max_eq_left hfxNeg.le] at hltValue
        linarith [(hrootBase M hM).2]
    exact positive_derivative_at_positive_zero_of_strictConvex
      (H M) (root M) (derivative M (root M)) (hstrict M hM)
      (hrootBase M hM).1 (hrootBase M hM).2
      ⟨x, hxPos, hxRoot, hfxNeg⟩
      (hderivative M hM (root M) (hrootBase M hM).1)
  have hrootContinuous : ContinuousOn root (Set.Icc A S) := by
    intro M hM
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    let e : ℝ := min (ε / 2) (root M / 2)
    have hePos : 0 < e :=
      lt_min (half_pos hε) (half_pos (hrootBase M hM).1)
    have heLtEps : e < ε :=
      (min_le_left _ _).trans_lt (half_lt_self hε)
    have hlowerPos : 0 < root M - e := by
      have heLe : e ≤ root M / 2 := min_le_right _ _
      linarith [(hrootBase M hM).1]
    have hlowerNeg : H M (root M - e) < 0 :=
      strictConvex_negative_between_positive_zeros
        (H M) (root M) (root M - e) (hstrict M hM) (hzero M hM)
        (hrootBase M hM).1 (hrootBase M hM).2 hlowerPos (by linarith)
    have hupperPos : 0 < H M (root M + e) :=
      strictConvex_positive_after_positive_zero
        (H M) (root M) (root M + e) (derivative M (root M))
        (hstrict M hM) (hrootBase M hM).1 (hrootBase M hM).2
        (by linarith) (hderivative M hM (root M) (hrootBase M hM).1)
        (hrootDerivativePos M hM)
    have hlowerContinuous : ContinuousOn (fun N ↦ H N (root M - e))
        (Set.Icc A S) := by
      have hpair : ContinuousOn (fun N : ℝ ↦ (N, root M - e))
          (Set.Icc A S) := continuousOn_id.prodMk continuousOn_const
      exact hHContinuous.comp' hpair (fun N hN ↦ ⟨hN, hlowerPos.le⟩)
    have hupperContinuous : ContinuousOn (fun N ↦ H N (root M + e))
        (Set.Icc A S) := by
      have hpair : ContinuousOn (fun N : ℝ ↦ (N, root M + e))
          (Set.Icc A S) := continuousOn_id.prodMk continuousOn_const
      exact hHContinuous.comp' hpair
        (fun N hN ↦ ⟨hN, (hlowerPos.trans (by linarith : root M - e < root M + e)).le⟩)
    have hlowerEventually : ∀ᶠ N in 𝓝[Set.Icc A S] M,
        H N (root M - e) < 0 :=
      (hlowerContinuous M hM).eventually_lt continuousWithinAt_const hlowerNeg
    have hupperEventually : ∀ᶠ N in 𝓝[Set.Icc A S] M,
        0 < H N (root M + e) :=
      continuousWithinAt_const.eventually_lt (hupperContinuous M hM) hupperPos
    filter_upwards [hlowerEventually, hupperEventually, self_mem_nhdsWithin]
      with N hlowerN hupperN hN
    have hlowerRoot : root M - e < root N := by
      by_contra hnot
      have hle : root N ≤ root M - e := le_of_not_gt hnot
      rcases hle.eq_or_lt with heq | hlt
      · rw [← heq, (hrootBase N hN).2] at hlowerN
        exact (lt_irrefl 0 hlowerN).elim
      · have hpositive := strictConvex_positive_after_positive_zero
          (H N) (root N) (root M - e) (derivative N (root N))
          (hstrict N hN) (hrootBase N hN).1 (hrootBase N hN).2 hlt
          (hderivative N hN (root N) (hrootBase N hN).1)
          (hrootDerivativePos N hN)
        linarith
    have hrootUpper : root N < root M + e := by
      by_contra hnot
      have hle : root M + e ≤ root N := le_of_not_gt hnot
      rcases hle.eq_or_lt with heq | hlt
      · rw [heq, (hrootBase N hN).2] at hupperN
        exact (lt_irrefl 0 hupperN).elim
      · have hnegative := strictConvex_negative_between_positive_zeros
          (H N) (root N) (root M + e) (hstrict N hN) (hzero N hN)
          (hrootBase N hN).1 (hrootBase N hN).2
          ((hrootBase M hM).1.trans (by linarith)) hlt
        linarith
    rw [Real.dist_eq]
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans heLtEps
  refine ⟨root, hrootContinuous, ?_, ?_⟩
  · intro M hM
    exact ⟨(hrootBase M hM).1, (hrootBase M hM).2,
      hrootDerivativePos M hM, hrootUnique M hM⟩
  · intro n hn hcontDiff hinvertible M hM
    let implicitRoot : ℝ → ℝ :=
      (hcontDiff M hM).implicitFunction hn (hinvertible M hM)
    have himplicit : ContDiffAt ℝ n implicitRoot M :=
      (hcontDiff M hM).contDiffAt_implicitFunction hn (hinvertible M hM)
    have hpair : Tendsto (fun N : ℝ ↦ (N, root N)) (𝓝[Set.Icc A S] M)
        (𝓝 (M, root M)) :=
      continuousWithinAt_id.prodMk_nhds (hrootContinuous M hM)
    have hiff := hpair.eventually
      ((hcontDiff M hM).eventually_apply_eq_iff_implicitFunction
        hn (hinvertible M hM))
    have heq : root =ᶠ[𝓝[Set.Icc A S] M] implicitRoot := by
      filter_upwards [hiff, self_mem_nhdsWithin] with N hN hNI
      have hvalue : Function.uncurry H (N, root N) =
          Function.uncurry H (M, root M) := by
        simp only [Function.uncurry_apply_pair]
        rw [(hrootBase N hNI).2, (hrootBase M hM).2]
      exact (hN.mp hvalue).symm
    exact himplicit.contDiffWithinAt.congr_of_eventuallyEq heq
      (heq.self_of_nhdsWithin hM)

end HamiltonJacobi
end Renewal
