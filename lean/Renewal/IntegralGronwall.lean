import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# An integral form of exponential decay

This file records the absolutely-continuous Grönwall argument needed for
physical-time coupling estimates.  Unlike the usual right-derivative form,
the theorem starts from the integral equation delivered directly by Dynkin's
formula.
-/

open Set MeasureTheory

namespace Renewal

noncomputable section

/-- If `W(t) = W₀ + ∫₀ᵗ G(s) ds` and `G(t) ≤ -Δ W(t)`, then `W`
decays at rate `Δ`.  No continuity of `G` is required. -/
theorem exponential_decay_of_intervalIntegral
    (G : ℝ → ℝ) (W₀ Δ T : ℝ)
    (hG : IntervalIntegrable G volume 0 T)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T,
      G t ≤ -Δ * (W₀ + ∫ s in (0 : ℝ)..t, G s)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      W₀ + ∫ s in (0 : ℝ)..t, G s ≤ Real.exp (-Δ * t) * W₀ := by
  intro t ht
  have hGt : IntervalIntegrable G volume 0 t := by
    exact hG.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht))
  let W : ℝ → ℝ := fun x => W₀ + ∫ s in (0 : ℝ)..x, G s
  let E : ℝ → ℝ := fun x => Real.exp (Δ * x)
  have hWac : AbsolutelyContinuousOnInterval W 0 t := by
    have hconst : AbsolutelyContinuousOnInterval (fun _x : ℝ => W₀) 0 t :=
      (LipschitzWith.const W₀).lipschitzOnWith.absolutelyContinuousOnInterval
    have hint : AbsolutelyContinuousOnInterval
        (fun x => ∫ s in (0 : ℝ)..x, G s) 0 t :=
      hGt.absolutelyContinuousOnInterval_intervalIntegral (by simp)
    simpa [W, Pi.add_apply] using hconst.add hint
  have hEac : AbsolutelyContinuousOnInterval E 0 t := by
    have hdiff : ContDiff ℝ 1 E := by
      dsimp [E]
      exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact hdiff.contDiffOn.absolutelyContinuousOnInterval
  have hEderiv (x : ℝ) : deriv E x = Δ * E x := by
    have h := (Real.hasDerivAt_exp (Δ * x)).comp x
      ((hasDerivAt_id x).const_mul Δ)
    simpa [E, mul_comm] using h.deriv
  have hWderiv : ∀ᵐ x, x ∈ Set.uIcc (0 : ℝ) t → deriv W x = G x := by
    filter_upwards [hGt.ae_hasDerivAt_integral] with x hx hxt
    have hi := hx hxt 0 (by simp)
    have hw : HasDerivAt W (G x) x := by
      simpa [W] using hi.const_add W₀
    exact hw.deriv
  have hparts := hEac.integral_deriv_mul_eq_sub hWac
  have hrearranged :
      (∫ x in (0 : ℝ)..t, E x * (Δ * W x + G x)) =
        E t * W t - E 0 * W 0 := by
    rw [← hparts]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hWderiv] with x hx hxu
    rw [hEderiv, hx (Set.uIoc_subset_uIcc hxu)]
    ring
  have hintegral_nonpos :
      (∫ x in (0 : ℝ)..t, E x * (Δ * W x + G x)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hb := hbound x ⟨hx.1.le, hx.2.trans ht.2⟩
    have hinner : Δ * W x + G x ≤ 0 := by
      dsimp [W]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hinner
  have hproduct : E t * W t ≤ W₀ := by
    rw [hrearranged] at hintegral_nonpos
    simpa [E, W] using hintegral_nonpos
  change W t ≤ Real.exp (-Δ * t) * W₀
  calc
    W t = Real.exp (-Δ * t) * (E t * W t) := by
      dsimp [E]
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    _ ≤ Real.exp (-Δ * t) * W₀ :=
      mul_le_mul_of_nonneg_left hproduct (Real.exp_pos _).le

end

end Renewal
