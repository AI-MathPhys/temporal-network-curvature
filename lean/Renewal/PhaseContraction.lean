import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment

/-!
# Loss of strict contraction at coexisting fixed points

The secant argument is independent of the stochastic construction: two
distinct fixed points force the derivative norm to reach at least one on the
segment joining them.
-/

open Set

namespace Renewal.PhaseContraction

/-- The derivative-norm supremum along the affine segment from `mu0` to
`mu1`. -/
noncomputable def segmentDerivativeNormSup
    {B : Type*} [NormedAddCommGroup B] [NormedSpace Real B]
    (T : B -> B) (mu0 mu1 : B) : Real :=
  sSup ((fun s : Real =>
    ‖fderiv Real T ((1 - s) • mu0 + s • mu1)‖) '' Icc 0 1)

/-- Secant loss-of-contraction criterion from Theorem
`thm:secant-loss-contraction` of the manuscript.

Continuous Frechet differentiability is expressed by differentiability at
every point of the segment and continuity there of the ambient Frechet
derivative. -/
theorem secant_loss_contraction
    {B : Type*} [NormedAddCommGroup B] [NormedSpace Real B]
    (T : B -> B) (mu0 mu1 : B)
    (hDistinct : mu0 ≠ mu1)
    (hFix0 : T mu0 = mu0) (hFix1 : T mu1 = mu1)
    (hDiff : ∀ x ∈ segment Real mu0 mu1, DifferentiableAt Real T x)
    (hCont : ContinuousOn (fun x => fderiv Real T x)
      (segment Real mu0 mu1)) :
    1 <= segmentDerivativeNormSup T mu0 mu1 := by
  let line : Real -> B := fun s => (1 - s) • mu0 + s • mu1
  let g : Real -> Real := fun s => ‖fderiv Real T (line s)‖
  have hLine : Continuous line := by
    dsimp [line]
    fun_prop
  have hLineMaps : MapsTo line (Icc (0 : Real) 1) (segment Real mu0 mu1) := by
    intro s hs
    rw [segment_eq_image]
    exact ⟨s, hs, rfl⟩
  have hGCont : ContinuousOn g (Icc (0 : Real) 1) := by
    exact (hCont.comp hLine.continuousOn hLineMaps).norm
  have hCompact : IsCompact (g '' Icc (0 : Real) 1) :=
    isCompact_Icc.image_of_continuousOn hGCont
  have hBounded : BddAbove (g '' Icc (0 : Real) 1) := hCompact.bddAbove
  let C : Real := sSup (g '' Icc (0 : Real) 1)
  have hDerivativeBound : ∀ x ∈ segment Real mu0 mu1,
      ‖fderiv Real T x‖ <= C := by
    intro x hx
    rw [segment_eq_image] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact le_csSup hBounded ⟨s, hs, rfl⟩
  have hMean : ‖T mu1 - T mu0‖ <= C * ‖mu1 - mu0‖ :=
    (convex_segment mu0 mu1).norm_image_sub_le_of_norm_fderiv_le
      hDiff hDerivativeBound (left_mem_segment Real mu0 mu1)
        (right_mem_segment Real mu0 mu1)
  rw [hFix1, hFix0] at hMean
  have hNormPos : 0 < ‖mu1 - mu0‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero.mpr hDistinct.symm
  have hUnit : (1 : Real) * ‖mu1 - mu0‖ <= C * ‖mu1 - mu0‖ := by
    simpa using hMean
  have hOneLe : 1 <= C := le_of_mul_le_mul_right hUnit hNormPos
  simpa [segmentDerivativeNormSup, C, g, line] using hOneLe

end Renewal.PhaseContraction
