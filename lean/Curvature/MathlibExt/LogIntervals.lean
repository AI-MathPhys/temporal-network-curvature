import Mathlib

/-! # Log contrasts and minimax estimates from interval bounds -/
namespace Curvature

/-- Both reaches include the initial source. The upper endpoint uses Y's upper
reach and X's *lower* reach. -/
theorem log_contrast_bounds {lx x hx ly y hy : ℝ}
    (px : 0 < lx) (py : 0 < ly) (ax : lx ≤ x) (bx : x ≤ hx)
    (ay : ly ≤ y) (by' : y ≤ hy) :
    Real.log (ly / hx) ≤ Real.log (y / x) ∧
    Real.log (y / x) ≤ Real.log (hy / lx) := by
  have x0 := px.trans_le ax
  have y0 := py.trans_le ay
  have hx0 := x0.trans_le bx
  have hy0 := y0.trans_le by'
  rw [Real.log_div py.ne' hx0.ne', Real.log_div y0.ne' x0.ne', Real.log_div hy0.ne' px.ne']
  exact ⟨sub_le_sub (Real.log_le_log py ay) (Real.log_le_log x0 bx),
    sub_le_sub (Real.log_le_log y0 by') (Real.log_le_log px ax)⟩

theorem log_contrast_midpoint {lx hx ly hy : ℝ}
    (px : 0 < lx) (py : 0 < ly) (qx : 0 < hx) (qy : 0 < hy) :
    (Real.log (ly / hx) + Real.log (hy / lx)) / 2 =
    Real.log (Real.sqrt (ly * hy) / Real.sqrt (lx * hx)) := by
  rw [Real.log_div py.ne' qx.ne', Real.log_div qy.ne' px.ne',
    Real.log_div (Real.sqrt_pos.2 (mul_pos py qy)).ne' (Real.sqrt_pos.2 (mul_pos px qx)).ne',
    Real.log_sqrt (mul_pos py qy).le, Real.log_sqrt (mul_pos px qx).le,
    Real.log_mul py.ne' qy.ne', Real.log_mul px.ne' qx.ne']
  ring

/-- For any proposed centre, the endpoint loss is attained and bounds every
interior loss. The half-width is optimal and only the midpoint attains it. -/
theorem interval_minimax {l u : ℝ} (h : l ≤ u) (b : ℝ) :
    IsGreatest {r : ℝ | ∃ x ∈ Set.Icc l u, |b - x| = r} (max |b-l| |b-u|) ∧
    (u-l)/2 ≤ max |b-l| |b-u| ∧
    (max |b-l| |b-u| = (u-l)/2 ↔ b = (l+u)/2) := by
  have h₁ : b-l ≤ max |b-l| |b-u| := (le_abs_self _).trans (le_max_left _ _)
  have h₂ : -(b-u) ≤ max |b-l| |b-u| := (neg_le_abs _).trans (le_max_right _ _)
  refine ⟨⟨?_, ?_⟩, by linarith, ?_⟩
  · rcases le_total |b-l| |b-u| with h'|h'
    · exact ⟨u, ⟨h, le_rfl⟩, (max_eq_right h').symm⟩
    · exact ⟨l, ⟨le_rfl, h⟩, (max_eq_left h').symm⟩
  · rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · constructor
    · intro he
      linarith
    · intro he
      exact le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩)) (by linarith)

theorem two_hop_log_residual {lx ly ux uy delta : ℝ} (px : 0 < lx)
    (py : 0 < ly) (qx : 0 ≤ ux) (qy : 0 ≤ uy)
    (lo : Real.log (ly / (lx+ux)) ≤ delta) (hi : delta ≤ Real.log ((ly+uy) / lx)) :
    -Real.log (1 + ux/lx) ≤ delta - Real.log (ly/lx) ∧
    delta - Real.log (ly/lx) ≤ Real.log (1 + uy/ly) := by
  have hx := add_pos_of_pos_of_nonneg px qx
  have hy := add_pos_of_pos_of_nonneg py qy
  rw [Real.log_div py.ne' hx.ne'] at lo
  rw [Real.log_div hy.ne' px.ne'] at hi
  rw [show 1+ux/lx = (lx+ux)/lx by rw [add_div, div_self px.ne'],
      show 1+uy/ly = (ly+uy)/ly by rw [add_div, div_self py.ne'],
      Real.log_div hx.ne' px.ne', Real.log_div hy.ne' py.ne', Real.log_div py.ne' px.ne']
  constructor <;> linarith

end Curvature
