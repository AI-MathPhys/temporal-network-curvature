import Mathlib

/-!
# Batch-birth moment equations for graphical causal cones

The backward causal cone is dominated in the manuscript by a batch-birth
process which, at rate `a z`, increases by `q`.  This file verifies the exact
solutions of the first two moment equations and the displayed exponential
bounds.  Constructing the stochastic domination itself remains a separate
graphical-process step.
-/

namespace Renewal.CausalConeMoments

noncomputable section

/-- Exact first moment solving `m₁' = γ m₁`, `m₁(0)=s`. -/
def firstMoment (s γ t : ℝ) : ℝ :=
  s * Real.exp (γ * t)

/-- Exact second moment for a batch size `q` when `γ = a q`. -/
def secondMoment (s q γ t : ℝ) : ℝ :=
  Real.exp (2 * γ * t) *
    (s ^ 2 + q * s * (1 - Real.exp (-(γ * t))))

theorem firstMoment_zero (s γ : ℝ) :
    firstMoment s γ 0 = s := by
  simp [firstMoment]

theorem secondMoment_zero (s q γ : ℝ) :
    secondMoment s q γ 0 = s ^ 2 := by
  simp [secondMoment]

theorem firstMoment_hasDerivAt (s γ t : ℝ) :
    HasDerivAt (firstMoment s γ)
      (γ * firstMoment s γ t) t := by
  have hinner : HasDerivAt (fun x : ℝ => γ * x) γ t := by
    simpa using (hasDerivAt_const_mul (x := t) γ)
  have hexp :
      HasDerivAt (fun x : ℝ => Real.exp (γ * x))
        (Real.exp (γ * t) * γ) t :=
    (Real.hasDerivAt_exp (γ * t)).comp t hinner
  have hproduct :=
    (hasDerivAt_const t s).mul hexp
  convert hproduct using 1
  unfold firstMoment
  ring

theorem secondMoment_hasDerivAt (s q γ t : ℝ) :
    HasDerivAt (secondMoment s q γ)
      (2 * γ * secondMoment s q γ t +
        γ * q * firstMoment s γ t) t := by
  have houterInner :
      HasDerivAt (fun x : ℝ => 2 * γ * x) (2 * γ) t := by
    simpa using (hasDerivAt_const_mul (x := t) (2 * γ))
  have houter :
      HasDerivAt (fun x : ℝ => Real.exp (2 * γ * x))
        (Real.exp (2 * γ * t) * (2 * γ)) t :=
    (Real.hasDerivAt_exp (2 * γ * t)).comp t houterInner
  have hnegativeInner :
      HasDerivAt (fun x : ℝ => -(γ * x)) (-γ) t := by
    simpa using (hasDerivAt_const_mul (x := t) γ).neg
  have hnegativeExp :
      HasDerivAt (fun x : ℝ => Real.exp (-(γ * x)))
        (Real.exp (-(γ * t)) * (-γ)) t :=
    by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-(γ * t))).comp t hnegativeInner
  have honeMinus :
      HasDerivAt (fun x : ℝ => 1 - Real.exp (-(γ * x)))
        (γ * Real.exp (-(γ * t))) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hnegativeExp using 1
    ring
  have hbracket :
      HasDerivAt
        (fun x : ℝ =>
          s ^ 2 + q * s * (1 - Real.exp (-(γ * x))))
        (q * s * (γ * Real.exp (-(γ * t)))) t := by
    convert (hasDerivAt_const t (s ^ 2)).add
      ((hasDerivAt_const t (q * s)).mul honeMinus) using 1
    ring
  have hproduct := houter.mul hbracket
  convert hproduct using 1
  · unfold secondMoment firstMoment
    have hexpProduct :
        Real.exp (2 * γ * t) * Real.exp (-(γ * t)) =
          Real.exp (γ * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination -γ * q * s * hexpProduct

/-- The displayed causal-cone first-moment bound. -/
theorem firstMoment_nonneg_and_bound
    (s γ t : ℝ) (hs : 0 ≤ s) :
    0 ≤ firstMoment s γ t ∧
      firstMoment s γ t ≤ s * Real.exp (γ * t) := by
  exact ⟨mul_nonneg hs (Real.exp_pos _).le, le_rfl⟩

/-- The displayed causal-cone second-moment estimate
`E Z_t² ≤ (s²+q s) exp(2γt)`. -/
theorem secondMoment_le
    (s q γ t : ℝ) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    secondMoment s q γ t ≤
      (s ^ 2 + q * s) * Real.exp (2 * γ * t) := by
  have hexpLe : Real.exp (-(γ * t)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg hγ ht)
  have hbracket :
      s ^ 2 + q * s * (1 - Real.exp (-(γ * t))) ≤
        s ^ 2 + q * s := by
    have hqs : 0 ≤ q * s := mul_nonneg hq hs
    nlinarith [Real.exp_pos (-(γ * t))]
  unfold secondMoment
  rw [mul_comm (Real.exp (2 * γ * t))]
  exact mul_le_mul_of_nonneg_right hbracket (Real.exp_pos _).le

theorem secondMoment_nonneg
    (s q γ t : ℝ) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    0 ≤ secondMoment s q γ t := by
  have hexpLe : Real.exp (-(γ * t)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg hγ ht)
  unfold secondMoment
  positivity

/-- Manuscript parameterization `q=m-1`, `a=κ b_*`,
`γ=q a`, `s=d q`. -/
theorem manuscript_cone_moment_package
    (d m κ bStar t : ℝ)
    (hd : 0 ≤ d) (hm : 1 ≤ m) (hκ : 0 ≤ κ)
    (hbStar : 0 ≤ bStar) (ht : 0 ≤ t) :
    let q := m - 1
    let a := κ * bStar
    let γ := q * a
    let s := d * q
    0 ≤ firstMoment s γ t ∧
      firstMoment s γ t = s * Real.exp (γ * t) ∧
      0 ≤ secondMoment s q γ t ∧
      secondMoment s q γ t ≤
        (s ^ 2 + q * s) * Real.exp (2 * γ * t) := by
  dsimp
  have hq : 0 ≤ m - 1 := sub_nonneg.mpr hm
  have ha : 0 ≤ κ * bStar := mul_nonneg hκ hbStar
  have hγ : 0 ≤ (m - 1) * (κ * bStar) := mul_nonneg hq ha
  have hs : 0 ≤ d * (m - 1) := mul_nonneg hd hq
  exact ⟨(firstMoment_nonneg_and_bound _ _ _ hs).1, rfl,
    secondMoment_nonneg _ _ _ _ hs hq hγ ht,
    secondMoment_le _ _ _ _ hs hq hγ ht⟩

end

end Renewal.CausalConeMoments
