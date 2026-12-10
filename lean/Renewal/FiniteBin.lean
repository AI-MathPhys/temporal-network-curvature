import Mathlib

/-!
# Finite-bin collective algebra

The first results identify the `K = 1` hierarchy member with the two-age
birth--death reduction and construct the explicit stationary profile of a
frozen finite-bin chain.
-/

open scoped BigOperators
open MeasureTheory Finset Filter Topology

namespace Renewal.FiniteBin

noncomputable def kOneContrast (hazardYoung hazardOld : ℝ) : ℝ :=
  (hazardYoung - hazardOld) / hazardOld

noncomputable def kOneRateParameter (k : ℕ) (hazardOld μ ρ : ℝ) : ℝ :=
  hazardOld ^ (k + 1) / (μ * ρ ^ k)

def kOneMeanHazard (hazardYoung hazardOld x : ℝ) : ℝ :=
  hazardYoung * x + hazardOld * (1 - x)

noncomputable def kOneResetRate (k : ℕ) (hazardYoung hazardOld ρ x : ℝ) : ℝ :=
  hazardOld * (kOneMeanHazard hazardYoung hazardOld x / ρ) ^ k

theorem kOne_mean_hazard_factorization (hazardYoung hazardOld x : ℝ)
    (hOld : hazardOld ≠ 0) :
    kOneMeanHazard hazardYoung hazardOld x =
      hazardOld * (1 + kOneContrast hazardYoung hazardOld * x) := by
  unfold kOneMeanHazard kOneContrast
  field_simp [hOld]
  ring

/-- Exact `K = 1` identification.  Writing the manuscript interaction order
as `m = k + 1`, the old-to-young reset rate is precisely
`μ r (1 + a x)^k`; multiplying by the old fraction gives the birth rate of
the two-age collective chain. -/
theorem two_age_is_kOne (k : ℕ) (hazardYoung hazardOld μ ρ x : ℝ)
    (hOld : hazardOld ≠ 0) (hμ : μ ≠ 0) (hρ : ρ ≠ 0) :
    kOneResetRate k hazardYoung hazardOld ρ x =
      μ * kOneRateParameter k hazardOld μ ρ *
        (1 + kOneContrast hazardYoung hazardOld * x) ^ k ∧
    (1 - x) * kOneResetRate k hazardYoung hazardOld ρ x =
      (1 - x) * μ * kOneRateParameter k hazardOld μ ρ *
        (1 + kOneContrast hazardYoung hazardOld * x) ^ k := by
  have hmean := kOne_mean_hazard_factorization hazardYoung hazardOld x hOld
  have hrate : kOneResetRate k hazardYoung hazardOld ρ x =
      μ * kOneRateParameter k hazardOld μ ρ *
        (1 + kOneContrast hazardYoung hazardOld * x) ^ k := by
    rw [kOneResetRate, hmean]
    unfold kOneRateParameter
    rw [div_pow, mul_pow]
    rw [pow_succ']
    field_simp [hμ, hρ]
  exact ⟨hrate, by rw [hrate]; ring⟩

noncomputable def survivalProduct (hazard : ℕ → ℝ) (ν c : ℝ) (j : ℕ) : ℝ :=
  ∏ l ∈ Finset.range j, ν / (ν + c * hazard (l + 1))

/-- The mesh form of the survival product, with aging rate `ν = h⁻¹`. -/
noncomputable def meshSurvivalProduct (hazard : ℕ → ℝ) (h c : ℝ) (j : ℕ) : ℝ :=
  ∏ l ∈ Finset.range j, (1 + h * c * hazard (l + 1))⁻¹

noncomputable def cappedIntegratedHazard (hazard : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a, hazard x

/-- Elementary second-order control of the logarithmic discretization
error.  This estimate does not require a small-mesh assumption. -/
theorem log_one_add_error_le_sq_half {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.log (1 + x) ∧
      x - Real.log (1 + x) ≤ x ^ 2 / 2 := by
  constructor
  · exact sub_nonneg.mpr (by
      simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith))
  · have hlower := Real.le_log_one_add_of_nonneg hx
    calc
      x - Real.log (1 + x) ≤ x - (2 * x / (x + 2)) :=
        sub_le_sub_left hlower x
      _ = x ^ 2 / (x + 2) := by
        field_simp [show x + 2 ≠ 0 by linarith]
        ring
      _ ≤ x ^ 2 / 2 := by
        exact (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by nlinarith [sq_nonneg x])

/-- Rewriting the aging-rate product with `ν = h⁻¹` gives the manuscript's
mesh product exactly. -/
theorem survivalProduct_inv_mesh (hazard : ℕ → ℝ) (h c : ℝ) (j : ℕ)
    (hh : h ≠ 0) :
    survivalProduct hazard h⁻¹ c j = meshSurvivalProduct hazard h c j := by
  unfold survivalProduct meshSurvivalProduct
  apply Finset.prod_congr rfl
  intro l hl
  field_simp [hh]

/-- The logarithm of the positive mesh product is the negative sum of the
logarithms of its one-step denominators. -/
theorem log_meshSurvivalProduct (hazard : ℕ → ℝ) (h c : ℝ) (j : ℕ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hhazard : ∀ l, 0 ≤ hazard l) :
    Real.log (meshSurvivalProduct hazard h c j) =
      -∑ l ∈ Finset.range j, Real.log (1 + h * c * hazard (l + 1)) := by
  unfold meshSurvivalProduct
  rw [Real.log_prod]
  · simp_rw [Real.log_inv]
    rw [Finset.sum_neg_distrib]
  · intro l hl
    exact inv_ne_zero (by
      have hx : 0 ≤ h * c * hazard (l + 1) :=
        mul_nonneg (mul_nonneg hh hc) (hhazard (l + 1))
      have : 0 < 1 + h * c * hazard (l + 1) := by linarith
      exact this.ne')

/-- Quantitative form of the manuscript's product-to-integrated-hazard
estimate.  The logarithmic error is nonnegative and at most a constant times
`j h²`, uniformly over all prefixes. -/
theorem meshSurvivalProduct_log_error
    (hazard : ℕ → ℝ) (h c H : ℝ) (j : ℕ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hhazard : ∀ l, 0 ≤ hazard l)
    (hhazard_le : ∀ l, hazard l ≤ H) :
    0 ≤ Real.log (meshSurvivalProduct hazard h c j) +
        c * (∑ l ∈ Finset.range j, h * hazard (l + 1)) ∧
    Real.log (meshSurvivalProduct hazard h c j) +
        c * (∑ l ∈ Finset.range j, h * hazard (l + 1)) ≤
      (j : ℝ) * (h ^ 2 * c ^ 2 * H ^ 2 / 2) := by
  have hidentity :
      Real.log (meshSurvivalProduct hazard h c j) +
          c * (∑ l ∈ Finset.range j, h * hazard (l + 1)) =
        ∑ l ∈ Finset.range j,
          (h * c * hazard (l + 1) -
            Real.log (1 + h * c * hazard (l + 1))) := by
    rw [log_meshSurvivalProduct hazard h c j hh hc hhazard,
      Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [hidentity]
  constructor
  · exact Finset.sum_nonneg fun l hl =>
      (log_one_add_error_le_sq_half
        (mul_nonneg (mul_nonneg hh hc) (hhazard (l + 1)))).1
  · calc
      (∑ l ∈ Finset.range j,
          (h * c * hazard (l + 1) -
            Real.log (1 + h * c * hazard (l + 1)))) ≤
          ∑ l ∈ Finset.range j, h ^ 2 * c ^ 2 * H ^ 2 / 2 := by
        apply Finset.sum_le_sum
        intro l hl
        calc
          h * c * hazard (l + 1) -
              Real.log (1 + h * c * hazard (l + 1)) ≤
              (h * c * hazard (l + 1)) ^ 2 / 2 :=
            (log_one_add_error_le_sq_half
              (mul_nonneg (mul_nonneg hh hc) (hhazard (l + 1)))).2
          _ ≤ h ^ 2 * c ^ 2 * H ^ 2 / 2 := by
            have hhc : 0 ≤ h * c := mul_nonneg hh hc
            have hx : 0 ≤ h * c * hazard (l + 1) :=
              mul_nonneg hhc (hhazard (l + 1))
            have hright : 0 ≤ h * c * H := mul_nonneg hhc hH
            have hmul : h * c * hazard (l + 1) ≤ h * c * H :=
              mul_le_mul_of_nonneg_left (hhazard_le (l + 1)) hhc
            calc
              (h * c * hazard (l + 1)) ^ 2 / 2 ≤
                  (h * c * H) ^ 2 / 2 := by
                exact div_le_div_of_nonneg_right
                  ((sq_le_sq₀ hx hright).2 hmul) (by norm_num)
              _ = h ^ 2 * c ^ 2 * H ^ 2 / 2 := by ring
      _ = (j : ℝ) * (h ^ 2 * c ^ 2 * H ^ 2 / 2) := by simp

/-- On a capped interval, `j h ≤ A` converts the prefix estimate into the
uniform `O(Ah)` remainder used in stationary-profile convergence. -/
theorem meshSurvivalProduct_log_error_le_Ah
    (hazard : ℕ → ℝ) (A h c H : ℝ) (j : ℕ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hjA : (j : ℝ) * h ≤ A)
    (hhazard : ∀ l, 0 ≤ hazard l)
    (hhazard_le : ∀ l, hazard l ≤ H) :
    Real.log (meshSurvivalProduct hazard h c j) +
        c * (∑ l ∈ Finset.range j, h * hazard (l + 1)) ≤
      A * h * c ^ 2 * H ^ 2 / 2 := by
  calc
    Real.log (meshSurvivalProduct hazard h c j) +
        c * (∑ l ∈ Finset.range j, h * hazard (l + 1)) ≤
      (j : ℝ) * (h ^ 2 * c ^ 2 * H ^ 2 / 2) :=
        (meshSurvivalProduct_log_error hazard h c H j hh hc hH
          hhazard hhazard_le).2
    _ = ((j : ℝ) * h) * (h * c ^ 2 * H ^ 2 / 2) := by ring
    _ ≤ A * (h * c ^ 2 * H ^ 2 / 2) := by gcongr
    _ = A * h * c ^ 2 * H ^ 2 / 2 := by ring

theorem meshSurvivalProduct_pos (hazard : ℕ → ℝ) (h c : ℝ) (j : ℕ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hhazard : ∀ l, 0 ≤ hazard l) :
    0 < meshSurvivalProduct hazard h c j := by
  unfold meshSurvivalProduct
  exact Finset.prod_pos fun l hl => inv_pos.mpr (by
    have hx : 0 ≤ h * c * hazard (l + 1) :=
      mul_nonneg (mul_nonneg hh hc) (hhazard (l + 1))
    linarith)

/-- Exponentiating the logarithmic estimate gives a uniform relative-error
bound for the discrete survival product. -/
theorem meshSurvivalProduct_exp_error_le_Ah
    (hazard : ℕ → ℝ) (A h c H : ℝ) (j : ℕ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hjA : (j : ℝ) * h ≤ A)
    (hhazard : ∀ l, 0 ≤ hazard l)
    (hhazard_le : ∀ l, hazard l ≤ H) :
    |meshSurvivalProduct hazard h c j -
        Real.exp (-c * (∑ l ∈ Finset.range j, h * hazard (l + 1)))| ≤
      Real.exp (-c * (∑ l ∈ Finset.range j, h * hazard (l + 1))) *
        (Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) := by
  let S : ℝ := c * (∑ l ∈ Finset.range j, h * hazard (l + 1))
  let E : ℝ := A * h * c ^ 2 * H ^ 2 / 2
  let e : ℝ := Real.log (meshSurvivalProduct hazard h c j) + S
  have he0 : 0 ≤ e := by
    exact (meshSurvivalProduct_log_error hazard h c H j hh hc hH
      hhazard hhazard_le).1
  have heE : e ≤ E := by
    exact meshSurvivalProduct_log_error_le_Ah hazard A h c H j hh hc hH
      hjA hhazard hhazard_le
  have hprod : 0 < meshSurvivalProduct hazard h c j :=
    meshSurvivalProduct_pos hazard h c j hh hc hhazard
  have hrepr : meshSurvivalProduct hazard h c j = Real.exp (-S) * Real.exp e := by
    rw [← Real.exp_add]
    have : -S + e = Real.log (meshSurvivalProduct hazard h c j) := by
      dsimp [e]
      ring
    rw [this, Real.exp_log hprod]
  have hbase : Real.exp (-S) ≤ meshSurvivalProduct hazard h c j := by
    rw [hrepr]
    nth_rewrite 1 [← mul_one (Real.exp (-S))]
    gcongr
    exact (Real.one_le_exp_iff.mpr he0)
  rw [show -c * (∑ l ∈ Finset.range j, h * hazard (l + 1)) = -S by
    dsimp [S]
    ring]
  rw [abs_of_nonneg (sub_nonneg.mpr hbase), hrepr]
  have hexp : Real.exp e ≤ Real.exp E := Real.exp_le_exp.mpr heE
  calc
    Real.exp (-S) * Real.exp e - Real.exp (-S) =
        Real.exp (-S) * (Real.exp e - 1) := by ring
    _ ≤ Real.exp (-S) * (Real.exp E - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1) (Real.exp_pos (-S)).le

/-- The survival map is one-Lipschitz as a function of a nonnegative
integrated hazard. -/
theorem abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have hdiff : ∀ z ∈ Set.Ici (0 : ℝ),
      DifferentiableAt ℝ (fun w : ℝ ↦ Real.exp (-w)) z := by
    intro z hz
    fun_prop
  have hderiv : ∀ z ∈ Set.Ici (0 : ℝ),
      ‖deriv (fun w : ℝ ↦ Real.exp (-w)) z‖ ≤ (1 : ℝ) := by
    intro z hz
    have hd : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-z)) z := by
      simpa using (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
    rw [hd.deriv]
    simp only [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (neg_nonpos.mpr hz)
  simpa [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv
      (convex_Ici (0 : ℝ)) hy hx)

/-- Complete quantitative reduction of finite-bin survival convergence to a
Riemann-sum error.  The first term is the product/logarithm discretization;
the second is the integrated-hazard quadrature error. -/
theorem meshSurvivalProduct_target_error
    (hazard : ℕ → ℝ) (A h c H target eta : ℝ) (j : ℕ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hH : 0 ≤ H) (htarget : 0 ≤ target)
    (hjA : (j : ℝ) * h ≤ A)
    (hhazard : ∀ l, 0 ≤ hazard l)
    (hhazard_le : ∀ l, hazard l ≤ H)
    (hRiemann :
      |(∑ l ∈ Finset.range j, h * hazard (l + 1)) - target| ≤ eta) :
    |meshSurvivalProduct hazard h c j - Real.exp (-c * target)| ≤
      (Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) + c * eta := by
  let D : ℝ := ∑ l ∈ Finset.range j, h * hazard (l + 1)
  let E : ℝ := A * h * c ^ 2 * H ^ 2 / 2
  have hD : 0 ≤ D := by
    dsimp [D]
    exact Finset.sum_nonneg fun l hl => mul_nonneg hh (hhazard (l + 1))
  have hcD : 0 ≤ c * D := mul_nonneg hc hD
  have hcTarget : 0 ≤ c * target := mul_nonneg hc htarget
  have hA : 0 ≤ A :=
    (mul_nonneg (Nat.cast_nonneg j) hh).trans hjA
  have hdisc :
      |meshSurvivalProduct hazard h c j - Real.exp (-c * D)| ≤
        Real.exp (-c * D) * (Real.exp E - 1) := by
    simpa [D, E] using meshSurvivalProduct_exp_error_le_Ah
      hazard A h c H j hh hc hH hjA hhazard hhazard_le
  have hEle : 0 ≤ E := by
    dsimp [E]
    positivity
  have hbase : Real.exp (-c * D) ≤ 1 := by
    simpa only [neg_mul, Real.exp_zero] using
      Real.exp_le_exp.mpr (neg_nonpos.mpr hcD)
  have hdisc' :
      |meshSurvivalProduct hazard h c j - Real.exp (-c * D)| ≤
        Real.exp E - 1 := by
    refine hdisc.trans ?_
    exact mul_le_of_le_one_left
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hEle)) hbase
  have hquad : |Real.exp (-c * D) - Real.exp (-c * target)| ≤ c * eta := by
    calc
      |Real.exp (-c * D) - Real.exp (-c * target)| ≤ |c * D - c * target| :=
        by simpa only [neg_mul] using abs_exp_neg_sub_exp_neg_le hcD hcTarget
      _ = c * |D - target| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      _ ≤ c * eta := mul_le_mul_of_nonneg_left (by simpa [D] using hRiemann) hc
  exact (abs_sub_le _ _ _).trans (add_le_add hdisc' hquad)

/-- A uniform modulus of continuity gives the standard right-Riemann-sum
error on every grid prefix.  This is stated quantitatively so it can be
combined directly with `meshSurvivalProduct_target_error`. -/
theorem right_riemann_sum_error
    (f : ℝ → ℝ) (A h omega : ℝ) (j : ℕ)
    (hh : 0 ≤ h) (homega : 0 ≤ omega) (hjA : (j : ℝ) * h ≤ A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |f x - f y| ≤ omega) :
    |(∑ l ∈ Finset.range j, h * f ((l + 1 : ℕ) * h)) -
        ∫ x in (0 : ℝ)..(j : ℝ) * h, f x| ≤ A * omega := by
  have hA : 0 ≤ A := (mul_nonneg (Nat.cast_nonneg j) hh).trans hjA
  have hcell (l : ℕ) (hl : l < j) :
      IntervalIntegrable f volume ((l : ℝ) * h) ((l + 1 : ℕ) * h) := by
    have hl0 : 0 ≤ (l : ℝ) * h := mul_nonneg (Nat.cast_nonneg l) hh
    have hlsucc : (l + 1 : ℕ) ≤ j := Nat.succ_le_iff.mpr hl
    have hlA : ((l + 1 : ℕ) : ℝ) * h ≤ A := by
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hlsucc) hh).trans hjA
    apply (hf.mono ?_).intervalIntegrable
    intro x hx
    have hab : (l : ℝ) * h ≤ ((l + 1 : ℕ) : ℝ) * h := by
      gcongr
      exact_mod_cast Nat.le_succ l
    rw [Set.uIcc_of_le hab] at hx
    exact ⟨hl0.trans hx.1, hx.2.trans hlA⟩
  have hsumIntegral :
      ∑ l ∈ Finset.range j,
          (∫ x in (l : ℝ) * h..((l + 1 : ℕ) : ℝ) * h, f x) =
        ∫ x in (0 : ℝ)..(j : ℝ) * h, f x := by
    simpa using (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun l : ℕ ↦ (l : ℝ) * h)
      (f := f) (μ := volume) (fun l hl ↦ hcell l hl))
  rw [← hsumIntegral, ← Finset.sum_sub_distrib]
  calc
    |∑ l ∈ Finset.range j,
        (h * f ((l + 1 : ℕ) * h) -
          ∫ x in (l : ℝ) * h..((l + 1 : ℕ) : ℝ) * h, f x)| ≤
        ∑ l ∈ Finset.range j,
          |h * f ((l + 1 : ℕ) * h) -
            ∫ x in (l : ℝ) * h..((l + 1 : ℕ) : ℝ) * h, f x| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range j, omega * h := by
      apply Finset.sum_le_sum
      intro l hl
      have hlj : l < j := Finset.mem_range.mp hl
      have hab : (l : ℝ) * h ≤ ((l + 1 : ℕ) : ℝ) * h := by
        gcongr
        exact_mod_cast Nat.le_succ l
      have hrightA : ((l + 1 : ℕ) : ℝ) * h ≤ A := by
        have hlsucc : (l + 1 : ℕ) ≤ j := Nat.succ_le_iff.mpr hlj
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hlsucc) hh).trans hjA
      have heq :
          h * f ((l + 1 : ℕ) * h) -
              ∫ x in (l : ℝ) * h..((l + 1 : ℕ) : ℝ) * h, f x =
            ∫ x in (l : ℝ) * h..((l + 1 : ℕ) : ℝ) * h,
              (f ((l + 1 : ℕ) * h) - f x) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hcell l hlj)]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        push_cast
        ring
      rw [heq]
      have hbound :=
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (l : ℝ) * h) (b := ((l + 1 : ℕ) : ℝ) * h)
          (C := omega) (f := fun x ↦ f ((l + 1 : ℕ) * h) - f x) (by
            intro x hx
            rw [Set.uIoc_of_le hab] at hx
            have hxIcc : x ∈ Set.Icc (0 : ℝ) A := by
              exact ⟨(mul_nonneg (Nat.cast_nonneg l) hh).trans hx.1.le,
                hx.2.trans hrightA⟩
            have hrightIcc : ((l + 1 : ℕ) : ℝ) * h ∈ Set.Icc (0 : ℝ) A := by
              exact ⟨mul_nonneg (Nat.cast_nonneg (l + 1)) hh, hrightA⟩
            have hdist : |((l + 1 : ℕ) : ℝ) * h - x| ≤ h := by
              rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
              have hxleft : (l : ℝ) * h ≤ x := hx.1.le
              push_cast
              linarith
            simpa [Real.norm_eq_abs] using
              hmodulus (((l + 1 : ℕ) : ℝ) * h) hrightIcc x hxIcc hdist))
      have hlen :
          |((l + 1 : ℕ) : ℝ) * h - (l : ℝ) * h| = h := by
        rw [show ((l + 1 : ℕ) : ℝ) * h - (l : ℝ) * h = h by
          push_cast
          ring, abs_of_nonneg hh]
      rw [hlen] at hbound
      simpa [Real.norm_eq_abs] using hbound
    _ = (j : ℝ) * h * omega := by simp [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ A * omega := mul_le_mul_of_nonneg_right hjA homega

/-- A bounded nonnegative hazard has a Lipschitz integrated hazard on the
capped interval. -/
theorem cappedIntegratedHazard_lipschitz
    (f : ℝ → ℝ) (A H x y : ℝ)
    (hA : 0 ≤ A)
    (hx : x ∈ Set.Icc (0 : ℝ) A) (hy : y ∈ Set.Icc (0 : ℝ) A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ z ∈ Set.Icc (0 : ℝ) A, 0 ≤ f z)
    (hfle : ∀ z ∈ Set.Icc (0 : ℝ) A, f z ≤ H) :
    |cappedIntegratedHazard f x - cappedIntegratedHazard f y| ≤
      H * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (cappedIntegratedHazard f x), abs_sub_comm x]
    exact this y x hy hx (le_of_not_ge hxy)
  have hInt (u v : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) A)
      (hv : v ∈ Set.Icc (0 : ℝ) A) : IntervalIntegrable f volume u v := by
    apply (hf.mono ?_).intervalIntegrable
    intro z hz
    rcases Set.mem_uIcc.mp hz with h | h
    · exact ⟨hu.1.trans h.1, h.2.trans hv.2⟩
    · exact ⟨hv.1.trans h.1, h.2.trans hu.2⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) A := ⟨le_rfl, hA⟩
  have heq :
      (∫ z in (0 : ℝ)..y, f z) - (∫ z in (0 : ℝ)..x, f z) =
        ∫ z in x..y, f z :=
    intervalIntegral.integral_interval_sub_left (hInt 0 y h0 hy) (hInt 0 x h0 hx)
  simp only [cappedIntegratedHazard]
  rw [abs_sub_comm, heq]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := y) (C := H) (f := f) (by
      intro z hz
      rw [Set.uIoc_of_le hxy] at hz
      have hzIcc : z ∈ Set.Icc (0 : ℝ) A :=
        ⟨hx.1.trans hz.1.le, hz.2.trans hy.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (hfnonneg z hzIcc)]
      exact hfle z hzIcc)
  simpa [Real.norm_eq_abs, abs_sub_comm x y] using hbound

/-- The capped continuum survival profile is Lipschitz, with constant `cH`. -/
theorem cappedSurvival_lipschitz
    (f : ℝ → ℝ) (A c H x y : ℝ)
    (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hx : x ∈ Set.Icc (0 : ℝ) A) (hy : y ∈ Set.Icc (0 : ℝ) A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ z ∈ Set.Icc (0 : ℝ) A, 0 ≤ f z)
    (hfle : ∀ z ∈ Set.Icc (0 : ℝ) A, f z ≤ H) :
    |Real.exp (-c * cappedIntegratedHazard f x) -
        Real.exp (-c * cappedIntegratedHazard f y)| ≤ c * H * |x - y| := by
  have hIx : 0 ≤ cappedIntegratedHazard f x := by
    apply intervalIntegral.integral_nonneg hx.1
    intro z hz
    exact hfnonneg z ⟨hz.1, hz.2.trans hx.2⟩
  have hIy : 0 ≤ cappedIntegratedHazard f y := by
    apply intervalIntegral.integral_nonneg hy.1
    intro z hz
    exact hfnonneg z ⟨hz.1, hz.2.trans hy.2⟩
  calc
    |Real.exp (-c * cappedIntegratedHazard f x) -
        Real.exp (-c * cappedIntegratedHazard f y)| ≤
        |c * cappedIntegratedHazard f x - c * cappedIntegratedHazard f y| := by
      simpa only [neg_mul] using abs_exp_neg_sub_exp_neg_le
        (mul_nonneg hc hIx) (mul_nonneg hc hIy)
    _ = c * |cappedIntegratedHazard f x - cappedIntegratedHazard f y| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    _ ≤ c * (H * |x - y|) := mul_le_mul_of_nonneg_left
      (cappedIntegratedHazard_lipschitz f A H x y hA hx hy hf hfnonneg hfle) hc
    _ = c * H * |x - y| := by ring

/-- Uniform finite-bin survival approximation to the capped continuum
survival profile.  It combines the exact logarithmic product estimate with
the quantitative Riemann-sum bound and is uniform over every grid prefix. -/
theorem meshSurvivalProduct_continuum_error
    (f : ℝ → ℝ) (A h c H omega : ℝ) (j : ℕ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hH : 0 ≤ H) (homega : 0 ≤ omega)
    (hjA : (j : ℝ) * h ≤ A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ x ∈ Set.Icc (0 : ℝ) A, 0 ≤ f x)
    (hfle : ∀ x ∈ Set.Icc (0 : ℝ) A, f x ≤ H)
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |f x - f y| ≤ omega) :
    |meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j -
        Real.exp (-c * (∫ x in (0 : ℝ)..(j : ℝ) * h, f x))| ≤
      (Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) + c * (A * omega) := by
  let grid : ℕ → ℝ := fun l ↦ if l ≤ j then f ((l : ℝ) * h) else 0
  have hA : 0 ≤ A := (mul_nonneg (Nat.cast_nonneg j) hh).trans hjA
  have hgrid_nonneg : ∀ l, 0 ≤ grid l := by
    intro l
    dsimp [grid]
    split_ifs with hlj
    · apply hfnonneg
      constructor
      · exact mul_nonneg (Nat.cast_nonneg l) hh
      · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hlj) hh).trans hjA
    · exact le_rfl
  have hgrid_le : ∀ l, grid l ≤ H := by
    intro l
    dsimp [grid]
    split_ifs with hlj
    · apply hfle
      constructor
      · exact mul_nonneg (Nat.cast_nonneg l) hh
      · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hlj) hh).trans hjA
    · exact hH
  have htarget : 0 ≤ ∫ x in (0 : ℝ)..(j : ℝ) * h, f x := by
    apply intervalIntegral.integral_nonneg (mul_nonneg (Nat.cast_nonneg j) hh)
    intro x hx
    exact hfnonneg x ⟨hx.1, hx.2.trans hjA⟩
  have hRiemann :
      |(∑ l ∈ Finset.range j, h * grid (l + 1)) -
          ∫ x in (0 : ℝ)..(j : ℝ) * h, f x| ≤ A * omega := by
    have hright := right_riemann_sum_error f A h omega j hh homega hjA hf hmodulus
    convert hright using 1
    apply congrArg (fun z : ℝ ↦ |z - ∫ x in (0 : ℝ)..(j : ℝ) * h, f x|)
    apply Finset.sum_congr rfl
    intro l hl
    have hlsucc : l + 1 ≤ j := Nat.succ_le_iff.mpr (Finset.mem_range.mp hl)
    simp [grid, hlsucc]
  have hmain := meshSurvivalProduct_target_error grid A h c H
    (∫ x in (0 : ℝ)..(j : ℝ) * h, f x) (A * omega) j
      hh hc hH htarget hjA hgrid_nonneg hgrid_le hRiemann
  have hprod : meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j =
      meshSurvivalProduct grid h c j := by
    unfold meshSurvivalProduct
    apply Finset.prod_congr rfl
    intro l hl
    have hlsucc : l + 1 ≤ j := Nat.succ_le_iff.mpr (Finset.mem_range.mp hl)
    simp [grid, hlsucc]
  rw [hprod]
  exact hmain

/-- Sequential locally-uniform form of stationary survival-profile
convergence.  It is uniform for feedback multipliers in `[0,C]` and for all
grid prefixes in the capped interval. -/
theorem meshSurvivalProduct_tendsto_continuum
    (f : ℝ → ℝ) (A H C : ℝ)
    (h c omega : ℕ → ℝ) (j : ℕ → ℕ)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hh : ∀ n, 0 ≤ h n) (hc : ∀ n, 0 ≤ c n)
    (hcC : ∀ n, c n ≤ C) (homega : ∀ n, 0 ≤ omega n)
    (hjA : ∀ n, (j n : ℝ) * h n ≤ A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ x ∈ Set.Icc (0 : ℝ) A, 0 ≤ f x)
    (hfle : ∀ x ∈ Set.Icc (0 : ℝ) A, f x ≤ H)
    (hmodulus : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) A,
      ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h n → |f x - f y| ≤ omega n)
    (hh0 : Tendsto h atTop (𝓝 0))
    (homega0 : Tendsto omega atTop (𝓝 0)) :
    Tendsto (fun n ↦
      |meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h n)) (h n) (c n) (j n) -
        Real.exp (-c n * (∫ x in (0 : ℝ)..(j n : ℝ) * h n, f x))|)
      atTop (𝓝 0) := by
  let bound : ℕ → ℝ := fun n ↦
    (Real.exp (A * h n * C ^ 2 * H ^ 2 / 2) - 1) + C * (A * omega n)
  have hbound0 : Tendsto bound atTop (𝓝 0) := by
    have hE : Tendsto (fun n ↦ A * h n * C ^ 2 * H ^ 2 / 2) atTop (𝓝 0) := by
      convert (((tendsto_const_nhds.mul hh0).mul tendsto_const_nhds).mul
        tendsto_const_nhds).div_const 2 using 1
      all_goals ring
    have hexp : Tendsto (fun n ↦
        Real.exp (A * h n * C ^ 2 * H ^ 2 / 2) - 1) atTop (𝓝 0) := by
      convert ((Real.continuous_exp.continuousAt.tendsto.comp hE).sub
        tendsto_const_nhds) using 1
      all_goals simp
    have hquad : Tendsto (fun n ↦ C * (A * omega n)) atTop (𝓝 0) := by
      convert tendsto_const_nhds.mul (tendsto_const_nhds.mul homega0) using 1
      all_goals ring
    simpa [bound] using hexp.add hquad
  apply squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg _)
    (Eventually.of_forall fun n ↦ ?_) hbound0
  have hmain := meshSurvivalProduct_continuum_error f A (h n) (c n) H
    (omega n) (j n) (hh n) (hc n) hH (homega n) (hjA n) hf hfnonneg hfle
      (hmodulus n)
  refine hmain.trans ?_
  dsimp [bound]
  have hcSq : (c n) ^ 2 ≤ C ^ 2 :=
    (sq_le_sq₀ (hc n) hC).2 (hcC n)
  have hExpArg :
      A * h n * (c n) ^ 2 * H ^ 2 / 2 ≤
        A * h n * C ^ 2 * H ^ 2 / 2 := by
    gcongr
    exact mul_nonneg hA (hh n)
  have hexpLe := Real.exp_le_exp.mpr hExpArg
  have hAOmega : 0 ≤ A * omega n := mul_nonneg hA (homega n)
  exact add_le_add (sub_le_sub_right hexpLe 1)
    (mul_le_mul_of_nonneg_right (hcC n) hAOmega)

/-- Uniform pointwise errors aggregate into a scaled Riemann-sum error
without losing more than the interval length. -/
theorem scaled_sum_error
    (r s : ℕ → ℝ) (K : ℕ) (A h epsilon : ℝ)
    (hh : 0 ≤ h) (hepsilon : 0 ≤ epsilon)
    (hKA : (K : ℝ) * h ≤ A)
    (hpoint : ∀ j < K, |r j - s j| ≤ epsilon) :
    |h * (∑ j ∈ Finset.range K, r j) -
        h * (∑ j ∈ Finset.range K, s j)| ≤ A * epsilon := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hh]
  calc
    h * |∑ j ∈ Finset.range K, (r j - s j)| ≤
        h * (∑ j ∈ Finset.range K, |r j - s j|) := by
      gcongr
      exact abs_sum_le_sum_abs _ _
    _ ≤ h * (∑ _j ∈ Finset.range K, epsilon) := by
      gcongr with j hj
      exact hpoint j (Finset.mem_range.mp hj)
    _ = ((K : ℝ) * h) * epsilon := by
      simp
      ring
    _ ≤ A * epsilon := mul_le_mul_of_nonneg_right hKA hepsilon

/-- Left-endpoint companion to `right_riemann_sum_error`.  Comparing the two
endpoint sums costs at most one additional modulus error. -/
theorem left_riemann_sum_error
    (f : ℝ → ℝ) (A h omega : ℝ) (K : ℕ)
    (hh : 0 ≤ h) (homega : 0 ≤ omega) (hKA : (K : ℝ) * h ≤ A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |f x - f y| ≤ omega) :
    |h * (∑ l ∈ Finset.range K, f ((l : ℝ) * h)) -
        ∫ x in (0 : ℝ)..(K : ℝ) * h, f x| ≤ 2 * A * omega := by
  have hA : 0 ≤ A := (mul_nonneg (Nat.cast_nonneg K) hh).trans hKA
  have hleftRight :
      |h * (∑ l ∈ Finset.range K, f ((l : ℝ) * h)) -
          h * (∑ l ∈ Finset.range K, f (((l + 1 : ℕ) : ℝ) * h))| ≤
        A * omega := by
    apply scaled_sum_error
      (fun l ↦ f ((l : ℝ) * h))
      (fun l ↦ f (((l + 1 : ℕ) : ℝ) * h)) K A h omega hh homega hKA
    intro l hl
    have hlK : l + 1 ≤ K := Nat.succ_le_iff.mpr hl
    have hleftIcc : (l : ℝ) * h ∈ Set.Icc (0 : ℝ) A := by
      exact ⟨mul_nonneg (Nat.cast_nonneg l) hh,
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) hh).trans hKA⟩
    have hrightIcc : ((l + 1 : ℕ) : ℝ) * h ∈ Set.Icc (0 : ℝ) A := by
      exact ⟨mul_nonneg (Nat.cast_nonneg (l + 1)) hh,
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hlK) hh).trans hKA⟩
    apply hmodulus _ hleftIcc _ hrightIcc
    rw [abs_of_nonpos]
    · push_cast
      linarith
    · exact sub_nonpos.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ l) hh)
  have hright := right_riemann_sum_error f A h omega K
    hh homega hKA hf hmodulus
  have hright' :
      |h * (∑ l ∈ Finset.range K, f (((l + 1 : ℕ) : ℝ) * h)) -
          ∫ x in (0 : ℝ)..(K : ℝ) * h, f x| ≤ A * omega := by
    rw [Finset.mul_sum]
    simpa using hright
  calc
    |h * (∑ l ∈ Finset.range K, f ((l : ℝ) * h)) -
        ∫ x in (0 : ℝ)..(K : ℝ) * h, f x| ≤
      |h * (∑ l ∈ Finset.range K, f ((l : ℝ) * h)) -
          h * (∑ l ∈ Finset.range K, f (((l + 1 : ℕ) : ℝ) * h))| +
        |h * (∑ l ∈ Finset.range K, f (((l + 1 : ℕ) : ℝ) * h)) -
          ∫ x in (0 : ℝ)..(K : ℝ) * h, f x| := abs_sub_le _ _ _
    _ ≤ A * omega + A * omega := add_le_add hleftRight hright'
    _ = 2 * A * omega := by ring

/-- The continuum survival normalization is approximated by its left grid
sum with an explicit `O(A c H h)` error. -/
theorem cappedSurvival_left_riemann_error
    (f : ℝ → ℝ) (A h c H : ℝ) (K : ℕ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hKA : (K : ℝ) * h ≤ A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ x ∈ Set.Icc (0 : ℝ) A, 0 ≤ f x)
    (hfle : ∀ x ∈ Set.Icc (0 : ℝ) A, f x ≤ H) :
    |h * (∑ l ∈ Finset.range K,
          Real.exp (-c * cappedIntegratedHazard f ((l : ℝ) * h))) -
        ∫ x in (0 : ℝ)..(K : ℝ) * h,
          Real.exp (-c * cappedIntegratedHazard f x)| ≤
      2 * A * (c * H * h) := by
  have hA : 0 ≤ A := (mul_nonneg (Nat.cast_nonneg K) hh).trans hKA
  let g : ℝ → ℝ := fun x ↦ Real.exp (-c * cappedIntegratedHazard f x)
  have hgLip : LipschitzOnWith ⟨c * H, mul_nonneg hc hH⟩ g
      (Set.Icc (0 : ℝ) A) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [g, Real.dist_eq] using
      cappedSurvival_lipschitz f A c H x y hA hc hx hy hf hfnonneg hfle
  apply left_riemann_sum_error g A h (c * H * h) K hh
    (mul_nonneg (mul_nonneg hc hH) hh) hKA hgLip.continuousOn
  intro x hx y hy hxy
  exact (cappedSurvival_lipschitz f A c H x y hA hc hx hy hf hfnonneg hfle).trans
    (mul_le_mul_of_nonneg_left hxy (mul_nonneg hc hH))

/-- The interior normalization sum of the finite-bin stationary profile is
uniformly close to the Riemann sum of the capped continuum survival profile. -/
theorem meshSurvivalProduct_normalizer_error
    (f : ℝ → ℝ) (A h c H omega : ℝ) (K : ℕ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hH : 0 ≤ H) (homega : 0 ≤ omega)
    (hKA : (K : ℝ) * h ≤ A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ x ∈ Set.Icc (0 : ℝ) A, 0 ≤ f x)
    (hfle : ∀ x ∈ Set.Icc (0 : ℝ) A, f x ≤ H)
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |f x - f y| ≤ omega) :
    |h * (∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j) -
        h * (∑ j ∈ Finset.range K,
          Real.exp (-c * (∫ x in (0 : ℝ)..(j : ℝ) * h, f x)))| ≤
      A * ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
        c * (A * omega)) := by
  have hA : 0 ≤ A := (mul_nonneg (Nat.cast_nonneg K) hh).trans hKA
  have hE : 0 ≤ A * h * c ^ 2 * H ^ 2 / 2 := by positivity
  apply scaled_sum_error
    (fun j ↦ meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j)
    (fun j ↦ Real.exp (-c * (∫ x in (0 : ℝ)..(j : ℝ) * h, f x)))
    K A h ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
      c * (A * omega)) hh
  · exact add_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hE))
      (mul_nonneg hc (mul_nonneg hA homega))
  · exact hKA
  · intro j hj
    apply meshSurvivalProduct_continuum_error f A h c H omega j
      hh hc hH homega
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hh).trans hKA
    · exact hf
    · exact hfnonneg
    · exact hfle
    · exact hmodulus

/-- Scaled interior stationary normalizers converge quantitatively to the
continuum survival integral. -/
theorem meshSurvivalProduct_normalizer_to_integral
    (f : ℝ → ℝ) (A h c H omega : ℝ) (K : ℕ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hH : 0 ≤ H) (homega : 0 ≤ omega)
    (hKA : (K : ℝ) * h ≤ A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ x ∈ Set.Icc (0 : ℝ) A, 0 ≤ f x)
    (hfle : ∀ x ∈ Set.Icc (0 : ℝ) A, f x ≤ H)
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |f x - f y| ≤ omega) :
    |h * (∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j) -
        ∫ x in (0 : ℝ)..(K : ℝ) * h,
          Real.exp (-c * cappedIntegratedHazard f x)| ≤
      A * ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
        c * (A * omega)) + 2 * A * (c * H * h) := by
  let middle : ℝ := h * (∑ j ∈ Finset.range K,
    Real.exp (-c * cappedIntegratedHazard f ((j : ℝ) * h)))
  have hdiscrete := meshSurvivalProduct_normalizer_error f A h c H omega K
    hh hc hH homega hKA hf hfnonneg hfle hmodulus
  have hcontinuum := cappedSurvival_left_riemann_error f A h c H K
    hh hc hH hKA hf hfnonneg hfle
  have hdiscrete' :
      |h * (∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j) - middle| ≤
        A * ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
          c * (A * omega)) := by
    simpa [middle, cappedIntegratedHazard] using hdiscrete
  have hcontinuum' :
      |middle - ∫ x in (0 : ℝ)..(K : ℝ) * h,
          Real.exp (-c * cappedIntegratedHazard f x)| ≤
        2 * A * (c * H * h) := by
    simpa [middle] using hcontinuum
  exact (abs_sub_le _ middle _).trans (add_le_add hdiscrete' hcontinuum')

/-- Quantitative convergence of the scaled terminal-bin weight to the capped
continuum tail atom. -/
theorem meshSurvivalProduct_tail_error
    (f : ℝ → ℝ) (A h c H omega : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (hh : 0 ≤ h) (hc : 0 < c) (hH : 0 ≤ H)
    (homega : 0 ≤ omega) (hmesh : (K : ℝ) * h = A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ x ∈ Set.Icc (0 : ℝ) A, 0 ≤ f x)
    (hfle : ∀ x ∈ Set.Icc (0 : ℝ) A, f x ≤ H)
    (hfA : 0 < f A)
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |f x - f y| ≤ omega) :
    |meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c (K - 1) /
          (c * f A) -
        Real.exp (-c * cappedIntegratedHazard f A) / (c * f A)| ≤
      ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) + c * (A * omega) +
        c * H * h) / (c * f A) := by
  have hA : 0 ≤ A := by
    rw [← hmesh]
    exact mul_nonneg (Nat.cast_nonneg K) hh
  have hprefix : ((K - 1 : ℕ) : ℝ) * h ≤ A := by
    rw [← hmesh]
    gcongr
    exact_mod_cast Nat.sub_le K 1
  have hprefixIcc : ((K - 1 : ℕ) : ℝ) * h ∈ Set.Icc (0 : ℝ) A :=
    ⟨mul_nonneg (Nat.cast_nonneg (K - 1)) hh, hprefix⟩
  have hAIcc : A ∈ Set.Icc (0 : ℝ) A := ⟨hA, le_rfl⟩
  have hgap : |((K - 1 : ℕ) : ℝ) * h - A| ≤ h := by
    have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub hK]
      norm_num
    rw [abs_of_nonpos (sub_nonpos.mpr hprefix), ← hmesh, hcast]
    ring_nf
    exact le_rfl
  have hprod := meshSurvivalProduct_continuum_error f A h c H omega (K - 1)
    hh hc.le hH homega hprefix hf hfnonneg hfle hmodulus
  have hsurv := cappedSurvival_lipschitz f A c H
    (((K - 1 : ℕ) : ℝ) * h) A hA hc.le hprefixIcc hAIcc hf hfnonneg hfle
  have hsurv' :
      |Real.exp (-c * cappedIntegratedHazard f (((K - 1 : ℕ) : ℝ) * h)) -
          Real.exp (-c * cappedIntegratedHazard f A)| ≤ c * H * h := by
    exact hsurv.trans (mul_le_mul_of_nonneg_left hgap (mul_nonneg hc.le hH))
  have hnum :
      |meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c (K - 1) -
          Real.exp (-c * cappedIntegratedHazard f A)| ≤
        (Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) + c * (A * omega) +
          c * H * h := by
    exact (abs_sub_le _
      (Real.exp (-c * cappedIntegratedHazard f (((K - 1 : ℕ) : ℝ) * h))) _).trans
        (add_le_add hprod hsurv')
  have hden : 0 < c * f A := mul_pos hc hfA
  rw [← sub_div, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right hnum hden.le

/-- Quantitative convergence of the interior unnormalized stationary law
against a test function.  The supplied `eta` is a mesh-scale modulus for the
exact continuum integrand `test × survival`; continuity on the compact cap
produces such moduli tending to zero. -/
theorem meshSurvivalProduct_weighted_interior_error
    (f test : ℝ → ℝ) (A h c H omega G eta : ℝ) (K : ℕ)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hH : 0 ≤ H) (homega : 0 ≤ omega)
    (hG : 0 ≤ G) (heta : 0 ≤ eta) (hKA : (K : ℝ) * h ≤ A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ x ∈ Set.Icc (0 : ℝ) A, 0 ≤ f x)
    (hfle : ∀ x ∈ Set.Icc (0 : ℝ) A, f x ≤ H)
    (htest : ∀ x ∈ Set.Icc (0 : ℝ) A, |test x| ≤ G)
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |f x - f y| ≤ omega)
    (hqcontinuous : ContinuousOn
      (fun x ↦ test x * Real.exp (-c * cappedIntegratedHazard f x))
      (Set.Icc (0 : ℝ) A))
    (hqmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h →
      |test x * Real.exp (-c * cappedIntegratedHazard f x) -
        test y * Real.exp (-c * cappedIntegratedHazard f y)| ≤ eta) :
    |h * (∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j *
            test ((j : ℝ) * h)) -
        ∫ x in (0 : ℝ)..(K : ℝ) * h,
          test x * Real.exp (-c * cappedIntegratedHazard f x)| ≤
      A * (((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
        c * (A * omega)) * G) + 2 * A * eta := by
  let B : ℝ := (Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
    c * (A * omega)
  let q : ℝ → ℝ := fun x ↦
    test x * Real.exp (-c * cappedIntegratedHazard f x)
  have hA : 0 ≤ A := (mul_nonneg (Nat.cast_nonneg K) hh).trans hKA
  have hE : 0 ≤ A * h * c ^ 2 * H ^ 2 / 2 := by positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hE))
      (mul_nonneg hc (mul_nonneg hA homega))
  have hgrid :
      |h * (∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j *
            test ((j : ℝ) * h)) -
        h * (∑ j ∈ Finset.range K, q ((j : ℝ) * h))| ≤
      A * (B * G) := by
    apply scaled_sum_error
      (fun j ↦ meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j *
        test ((j : ℝ) * h))
      (fun j ↦ q ((j : ℝ) * h)) K A h (B * G) hh
      (mul_nonneg hB hG) hKA
    intro j hj
    have hjA : (j : ℝ) * h ≤ A :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hh).trans hKA
    have hjIcc : (j : ℝ) * h ∈ Set.Icc (0 : ℝ) A :=
      ⟨mul_nonneg (Nat.cast_nonneg j) hh, hjA⟩
    have hprod := meshSurvivalProduct_continuum_error f A h c H omega j
      hh hc hH homega hjA hf hfnonneg hfle hmodulus
    dsimp [q]
    rw [mul_comm (test ((j : ℝ) * h))
      (Real.exp (-c * cappedIntegratedHazard f ((j : ℝ) * h)))]
    rw [← sub_mul, abs_mul]
    exact mul_le_mul hprod (htest _ hjIcc) (abs_nonneg _) hB
  have hRiemann := left_riemann_sum_error q A h eta K hh heta hKA
    (by simpa [q] using hqcontinuous) (by simpa [q] using hqmodulus)
  calc
    |h * (∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j *
            test ((j : ℝ) * h)) -
        ∫ x in (0 : ℝ)..(K : ℝ) * h,
          test x * Real.exp (-c * cappedIntegratedHazard f x)| ≤
      |h * (∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j *
            test ((j : ℝ) * h)) -
        h * (∑ j ∈ Finset.range K, q ((j : ℝ) * h))| +
      |h * (∑ j ∈ Finset.range K, q ((j : ℝ) * h)) -
        ∫ x in (0 : ℝ)..(K : ℝ) * h, q x| := abs_sub_le _ _ _
    _ ≤ A * (B * G) + 2 * A * eta := add_le_add hgrid hRiemann
    _ = A * (((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
        c * (A * omega)) * G) + 2 * A * eta := by rfl

noncomputable def finiteBinWeight (K : ℕ) (hazard : ℕ → ℝ)
    (ν c : ℝ) (j : ℕ) : ℝ :=
  if j < K then survivalProduct hazard ν c j
  else if j = K then
    survivalProduct hazard ν c (K - 1) * ν / (c * hazard K)
  else 0

/-- After multiplying the stationary normalizer by the mesh width, the
terminal-bin weight is exactly the continuum-scale tail expression. -/
theorem scaled_finiteBin_tail_eq (K : ℕ) (hazard : ℕ → ℝ) (h c : ℝ)
    (hh : 0 < h) (hc : c ≠ 0) (hhazardK : hazard K ≠ 0) :
    h * finiteBinWeight K hazard h⁻¹ c K =
      meshSurvivalProduct hazard h c (K - 1) / (c * hazard K) := by
  rw [finiteBinWeight, if_neg (Nat.lt_irrefl K), if_pos rfl,
    survivalProduct_inv_mesh hazard h c (K - 1) hh.ne']
  field_simp [hh.ne', hc, hhazardK]

noncomputable def finiteBinNormalizer (K : ℕ) (hazard : ℕ → ℝ)
    (ν c : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), finiteBinWeight K hazard ν c j

noncomputable def finiteBinWeightedNumerator (K : ℕ) (hazard : ℕ → ℝ)
    (ν c : ℝ) (test : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), finiteBinWeight K hazard ν c j * test j

/-- Exact continuum-scale decomposition of the finite stationary normalizer
into its interior Riemann sum and terminal atom. -/
theorem scaled_finiteBinNormalizer_eq {K : ℕ}
    (hazard : ℕ → ℝ) (h c : ℝ) (hh : 0 < h) (hc : c ≠ 0)
    (hhazardK : hazard K ≠ 0) :
    h * finiteBinNormalizer K hazard h⁻¹ c =
      h * (∑ j ∈ Finset.range K, meshSurvivalProduct hazard h c j) +
        meshSurvivalProduct hazard h c (K - 1) / (c * hazard K) := by
  unfold finiteBinNormalizer
  rw [Finset.sum_range_succ, mul_add]
  congr 1
  · apply congrArg (fun z : ℝ ↦ h * z)
    apply Finset.sum_congr rfl
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    rw [finiteBinWeight, if_pos hjK,
      survivalProduct_inv_mesh hazard h c j hh.ne']
  · exact scaled_finiteBin_tail_eq K hazard h c hh hc hhazardK

/-- Exact interior-plus-tail decomposition for an unnormalized test-function
moment of the finite stationary profile. -/
theorem scaled_finiteBinWeightedNumerator_eq {K : ℕ}
    (hazard test : ℕ → ℝ) (h c : ℝ) (hh : 0 < h) (hc : c ≠ 0)
    (hhazardK : hazard K ≠ 0) :
    h * finiteBinWeightedNumerator K hazard h⁻¹ c test =
      h * (∑ j ∈ Finset.range K,
        meshSurvivalProduct hazard h c j * test j) +
      (meshSurvivalProduct hazard h c (K - 1) / (c * hazard K)) * test K := by
  unfold finiteBinWeightedNumerator
  rw [Finset.sum_range_succ, mul_add]
  congr 1
  · apply congrArg (fun z : ℝ ↦ h * z)
    apply Finset.sum_congr rfl
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    rw [finiteBinWeight, if_pos hjK,
      survivalProduct_inv_mesh hazard h c j hh.ne']
  · calc
      h * (finiteBinWeight K hazard h⁻¹ c K * test K) =
          (h * finiteBinWeight K hazard h⁻¹ c K) * test K := by ring
      _ = (meshSurvivalProduct hazard h c (K - 1) / (c * hazard K)) *
          test K := by
        rw [scaled_finiteBin_tail_eq K hazard h c hh hc hhazardK]

/-- Full fixed-cap stationary-normalizer convergence bound, including the
terminal atom.  Every term on the right tends to zero with the mesh and the
hazard modulus. -/
theorem scaled_finiteBinNormalizer_continuum_error
    (f : ℝ → ℝ) (A h c H omega : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (hh : 0 < h) (hc : 0 < c) (hH : 0 ≤ H)
    (homega : 0 ≤ omega) (hmesh : (K : ℝ) * h = A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ x ∈ Set.Icc (0 : ℝ) A, 0 ≤ f x)
    (hfle : ∀ x ∈ Set.Icc (0 : ℝ) A, f x ≤ H)
    (hfA : 0 < f A)
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |f x - f y| ≤ omega) :
    |h * finiteBinNormalizer K (fun l ↦ f ((l : ℝ) * h)) h⁻¹ c -
        ((∫ x in (0 : ℝ)..A,
            Real.exp (-c * cappedIntegratedHazard f x)) +
          Real.exp (-c * cappedIntegratedHazard f A) / (c * f A))| ≤
      (A * ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
          c * (A * omega)) + 2 * A * (c * H * h)) +
        ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) + c * (A * omega) +
          c * H * h) / (c * f A) := by
  have hHazardK : f ((K : ℝ) * h) ≠ 0 := by
    rw [hmesh]
    exact hfA.ne'
  have heq := scaled_finiteBinNormalizer_eq
    (K := K) (fun l ↦ f ((l : ℝ) * h)) h c hh hc.ne' hHazardK
  have hinter := meshSurvivalProduct_normalizer_to_integral
    f A h c H omega K hh.le hc.le hH homega (hmesh.le) hf hfnonneg hfle hmodulus
  have hinter' :
      |h * (∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j) -
        ∫ x in (0 : ℝ)..A,
          Real.exp (-c * cappedIntegratedHazard f x)| ≤
      A * ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
        c * (A * omega)) + 2 * A * (c * H * h) := by
    simpa [hmesh] using hinter
  have htail := meshSurvivalProduct_tail_error f A h c H omega K
    hK hh.le hc hH homega hmesh hf hfnonneg hfle hfA hmodulus
  rw [heq]
  calc
    |(h * ∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j +
        meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c (K - 1) /
          (c * f ((K : ℝ) * h))) -
        ((∫ x in (0 : ℝ)..A, Real.exp (-c * cappedIntegratedHazard f x)) +
          Real.exp (-c * cappedIntegratedHazard f A) / (c * f A))| =
      |(h * ∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j -
          ∫ x in (0 : ℝ)..A, Real.exp (-c * cappedIntegratedHazard f x)) +
        (meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c (K - 1) /
          (c * f A) -
          Real.exp (-c * cappedIntegratedHazard f A) / (c * f A))| := by
        rw [hmesh]
        congr 1
        ring
    _ ≤ |h * (∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j) -
          ∫ x in (0 : ℝ)..A, Real.exp (-c * cappedIntegratedHazard f x)| +
        |meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c (K - 1) /
          (c * f A) -
          Real.exp (-c * cappedIntegratedHazard f A) / (c * f A)| :=
      abs_add_le _ _
    _ ≤ (A * ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
          c * (A * omega)) + 2 * A * (c * H * h)) +
        ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) + c * (A * omega) +
          c * H * h) / (c * f A) := add_le_add hinter' htail

/-- Full fixed-cap convergence bound for every unnormalized continuous test
moment, including the terminal atom. -/
theorem scaled_finiteBinWeightedNumerator_continuum_error
    (f test : ℝ → ℝ) (A h c H omega G eta : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (hh : 0 < h) (hc : 0 < c) (hH : 0 ≤ H)
    (homega : 0 ≤ omega) (hG : 0 ≤ G) (heta : 0 ≤ eta)
    (hmesh : (K : ℝ) * h = A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ x ∈ Set.Icc (0 : ℝ) A, 0 ≤ f x)
    (hfle : ∀ x ∈ Set.Icc (0 : ℝ) A, f x ≤ H)
    (hfA : 0 < f A)
    (htest : ∀ x ∈ Set.Icc (0 : ℝ) A, |test x| ≤ G)
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |f x - f y| ≤ omega)
    (hqcontinuous : ContinuousOn
      (fun x ↦ test x * Real.exp (-c * cappedIntegratedHazard f x))
      (Set.Icc (0 : ℝ) A))
    (hqmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h →
      |test x * Real.exp (-c * cappedIntegratedHazard f x) -
        test y * Real.exp (-c * cappedIntegratedHazard f y)| ≤ eta) :
    |h * finiteBinWeightedNumerator K
          (fun l ↦ f ((l : ℝ) * h)) h⁻¹ c
          (fun l ↦ test ((l : ℝ) * h)) -
        ((∫ x in (0 : ℝ)..A,
            test x * Real.exp (-c * cappedIntegratedHazard f x)) +
          test A *
            (Real.exp (-c * cappedIntegratedHazard f A) / (c * f A)))| ≤
      (A * (((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
          c * (A * omega)) * G) + 2 * A * eta) +
        (((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) + c * (A * omega) +
          c * H * h) / (c * f A)) * G := by
  have hA : 0 ≤ A := by
    rw [← hmesh]
    exact mul_nonneg (Nat.cast_nonneg K) hh.le
  have hHazardK : f ((K : ℝ) * h) ≠ 0 := by
    rw [hmesh]
    exact hfA.ne'
  have heq := scaled_finiteBinWeightedNumerator_eq
    (K := K) (fun l ↦ f ((l : ℝ) * h)) (fun l ↦ test ((l : ℝ) * h))
      h c hh hc.ne' hHazardK
  have hinter := meshSurvivalProduct_weighted_interior_error
    f test A h c H omega G eta K hh.le hc.le hH homega hG heta hmesh.le
      hf hfnonneg hfle htest hmodulus hqcontinuous hqmodulus
  have hinter' :
      |h * (∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j *
            test ((j : ℝ) * h)) -
        ∫ x in (0 : ℝ)..A,
          test x * Real.exp (-c * cappedIntegratedHazard f x)| ≤
      A * (((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
        c * (A * omega)) * G) + 2 * A * eta := by
    simpa [hmesh] using hinter
  have htail := meshSurvivalProduct_tail_error f A h c H omega K
    hK hh.le hc hH homega hmesh hf hfnonneg hfle hfA hmodulus
  let tailBound : ℝ :=
    ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) + c * (A * omega) +
      c * H * h) / (c * f A)
  have htailBound : 0 ≤ tailBound := (abs_nonneg _).trans htail
  have htailWeighted :
      |(meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c (K - 1) /
          (c * f A)) * test A -
        (Real.exp (-c * cappedIntegratedHazard f A) / (c * f A)) * test A| ≤
        tailBound * G := by
    rw [← sub_mul, abs_mul]
    exact mul_le_mul htail (htest A ⟨hA, le_rfl⟩) (abs_nonneg _) htailBound
  rw [heq]
  calc
    |(h * ∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j *
            test ((j : ℝ) * h) +
        meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c (K - 1) /
            (c * f ((K : ℝ) * h)) * test ((K : ℝ) * h)) -
        ((∫ x in (0 : ℝ)..A,
            test x * Real.exp (-c * cappedIntegratedHazard f x)) +
          test A * (Real.exp (-c * cappedIntegratedHazard f A) / (c * f A)))| =
      |(h * ∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j *
            test ((j : ℝ) * h) -
          ∫ x in (0 : ℝ)..A,
            test x * Real.exp (-c * cappedIntegratedHazard f x)) +
        ((meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c (K - 1) /
            (c * f A)) * test A -
          (Real.exp (-c * cappedIntegratedHazard f A) / (c * f A)) *
            test A)| := by
        rw [hmesh]
        congr 1
        ring
    _ ≤ |h * (∑ j ∈ Finset.range K,
          meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c j *
            test ((j : ℝ) * h)) -
          ∫ x in (0 : ℝ)..A,
            test x * Real.exp (-c * cappedIntegratedHazard f x)| +
        |(meshSurvivalProduct (fun l ↦ f ((l : ℝ) * h)) h c (K - 1) /
            (c * f A)) * test A -
          (Real.exp (-c * cappedIntegratedHazard f A) / (c * f A)) *
            test A| := abs_add_le _ _
    _ ≤ (A * (((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
          c * (A * omega)) * G) + 2 * A * eta) + tailBound * G :=
      add_le_add hinter' htailWeighted
    _ = (A * (((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
          c * (A * omega)) * G) + 2 * A * eta) +
        (((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) + c * (A * omega) +
          c * H * h) / (c * f A)) * G := by rfl

noncomputable def finiteBinStationaryMass (K : ℕ) (hazard : ℕ → ℝ)
    (ν c : ℝ) (j : ℕ) : ℝ :=
  finiteBinWeight K hazard ν c j / finiteBinNormalizer K hazard ν c

noncomputable def finiteBinStationaryExpectation (K : ℕ)
    (hazard : ℕ → ℝ) (ν c : ℝ) (test : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1),
    finiteBinStationaryMass K hazard ν c j * test j

noncomputable def cappedStationaryNormalizer
    (hazard : ℝ → ℝ) (A c : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..A,
      Real.exp (-c * cappedIntegratedHazard hazard x)) +
    Real.exp (-c * cappedIntegratedHazard hazard A) / (c * hazard A)

noncomputable def cappedStationaryNumerator
    (hazard test : ℝ → ℝ) (A c : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..A,
      test x * Real.exp (-c * cappedIntegratedHazard hazard x)) +
    test A *
      (Real.exp (-c * cappedIntegratedHazard hazard A) / (c * hazard A))

noncomputable def cappedStationaryExpectation
    (hazard test : ℝ → ℝ) (A c : ℝ) : ℝ :=
  cappedStationaryNumerator hazard test A c /
    cappedStationaryNormalizer hazard A c

noncomputable def stationaryNormalizerErrorBound
    (A h c H omega hazardAtCap : ℝ) : ℝ :=
  (A * ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
      c * (A * omega)) + 2 * A * (c * H * h)) +
    ((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) + c * (A * omega) +
      c * H * h) / (c * hazardAtCap)

noncomputable def stationaryNumeratorErrorBound
    (A h c H omega G eta hazardAtCap : ℝ) : ℝ :=
  (A * (((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) +
      c * (A * omega)) * G) + 2 * A * eta) +
    (((Real.exp (A * h * c ^ 2 * H ^ 2 / 2) - 1) + c * (A * omega) +
      c * H * h) / (c * hazardAtCap)) * G

theorem stationaryNormalizerErrorBound_tendsto_zero
    (A c H hazardAtCap : ℝ) (h omega : ℕ → ℝ)
    (hh : Tendsto h atTop (nhds 0)) (homega : Tendsto omega atTop (nhds 0)) :
    Tendsto (fun n ↦
      stationaryNormalizerErrorBound A (h n) c H (omega n) hazardAtCap)
      atTop (nhds 0) := by
  have hp : Tendsto (fun n ↦ (h n, omega n)) atTop
      (nhds ((0 : ℝ), (0 : ℝ))) :=
    by simpa only [nhds_prod_eq] using hh.prodMk homega
  have hcontinuous : Continuous (fun p : ℝ × ℝ ↦
      stationaryNormalizerErrorBound A p.1 c H p.2 hazardAtCap) := by
    unfold stationaryNormalizerErrorBound
    fun_prop
  simpa [stationaryNormalizerErrorBound] using
    hcontinuous.continuousAt.tendsto.comp hp

theorem stationaryNumeratorErrorBound_tendsto_zero
    (A c H G hazardAtCap : ℝ) (h omega eta : ℕ → ℝ)
    (hh : Tendsto h atTop (nhds 0)) (homega : Tendsto omega atTop (nhds 0))
    (heta : Tendsto eta atTop (nhds 0)) :
    Tendsto (fun n ↦
      stationaryNumeratorErrorBound A (h n) c H (omega n) G (eta n)
        hazardAtCap) atTop (nhds 0) := by
  have hp : Tendsto (fun n ↦ ((h n, omega n), eta n)) atTop
      (nhds (((0 : ℝ), (0 : ℝ)), (0 : ℝ))) :=
    by simpa only [nhds_prod_eq] using (hh.prodMk homega).prodMk heta
  have hcontinuous : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      stationaryNumeratorErrorBound A p.1.1 c H p.1.2 G p.2
        hazardAtCap) := by
    unfold stationaryNumeratorErrorBound
    fun_prop
  simpa [stationaryNumeratorErrorBound] using
    hcontinuous.continuousAt.tendsto.comp hp

theorem tendsto_of_abs_sub_le_error
    (value error : ℕ → ℝ) (limit : ℝ)
    (herror : Tendsto error atTop (nhds 0))
    (hbound : ∀ n, |value n - limit| ≤ error n) :
    Tendsto value atTop (nhds limit) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hevent : ∀ᶠ n in atTop, error n < ε :=
    herror.eventually (eventually_lt_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa only [Real.dist_eq] using (hbound n).trans_lt (hN n hn)

theorem cappedStationaryNormalizer_pos
    (hazard : ℝ → ℝ) (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c)
    (hhazardA : 0 < hazard A) :
    0 < cappedStationaryNormalizer hazard A c := by
  unfold cappedStationaryNormalizer
  apply add_pos_of_nonneg_of_pos
  · apply intervalIntegral.integral_nonneg hA
    intro x hx
    exact (Real.exp_pos _).le
  · exact div_pos (Real.exp_pos _) (mul_pos hc hhazardA)

theorem finiteBinStationaryExpectation_eq_div (K : ℕ)
    (hazard test : ℕ → ℝ) (ν c : ℝ) :
    finiteBinStationaryExpectation K hazard ν c test =
      finiteBinWeightedNumerator K hazard ν c test /
        finiteBinNormalizer K hazard ν c := by
  unfold finiteBinStationaryExpectation finiteBinStationaryMass
    finiteBinWeightedNumerator
  simp_rw [div_mul_eq_mul_div]
  rw [Finset.sum_div]

theorem finiteBinStationaryExpectation_eq_scaled_div (K : ℕ)
    (hazard test : ℕ → ℝ) (ν c h : ℝ) (hh : h ≠ 0)
    (hNormalizer : finiteBinNormalizer K hazard ν c ≠ 0) :
    finiteBinStationaryExpectation K hazard ν c test =
      (h * finiteBinWeightedNumerator K hazard ν c test) /
        (h * finiteBinNormalizer K hazard ν c) := by
  rw [finiteBinStationaryExpectation_eq_div]
  field_simp [hh, hNormalizer]

/-- Stable normalization of simultaneous numerator and denominator
approximations. -/
theorem abs_div_sub_div_le_of_pos
    (a b c d epsilonNumerator epsilonDenominator : ℝ)
    (hb : 0 < b) (hd : 0 < d)
    (hNumerator : |a - c| ≤ epsilonNumerator)
    (hDenominator : |b - d| ≤ epsilonDenominator) :
    |a / b - c / d| ≤
      epsilonNumerator / b +
        |c| * epsilonDenominator / (b * d) := by
  have hid : a / b - c / d =
      (a - c) / b + c * (d - b) / (b * d) := by
    field_simp [hb.ne', hd.ne']
    ring
  rw [hid]
  calc
    |(a - c) / b + c * (d - b) / (b * d)| ≤
        |(a - c) / b| + |c * (d - b) / (b * d)| := abs_add_le _ _
    _ = |a - c| / b + |c| * |d - b| / (b * d) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hb,
        abs_of_pos (mul_pos hb hd)]
    _ ≤ epsilonNumerator / b +
        |c| * epsilonDenominator / (b * d) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right hNumerator hb.le
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (by simpa [abs_sub_comm] using hDenominator) (abs_nonneg c))
          (mul_pos hb hd).le

theorem survivalProduct_pos_of_local_nonneg {K : ℕ}
    (hazard : ℕ → ℝ) (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c)
    (hh : ∀ l ≤ K, 0 ≤ hazard l) {j : ℕ} (hj : j ≤ K) :
    0 < survivalProduct hazard ν c j := by
  unfold survivalProduct
  exact Finset.prod_pos fun l hl => by
    have hlsucc : l + 1 ≤ K :=
      (Nat.succ_le_iff.mpr (Finset.mem_range.mp hl)).trans hj
    exact div_pos hν (add_pos_of_pos_of_nonneg hν (mul_nonneg hc.le (hh _ hlsucc)))

theorem finiteBinNormalizer_pos_of_local_nonneg {K : ℕ}
    (hazard : ℕ → ℝ) (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c)
    (hh : ∀ l ≤ K, 0 ≤ hazard l) (hhK : 0 < hazard K) :
    0 < finiteBinNormalizer K hazard ν c := by
  unfold finiteBinNormalizer
  rw [Finset.sum_range_succ]
  apply add_pos_of_nonneg_of_pos
  · apply Finset.sum_nonneg
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    rw [finiteBinWeight, if_pos hjK]
    exact (survivalProduct_pos_of_local_nonneg hazard ν c hν hc hh hjK.le).le
  · rw [finiteBinWeight, if_neg (Nat.lt_irrefl K), if_pos rfl]
    exact div_pos
      (mul_pos
        (survivalProduct_pos_of_local_nonneg hazard ν c hν hc hh (Nat.sub_le K 1)) hν)
      (mul_pos hc hhK)

/-- Quantitative weak-test estimate after normalization.  Combined with the
vanishing mesh/modulus bounds above, this is the fixed-cap weak-convergence
step of the finite-bin stationary theorem. -/
theorem finiteBinStationaryExpectation_continuum_error
    (f test : ℝ → ℝ) (A h c H omega G eta : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (hh : 0 < h) (hc : 0 < c) (hH : 0 ≤ H)
    (homega : 0 ≤ omega) (hG : 0 ≤ G) (heta : 0 ≤ eta)
    (hmesh : (K : ℝ) * h = A)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ x ∈ Set.Icc (0 : ℝ) A, 0 ≤ f x)
    (hfle : ∀ x ∈ Set.Icc (0 : ℝ) A, f x ≤ H)
    (hfA : 0 < f A)
    (htest : ∀ x ∈ Set.Icc (0 : ℝ) A, |test x| ≤ G)
    (hmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h → |f x - f y| ≤ omega)
    (hqcontinuous : ContinuousOn
      (fun x ↦ test x * Real.exp (-c * cappedIntegratedHazard f x))
      (Set.Icc (0 : ℝ) A))
    (hqmodulus : ∀ x ∈ Set.Icc (0 : ℝ) A, ∀ y ∈ Set.Icc (0 : ℝ) A,
      |x - y| ≤ h →
      |test x * Real.exp (-c * cappedIntegratedHazard f x) -
        test y * Real.exp (-c * cappedIntegratedHazard f y)| ≤ eta) :
    |finiteBinStationaryExpectation K
          (fun l ↦ f ((l : ℝ) * h)) h⁻¹ c
          (fun l ↦ test ((l : ℝ) * h)) -
        cappedStationaryExpectation f test A c| ≤
      stationaryNumeratorErrorBound A h c H omega G eta (f A) /
          (h * finiteBinNormalizer K (fun l ↦ f ((l : ℝ) * h)) h⁻¹ c) +
        |cappedStationaryNumerator f test A c| *
            stationaryNormalizerErrorBound A h c H omega (f A) /
          ((h * finiteBinNormalizer K (fun l ↦ f ((l : ℝ) * h)) h⁻¹ c) *
            cappedStationaryNormalizer f A c) := by
  have hA : 0 ≤ A := by
    rw [← hmesh]
    exact mul_nonneg (Nat.cast_nonneg K) hh.le
  have hgridNonneg : ∀ l ≤ K, 0 ≤ f ((l : ℝ) * h) := by
    intro l hl
    apply hfnonneg
    exact ⟨mul_nonneg (Nat.cast_nonneg l) hh.le,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hh.le).trans hmesh.le⟩
  have hgridK : 0 < f ((K : ℝ) * h) := by simpa [hmesh] using hfA
  have hfiniteNormalizer :
      0 < finiteBinNormalizer K (fun l ↦ f ((l : ℝ) * h)) h⁻¹ c :=
    finiteBinNormalizer_pos_of_local_nonneg
      (fun l ↦ f ((l : ℝ) * h)) h⁻¹ c (inv_pos.mpr hh) hc
        hgridNonneg hgridK
  have hscaledNormalizer :
      0 < h * finiteBinNormalizer K (fun l ↦ f ((l : ℝ) * h)) h⁻¹ c :=
    mul_pos hh hfiniteNormalizer
  have hcontinuumNormalizer : 0 < cappedStationaryNormalizer f A c :=
    cappedStationaryNormalizer_pos f A c hA hc hfA
  have hNum := scaled_finiteBinWeightedNumerator_continuum_error
    f test A h c H omega G eta K hK hh hc hH homega hG heta hmesh
      hf hfnonneg hfle hfA htest hmodulus hqcontinuous hqmodulus
  have hNum' :
      |h * finiteBinWeightedNumerator K
          (fun l ↦ f ((l : ℝ) * h)) h⁻¹ c
          (fun l ↦ test ((l : ℝ) * h)) -
        cappedStationaryNumerator f test A c| ≤
      stationaryNumeratorErrorBound A h c H omega G eta (f A) := by
    simpa [cappedStationaryNumerator, stationaryNumeratorErrorBound] using hNum
  have hDen := scaled_finiteBinNormalizer_continuum_error
    f A h c H omega K hK hh hc hH homega hmesh hf hfnonneg hfle hfA hmodulus
  have hDen' :
      |h * finiteBinNormalizer K (fun l ↦ f ((l : ℝ) * h)) h⁻¹ c -
        cappedStationaryNormalizer f A c| ≤
      stationaryNormalizerErrorBound A h c H omega (f A) := by
    simpa [cappedStationaryNormalizer, stationaryNormalizerErrorBound] using hDen
  rw [finiteBinStationaryExpectation_eq_scaled_div K
    (fun l ↦ f ((l : ℝ) * h)) (fun l ↦ test ((l : ℝ) * h)) h⁻¹ c h
      hh.ne' hfiniteNormalizer.ne', cappedStationaryExpectation]
  exact abs_div_sub_div_le_of_pos _ _ _ _ _ _ hscaledNormalizer
    hcontinuumNormalizer hNum' hDen'

/-- Sequential fixed-cap weak convergence for continuous test functions.
Unlike the quantitative estimate above, this theorem discharges the
vanishing of every displayed mesh error and concludes an actual `Tendsto`
statement for normalized stationary expectations. -/
theorem finiteBinStationaryExpectation_tendsto_capped
    (f test : ℝ → ℝ) (A c H G : ℝ) (K : ℕ → ℕ)
    (h omega eta : ℕ → ℝ)
    (hK : ∀ n, 1 ≤ K n) (hhpos : ∀ n, 0 < h n) (hc : 0 < c)
    (hH : 0 ≤ H) (homegaNonneg : ∀ n, 0 ≤ omega n)
    (hG : 0 ≤ G) (hetaNonneg : ∀ n, 0 ≤ eta n)
    (hmesh : ∀ n, (K n : ℝ) * h n = A)
    (hhzero : Tendsto h atTop (nhds 0))
    (homegazero : Tendsto omega atTop (nhds 0))
    (hetazero : Tendsto eta atTop (nhds 0))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) A))
    (hfnonneg : ∀ x ∈ Set.Icc (0 : ℝ) A, 0 ≤ f x)
    (hfle : ∀ x ∈ Set.Icc (0 : ℝ) A, f x ≤ H)
    (hfA : 0 < f A)
    (htest : ∀ x ∈ Set.Icc (0 : ℝ) A, |test x| ≤ G)
    (hmodulus : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) A,
      ∀ y ∈ Set.Icc (0 : ℝ) A,
        |x - y| ≤ h n → |f x - f y| ≤ omega n)
    (hqcontinuous : ContinuousOn
      (fun x ↦ test x * Real.exp (-c * cappedIntegratedHazard f x))
      (Set.Icc (0 : ℝ) A))
    (hqmodulus : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) A,
      ∀ y ∈ Set.Icc (0 : ℝ) A, |x - y| ≤ h n →
        |test x * Real.exp (-c * cappedIntegratedHazard f x) -
          test y * Real.exp (-c * cappedIntegratedHazard f y)| ≤ eta n) :
    Tendsto (fun n ↦
      finiteBinStationaryExpectation (K n)
        (fun l ↦ f ((l : ℝ) * h n)) (h n)⁻¹ c
        (fun l ↦ test ((l : ℝ) * h n))) atTop
      (nhds (cappedStationaryExpectation f test A c)) := by
  let Dn : ℕ → ℝ := fun n ↦
    h n * finiteBinNormalizer (K n)
      (fun l ↦ f ((l : ℝ) * h n)) (h n)⁻¹ c
  let Nn : ℕ → ℝ := fun n ↦
    h n * finiteBinWeightedNumerator (K n)
      (fun l ↦ f ((l : ℝ) * h n)) (h n)⁻¹ c
      (fun l ↦ test ((l : ℝ) * h n))
  let D : ℝ := cappedStationaryNormalizer f A c
  let N : ℝ := cappedStationaryNumerator f test A c
  have hDenErr : Tendsto (fun n ↦
      stationaryNormalizerErrorBound A (h n) c H (omega n) (f A))
      atTop (nhds 0) :=
    stationaryNormalizerErrorBound_tendsto_zero A c H (f A) h omega
      hhzero homegazero
  have hNumErr : Tendsto (fun n ↦
      stationaryNumeratorErrorBound A (h n) c H (omega n) G (eta n) (f A))
      atTop (nhds 0) :=
    stationaryNumeratorErrorBound_tendsto_zero A c H G (f A)
      h omega eta hhzero homegazero hetazero
  have hDenBound : ∀ n, |Dn n - D| ≤
      stationaryNormalizerErrorBound A (h n) c H (omega n) (f A) := by
    intro n
    simpa [Dn, D, cappedStationaryNormalizer, stationaryNormalizerErrorBound] using
      scaled_finiteBinNormalizer_continuum_error f A (h n) c H (omega n)
        (K n) (hK n) (hhpos n) hc hH (homegaNonneg n) (hmesh n)
        hf hfnonneg hfle hfA (hmodulus n)
  have hNumBound : ∀ n, |Nn n - N| ≤
      stationaryNumeratorErrorBound A (h n) c H (omega n) G (eta n) (f A) := by
    intro n
    simpa [Nn, N, cappedStationaryNumerator, stationaryNumeratorErrorBound] using
      scaled_finiteBinWeightedNumerator_continuum_error
        f test A (h n) c H (omega n) G (eta n) (K n) (hK n)
          (hhpos n) hc hH (homegaNonneg n) hG (hetaNonneg n) (hmesh n)
          hf hfnonneg hfle hfA htest (hmodulus n) hqcontinuous (hqmodulus n)
  have hDtend : Tendsto Dn atTop (nhds D) :=
    tendsto_of_abs_sub_le_error Dn _ D hDenErr hDenBound
  have hNtend : Tendsto Nn atTop (nhds N) :=
    tendsto_of_abs_sub_le_error Nn _ N hNumErr hNumBound
  have hA : 0 ≤ A := by
    rw [← hmesh 0]
    exact mul_nonneg (Nat.cast_nonneg (K 0)) (hhpos 0).le
  have hDpos : 0 < D := by
    simpa [D] using cappedStationaryNormalizer_pos f A c hA hc hfA
  have hfiniteNormalizer : ∀ n, 0 < finiteBinNormalizer (K n)
      (fun l ↦ f ((l : ℝ) * h n)) (h n)⁻¹ c := by
    intro n
    apply finiteBinNormalizer_pos_of_local_nonneg
      (fun l ↦ f ((l : ℝ) * h n)) (h n)⁻¹ c
        (inv_pos.mpr (hhpos n)) hc
    · intro l hl
      apply hfnonneg
      exact ⟨mul_nonneg (Nat.cast_nonneg l) (hhpos n).le,
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (hhpos n).le).trans
          (hmesh n).le⟩
    · simpa [hmesh n] using hfA
  have heq : (fun n ↦
      finiteBinStationaryExpectation (K n)
        (fun l ↦ f ((l : ℝ) * h n)) (h n)⁻¹ c
        (fun l ↦ test ((l : ℝ) * h n))) = fun n ↦ Nn n / Dn n := by
    funext n
    simpa [Nn, Dn] using
      finiteBinStationaryExpectation_eq_scaled_div (K n)
        (fun l ↦ f ((l : ℝ) * h n))
        (fun l ↦ test ((l : ℝ) * h n)) (h n)⁻¹ c (h n)
          (hhpos n).ne' (hfiniteNormalizer n).ne'
  rw [heq]
  simpa [N, D, cappedStationaryExpectation] using
    hNtend.div hDtend hDpos.ne'

/-- A positive lower hazard bound forces linear growth of the cumulative
hazard. -/
theorem cappedIntegratedHazard_ge_linear
    (hazard : ℝ → ℝ) (hazardMin A : ℝ) (hA : 0 ≤ A)
    (hhazard : Continuous hazard)
    (hlower : ∀ x ∈ Set.Icc (0 : ℝ) A, hazardMin ≤ hazard x) :
    hazardMin * A ≤ cappedIntegratedHazard hazard A := by
  have hmono := intervalIntegral.integral_mono_on hA
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ hazardMin) volume 0 A)
    (hhazard.intervalIntegrable 0 A) hlower
  simpa [cappedIntegratedHazard, mul_comm] using hmono

/-- Uniform exponential upper bound on the unnormalized capped tail atom. -/
theorem cappedTail_le_exp_linear
    (hazard : ℝ → ℝ) (hazardMin cMin c A : ℝ)
    (hhazardMin : 0 < hazardMin) (hcMin : 0 < cMin)
    (hc : cMin ≤ c) (hA : 0 ≤ A)
    (hhazard : Continuous hazard)
    (hlower : ∀ x ∈ Set.Icc (0 : ℝ) A, hazardMin ≤ hazard x) :
    Real.exp (-c * cappedIntegratedHazard hazard A) / (c * hazard A) ≤
      Real.exp (-(cMin * hazardMin * A)) / (cMin * hazardMin) := by
  have hcpos : 0 < c := hcMin.trans_le hc
  have hHA : hazardMin * A ≤ cappedIntegratedHazard hazard A :=
    cappedIntegratedHazard_ge_linear hazard hazardMin A hA hhazard hlower
  have hHA0 : 0 ≤ cappedIntegratedHazard hazard A :=
    (mul_nonneg hhazardMin.le hA).trans hHA
  have hproduct : cMin * hazardMin * A ≤ c * cappedIntegratedHazard hazard A := by
    calc
      cMin * hazardMin * A = cMin * (hazardMin * A) := by ring
      _ ≤ cMin * cappedIntegratedHazard hazard A :=
        mul_le_mul_of_nonneg_left hHA hcMin.le
      _ ≤ c * cappedIntegratedHazard hazard A :=
        mul_le_mul_of_nonneg_right hc hHA0
  have hexp : Real.exp (-c * cappedIntegratedHazard hazard A) ≤
      Real.exp (-(cMin * hazardMin * A)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hden : cMin * hazardMin ≤ c * hazard A := by
    calc
      cMin * hazardMin ≤ c * hazardMin :=
        mul_le_mul_of_nonneg_right hc hhazardMin.le
      _ ≤ c * hazard A := mul_le_mul_of_nonneg_left
        (hlower A ⟨hA, le_rfl⟩) hcpos.le
  exact div_le_div₀ (Real.exp_pos _).le hexp (mul_pos hcMin hhazardMin) hden

/-- The capped tail atom vanishes uniformly for multipliers bounded below by
`cMin > 0`. -/
theorem cappedTail_tendsto_zero
    (hazard : ℝ → ℝ) (hazardMin cMin : ℝ) (c : ℝ → ℝ)
    (hhazardMin : 0 < hazardMin) (hcMin : 0 < cMin)
    (hc : ∀ A, cMin ≤ c A) (hhazard : Continuous hazard)
    (hlower : ∀ x, hazardMin ≤ hazard x) :
    Tendsto (fun A ↦
      Real.exp (-c A * cappedIntegratedHazard hazard A) /
        (c A * hazard A)) atTop (𝓝 0) := by
  let upper : ℝ → ℝ := fun A ↦
    Real.exp (-(cMin * hazardMin * A)) / (cMin * hazardMin)
  have hupper0 : Tendsto upper atTop (𝓝 0) := by
    have hscale : Tendsto (fun A : ℝ ↦ cMin * hazardMin * A) atTop atTop :=
      tendsto_id.const_mul_atTop (mul_pos hcMin hhazardMin)
    simpa [upper] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale).div_const
        (cMin * hazardMin)
  apply squeeze_zero' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
    exact div_nonneg (Real.exp_pos _).le
      (mul_nonneg (hcMin.trans_le (hc A)).le (hhazardMin.le.trans (hlower A))))
    (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
      exact cappedTail_le_exp_linear hazard hazardMin cMin (c A) A
        hhazardMin hcMin (hc A) hA hhazard (fun x hx ↦ hlower x)) hupper0

theorem continuous_cappedIntegratedHazard
    (hazard : ℝ → ℝ) (hhazard : Continuous hazard) :
    Continuous (cappedIntegratedHazard hazard) := by
  apply intervalIntegral.continuous_primitive
  intro a b
  exact hhazard.intervalIntegrable a b

/-- A global positive hazard lower bound makes the scaled survival
integrable on the positive half-line. -/
theorem integrableOn_cappedSurvival_Ioi
    (hazard : ℝ → ℝ) (hazardMin c : ℝ)
    (hhazardMin : 0 < hazardMin) (hc : 0 < c)
    (hhazard : Continuous hazard) (hlower : ∀ x, hazardMin ≤ hazard x) :
    IntegrableOn (fun x ↦
      Real.exp (-c * cappedIntegratedHazard hazard x)) (Set.Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp (-(c * hazardMin) * x))
      (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by nlinarith [mul_pos hc hhazardMin]) 0
  apply Integrable.mono' hdom
  · exact (Real.continuous_exp.comp
      ((continuous_cappedIntegratedHazard hazard hhazard).const_mul (-c)))
        |>.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hHA := cappedIntegratedHazard_ge_linear hazard hazardMin x hx.le
      hhazard (fun y hy ↦ hlower y)
    have harg : -c * cappedIntegratedHazard hazard x ≤ -(c * hazardMin) * x := by
      have hmul := mul_le_mul_of_nonneg_left hHA hc.le
      linarith
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      Real.exp_le_exp.mpr harg

/-- A bounded continuous test remains integrable against the scaled
survival density. -/
theorem integrableOn_test_mul_cappedSurvival_Ioi
    (hazard test : ℝ → ℝ) (hazardMin c G : ℝ)
    (hhazardMin : 0 < hazardMin) (hc : 0 < c)
    (hhazard : Continuous hazard) (htest : Continuous test)
    (hlower : ∀ x, hazardMin ≤ hazard x)
    (htestBound : ∀ x ∈ Set.Ioi (0 : ℝ), |test x| ≤ G) :
    IntegrableOn (fun x ↦
      test x * Real.exp (-c * cappedIntegratedHazard hazard x))
      (Set.Ioi (0 : ℝ)) := by
  have hsurvival := integrableOn_cappedSurvival_Ioi hazard hazardMin c
    hhazardMin hc hhazard hlower
  apply Integrable.mono' (hsurvival.const_mul G)
  · exact (htest.mul (Real.continuous_exp.comp
      ((continuous_cappedIntegratedHazard hazard hhazard).const_mul (-c))))
        |>.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (htestBound x hx) (Real.exp_pos _).le

noncomputable def continuumStationaryNormalizer
    (hazard : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    Real.exp (-c * cappedIntegratedHazard hazard x) ∂volume

noncomputable def continuumStationaryNumerator
    (hazard test : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    test x * Real.exp (-c * cappedIntegratedHazard hazard x) ∂volume

noncomputable def continuumStationaryExpectation
    (hazard test : ℝ → ℝ) (c : ℝ) : ℝ :=
  continuumStationaryNumerator hazard test c /
    continuumStationaryNormalizer hazard c

theorem continuumStationaryNormalizer_pos
    (hazard : ℝ → ℝ) (hazardMin c : ℝ)
    (hhazardMin : 0 < hazardMin) (hc : 0 < c)
    (hhazard : Continuous hazard) (hlower : ∀ x, hazardMin ≤ hazard x) :
    0 < continuumStationaryNormalizer hazard c := by
  have hint := integrableOn_cappedSurvival_Ioi hazard hazardMin c
    hhazardMin hc hhazard hlower
  unfold continuumStationaryNormalizer
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · simp only [Function.support, ne_eq, Real.exp_ne_zero, not_false_eq_true,
      Set.setOf_true, Set.univ_inter]
    exact Measure.measure_Ioi_pos volume 0
  · exact Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  · exact hint

/-- Removing the cap sends the capped stationary law to the full scaled
renewal law against every bounded continuous test. -/
theorem cappedStationaryExpectation_tendsto_continuum
    (hazard test : ℝ → ℝ) (hazardMin c G : ℝ)
    (hhazardMin : 0 < hazardMin) (hc : 0 < c)
    (hhazard : Continuous hazard) (htest : Continuous test)
    (hlower : ∀ x, hazardMin ≤ hazard x)
    (htestBound : ∀ x ∈ Set.Ici (0 : ℝ), |test x| ≤ G) :
    Tendsto (fun A ↦ cappedStationaryExpectation hazard test A c)
      atTop (nhds (continuumStationaryExpectation hazard test c)) := by
  let survival : ℝ → ℝ := fun x ↦
    Real.exp (-c * cappedIntegratedHazard hazard x)
  let tail : ℝ → ℝ := fun A ↦
    survival A / (c * hazard A)
  have hsurvivalInt : IntegrableOn survival (Set.Ioi (0 : ℝ)) := by
    simpa [survival] using integrableOn_cappedSurvival_Ioi
      hazard hazardMin c hhazardMin hc hhazard hlower
  have hweightedInt : IntegrableOn (fun x ↦ test x * survival x)
      (Set.Ioi (0 : ℝ)) := by
    simpa [survival] using integrableOn_test_mul_cappedSurvival_Ioi
      hazard test hazardMin c G hhazardMin hc hhazard htest hlower
        (fun x hx ↦ htestBound x (by
          simpa only [Set.mem_Ici] using le_of_lt hx))
  have htail : Tendsto tail atTop (nhds 0) := by
    simpa [tail, survival] using cappedTail_tendsto_zero
      hazard hazardMin c (fun _ ↦ c) hhazardMin hc (fun _ ↦ le_rfl)
        hhazard hlower
  have hdenIntegral : Tendsto (fun A ↦ ∫ x in (0 : ℝ)..A, survival x)
      atTop (nhds (continuumStationaryNormalizer hazard c)) := by
    simpa [continuumStationaryNormalizer, survival] using
      intervalIntegral_tendsto_integral_Ioi 0 hsurvivalInt tendsto_id
  have hnumIntegral : Tendsto
      (fun A ↦ ∫ x in (0 : ℝ)..A, test x * survival x) atTop
      (nhds (continuumStationaryNumerator hazard test c)) := by
    simpa [continuumStationaryNumerator, survival] using
      intervalIntegral_tendsto_integral_Ioi 0 hweightedInt tendsto_id
  have hweightedTail : Tendsto (fun A ↦ test A * tail A) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun A ↦ G * tail A) atTop (nhds 0) := by
      simpa using htail.const_mul G
    apply squeeze_zero' (Eventually.of_forall fun A ↦ norm_nonneg _)
      _ hupper
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
    have htailNonneg : 0 ≤ tail A := by
      exact div_nonneg (Real.exp_pos _).le
        (mul_nonneg hc.le (hhazardMin.le.trans (hlower A)))
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |test A| * |tail A| = |test A| * tail A := by rw [abs_of_nonneg htailNonneg]
      _ ≤ G * tail A := mul_le_mul_of_nonneg_right
        (htestBound A hA) htailNonneg
  have hden : Tendsto (fun A ↦ cappedStationaryNormalizer hazard A c)
      atTop (nhds (continuumStationaryNormalizer hazard c)) := by
    simpa [cappedStationaryNormalizer, tail, survival] using
      hdenIntegral.add htail
  have hnum : Tendsto (fun A ↦ cappedStationaryNumerator hazard test A c)
      atTop (nhds (continuumStationaryNumerator hazard test c)) := by
    simpa [cappedStationaryNumerator, tail, survival, mul_comm] using
      hnumIntegral.add hweightedTail
  have hdenPos := continuumStationaryNormalizer_pos hazard hazardMin c
    hhazardMin hc hhazard hlower
  simpa [cappedStationaryExpectation, continuumStationaryExpectation] using
    hnum.div hden hdenPos.ne'

/-- Uniform approximation preserves a strict sign change, hence produces a
zero of every sufficiently accurate continuous approximant.  This is the
compact-interval root-transfer step used by the finite-bin stationary
selection equation. -/
theorem eventually_exists_root_of_uniform_approximation
    (F : ℝ → ℝ) (Fn : ℕ → ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hFa : F a < 0) (hFb : 0 < F b)
    (hcontinuous : ∀ n, ContinuousOn (Fn n) (Set.Icc a b))
    (huniform : ∀ ε > 0, Filter.Eventually
      (fun n ↦ ∀ x ∈ Set.Icc a b, |Fn n x - F x| < ε) atTop) :
    Filter.Eventually (fun n ↦ ∃ x ∈ Set.Icc a b, Fn n x = 0) atTop := by
  let ε : ℝ := min (-F a) (F b) / 2
  have hε : 0 < ε := div_pos (lt_min (neg_pos.mpr hFa) hFb) (by norm_num)
  filter_upwards [huniform ε hε] with n hn
  have hna := hn a ⟨le_rfl, hab⟩
  have hnb := hn b ⟨hab, le_rfl⟩
  have hεa : ε ≤ -F a / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεb : ε ≤ F b / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hFnA : Fn n a < 0 := by
    have := (abs_lt.mp hna).2
    linarith
  have hFnB : 0 < Fn n b := by
    have := (abs_lt.mp hnb).1
    linarith
  have hzero : (0 : ℝ) ∈ Set.Icc (Fn n a) (Fn n b) :=
    ⟨hFnA.le, hFnB.le⟩
  rcases intermediate_value_Icc hab (hcontinuous n) hzero with ⟨x, hx, hxeq⟩
  exact ⟨x, hx, hxeq⟩

/-- A zero with positive derivative has arbitrarily small strict
sign-changing brackets. -/
theorem positiveDerivative_root_has_brackets
    (F : ℝ → ℝ) (r derivative : ℝ) (hroot : F r = 0)
    (hderivative : HasDerivAt F derivative r) (hpositive : 0 < derivative) :
    ∀ δ > 0, ∃ a b,
      r - δ < a ∧ a ≤ r ∧ r ≤ b ∧ b < r + δ ∧
        F a < 0 ∧ 0 < F b := by
  intro δ hδ
  have htarget : derivative / 2 < derivative := by linarith
  have hslopeRight : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      derivative / 2 < t⁻¹ * (F (r + t) - F r) := by
    simpa only [smul_eq_mul] using
      hderivative.tendsto_slope_zero_right.eventually
        (eventually_gt_nhds htarget)
  have hslopeLeft : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
      derivative / 2 < t⁻¹ * (F (r + t) - F r) := by
    simpa only [smul_eq_mul] using
      hderivative.tendsto_slope_zero_left.eventually
        (eventually_gt_nhds htarget)
  have hrightPos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t :=
    self_mem_nhdsWithin
  have hleftNeg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), t < 0 :=
    self_mem_nhdsWithin
  have hrightSmall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < δ :=
    (eventually_lt_nhds hδ).filter_mono inf_le_left
  have hleftSmall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), -δ < t :=
    (eventually_gt_nhds (neg_lt_zero.mpr hδ)).filter_mono inf_le_left
  obtain ⟨tr, ⟨htrSlope, htrPos⟩, htrSmall⟩ :=
    ((hslopeRight.and hrightPos).and hrightSmall).exists
  obtain ⟨tl, ⟨htlSlope, htlNeg⟩, htlSmall⟩ :=
    ((hslopeLeft.and hleftNeg).and hleftSmall).exists
  have hFb : 0 < F (r + tr) := by
    rw [hroot, sub_zero] at htrSlope
    by_contra hnot
    have hnonpos : F (r + tr) ≤ 0 := le_of_not_gt hnot
    have hmul : tr⁻¹ * F (r + tr) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr htrPos.le) hnonpos
    linarith
  have hFa : F (r + tl) < 0 := by
    rw [hroot, sub_zero] at htlSlope
    by_contra hnot
    have hnonneg : 0 ≤ F (r + tl) := le_of_not_gt hnot
    have hmul : tl⁻¹ * F (r + tl) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr htlNeg.le) hnonneg
    linarith
  refine ⟨r + tl, r + tr, ?_, ?_, ?_, ?_, hFa, hFb⟩ <;> linarith

/-- A local sign-changing zero transfers to nearby zeros under locally
uniform approximation.  The conclusion is deliberately phrased without a
choice of roots: for every requested neighborhood, all sufficiently fine
approximants have a zero in that neighborhood. -/
theorem signChangingRoot_transfer
    (F : ℝ → ℝ) (Fn : ℕ → ℝ → ℝ) (r : ℝ)
    (hbracket : ∀ δ > 0, ∃ a b,
      r - δ < a ∧ a ≤ r ∧ r ≤ b ∧ b < r + δ ∧
        F a < 0 ∧ 0 < F b)
    (hcontinuous : ∀ n, Continuous (Fn n))
    (huniform : ∀ δ > 0, ∀ ε > 0, Filter.Eventually
      (fun n ↦ ∀ x ∈ Set.Icc (r - δ) (r + δ),
        |Fn n x - F x| < ε) atTop) :
    ∀ δ > 0, Filter.Eventually
      (fun n ↦ ∃ x, |x - r| < δ ∧ Fn n x = 0) atTop := by
  intro δ hδ
  obtain ⟨a, b, hra, har, hrb, hbr, hFa, hFb⟩ := hbracket δ hδ
  have hab : a ≤ b := har.trans hrb
  have hsub : Set.Icc a b ⊆ Set.Icc (r - δ) (r + δ) := by
    intro x hx
    exact ⟨hra.le.trans hx.1, hx.2.trans hbr.le⟩
  have hu : ∀ ε > 0, Filter.Eventually
      (fun n ↦ ∀ x ∈ Set.Icc a b, |Fn n x - F x| < ε) atTop := by
    intro ε hε
    filter_upwards [huniform δ hδ ε hε] with n hn
    exact fun x hx ↦ hn x (hsub hx)
  filter_upwards [eventually_exists_root_of_uniform_approximation F Fn a b
    hab hFa hFb (fun n ↦ (hcontinuous n).continuousOn) hu] with n hn
  obtain ⟨x, hx, hzero⟩ := hn
  refine ⟨x, ?_, hzero⟩
  rw [abs_lt]
  constructor <;> linarith [hra.trans_le hx.1, hx.2.trans_lt hbr]

/-- Every simple zero of the limiting selection map is approximated by zeros
of locally uniformly convergent continuous finite-bin selection maps.  Both
orientations of the nonzero derivative are covered. -/
theorem simpleRoot_transfer
    (F : ℝ → ℝ) (Fn : ℕ → ℝ → ℝ) (r derivative : ℝ)
    (hroot : F r = 0) (hderivative : HasDerivAt F derivative r)
    (hderivative_ne : derivative ≠ 0)
    (hcontinuous : ∀ n, Continuous (Fn n))
    (huniform : ∀ δ > 0, ∀ ε > 0, Filter.Eventually
      (fun n ↦ ∀ x ∈ Set.Icc (r - δ) (r + δ),
        |Fn n x - F x| < ε) atTop) :
    ∀ δ > 0, Filter.Eventually
      (fun n ↦ ∃ x, |x - r| < δ ∧ Fn n x = 0) atTop := by
  rcases lt_or_gt_of_ne hderivative_ne with hnegative | hpositive
  · have hbracket := positiveDerivative_root_has_brackets
      (fun x ↦ -F x) r (-derivative) (by simp [hroot])
        hderivative.neg (neg_pos.mpr hnegative)
    have huniformNeg : ∀ δ > 0, ∀ ε > 0, Filter.Eventually
        (fun n ↦ ∀ x ∈ Set.Icc (r - δ) (r + δ),
          |(-Fn n x) - (-F x)| < ε) atTop := by
      intro δ hδ ε hε
      filter_upwards [huniform δ hδ ε hε] with n hn
      intro x hx
      simpa only [neg_sub_neg, abs_neg, abs_sub_comm] using hn x hx
    have htransfer := signChangingRoot_transfer
      (fun x ↦ -F x) (fun n x ↦ -Fn n x) r hbracket
        (fun n ↦ (hcontinuous n).neg) huniformNeg
    intro δ hδ
    filter_upwards [htransfer δ hδ] with n hn
    simpa only [neg_eq_zero] using hn
  · exact signChangingRoot_transfer F Fn r
      (positiveDerivative_root_has_brackets F r derivative hroot
        hderivative hpositive) hcontinuous huniform

theorem survivalProduct_pos (hazard : ℕ → ℝ) (ν c : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hh : ∀ j, 0 < hazard j) (j : ℕ) :
    0 < survivalProduct hazard ν c j := by
  unfold survivalProduct
  exact Finset.prod_pos fun l _ =>
    div_pos hν (add_pos hν (mul_pos hc (hh (l + 1))))

theorem finiteBinWeight_pos {K : ℕ}
    (hazard : ℕ → ℝ) (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c)
    (hh : ∀ j, 0 < hazard j) {j : ℕ} (hj : j ≤ K) :
    0 < finiteBinWeight K hazard ν c j := by
  unfold finiteBinWeight
  by_cases hjK : j < K
  · rw [if_pos hjK]
    exact survivalProduct_pos hazard ν c hν hc hh j
  · have hEq : j = K := Nat.le_antisymm hj (Nat.le_of_not_gt hjK)
    rw [if_neg hjK, if_pos hEq]
    exact div_pos
      (mul_pos (survivalProduct_pos hazard ν c hν hc hh (K - 1)) hν)
      (mul_pos hc (hh K))

theorem finiteBinNormalizer_pos {K : ℕ}
    (hazard : ℕ → ℝ) (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c)
    (hh : ∀ j, 0 < hazard j) :
    0 < finiteBinNormalizer K hazard ν c := by
  unfold finiteBinNormalizer
  rw [Finset.sum_range_succ]
  apply add_pos_of_nonneg_of_pos
  · exact Finset.sum_nonneg fun j hj =>
      (finiteBinWeight_pos hazard ν c hν hc hh
        (Nat.le_of_lt (Finset.mem_range.mp hj))).le
  · exact finiteBinWeight_pos hazard ν c hν hc hh le_rfl

/-- Explicit normalized stationary profile of the frozen finite-bin chain.
The interior weights are survival products and the terminal bin has the
manuscript's extra `ν / (c h_K)` tail factor. -/
theorem finite_bin_stationary_profile {K : ℕ} (hK : 1 ≤ K)
    (hazard : ℕ → ℝ) (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c)
    (hh : ∀ j, 0 < hazard j) :
    (∑ j ∈ Finset.range (K + 1),
      finiteBinStationaryMass K hazard ν c j) = 1 ∧
    (∀ j < K, finiteBinStationaryMass K hazard ν c j =
      finiteBinStationaryMass K hazard ν c 0 *
        survivalProduct hazard ν c j) ∧
    finiteBinStationaryMass K hazard ν c K =
      finiteBinStationaryMass K hazard ν c 0 *
        survivalProduct hazard ν c (K - 1) * ν / (c * hazard K) := by
  have hNorm := (finiteBinNormalizer_pos (K := K) hazard ν c hν hc hh).ne'
  have hKpos : 0 < K := hK
  have hZero : finiteBinWeight K hazard ν c 0 = 1 := by
    rw [finiteBinWeight, if_pos hKpos]
    simp [survivalProduct]
  have hInterior : ∀ j < K,
      finiteBinWeight K hazard ν c j = survivalProduct hazard ν c j := by
    intro j hj
    simp [finiteBinWeight, hj]
  have hTail : finiteBinWeight K hazard ν c K =
      survivalProduct hazard ν c (K - 1) * ν / (c * hazard K) := by
    simp [finiteBinWeight]
  constructor
  · unfold finiteBinStationaryMass
    rw [← Finset.sum_div]
    change finiteBinNormalizer K hazard ν c / finiteBinNormalizer K hazard ν c = 1
    exact div_self hNorm
  constructor
  · intro j hj
    unfold finiteBinStationaryMass
    rw [hInterior j hj, hZero]
    field_simp [hNorm]
  · unfold finiteBinStationaryMass
    rw [hTail, hZero]
    field_simp [hNorm]

end Renewal.FiniteBin
