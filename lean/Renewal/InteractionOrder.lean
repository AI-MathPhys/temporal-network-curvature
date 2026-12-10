import Mathlib

/-!
# Interaction-order contrast cutoff

Finite calculus for the root of
`m * δ * (1 + δ)^(m-1) = 1` and the elementary manuscript bound.
-/

namespace Renewal

/-- Relative-contrast coefficient for an `m`-body interaction. -/
noncomputable def interactionContrast (m : ℕ) (δ : ℝ) : ℝ :=
  (m : ℝ) * δ * (1 + δ) ^ (m - 1)

theorem continuous_interactionContrast (m : ℕ) :
    Continuous (interactionContrast m) := by
  unfold interactionContrast
  fun_prop

/-- The relative-contrast coefficient is strictly increasing on the
nonnegative half-line for every positive interaction order. -/
theorem interactionContrast_strictMonoOn
    (m : ℕ) (hm : 1 ≤ m) :
    StrictMonoOn (interactionContrast m) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hx0 : 0 ≤ x := hx
  have hxbase : 0 < 1 + x := by linarith
  have hxybase : 1 + x ≤ 1 + y := by linarith
  have hpowPos : 0 < (1 + x) ^ (m - 1) := pow_pos hxbase _
  have hpowLe : (1 + x) ^ (m - 1) ≤ (1 + y) ^ (m - 1) := by
    exact pow_le_pow_left₀ hxbase.le hxybase _
  calc
    interactionContrast m x = (m : ℝ) * x * (1 + x) ^ (m - 1) := rfl
    _ < (m : ℝ) * y * (1 + x) ^ (m - 1) := by
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hxy hmpos) hpowPos
    _ ≤ (m : ℝ) * y * (1 + y) ^ (m - 1) := by
      exact mul_le_mul_of_nonneg_left hpowLe (mul_nonneg hmpos.le hy)
    _ = interactionContrast m y := rfl

/-- For each `m ≥ 2` there is a unique positive contrast at which the
interaction coefficient equals one. -/
theorem exists_unique_interactionContrast_root
    (m : ℕ) (hm : 2 ≤ m) :
    ∃! δ : ℝ, 0 < δ ∧ interactionContrast m δ = 1 := by
  have hm1 : 1 ≤ m := hm.trans' (by norm_num)
  have hstrict := interactionContrast_strictMonoOn m hm1
  have hmreal : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow : (1 : ℝ) ≤ 2 ^ (m - 1) := one_le_pow₀ (by norm_num)
  have hone : (1 : ℝ) ≤ interactionContrast m 1 := by
    unfold interactionContrast
    norm_num
    nlinarith
  have htarget : (1 : ℝ) ∈ Set.Icc
      (interactionContrast m 0) (interactionContrast m 1) := by
    constructor
    · simp [interactionContrast]
    · exact hone
  obtain ⟨δ, hδmem, hδroot⟩ := intermediate_value_Icc
    (show (0 : ℝ) ≤ 1 by norm_num)
    (continuous_interactionContrast m).continuousOn htarget
  have hδpos : 0 < δ := by
    rcases hδmem.1.eq_or_lt with hδzero | hδpos
    · rw [← hδzero] at hδroot
      simp [interactionContrast] at hδroot
    · exact hδpos
  refine ⟨δ, ⟨hδpos, hδroot⟩, ?_⟩
  intro y hy
  apply hstrict.injOn
  · exact hy.1.le
  · exact hδpos.le
  · exact hy.2.trans hδroot.symm

/-- The canonical positive interaction-contrast root.  The irrelevant values
at orders zero and one are set to zero. -/
noncomputable def interactionContrastRoot (m : ℕ) : ℝ :=
  if hm : 2 ≤ m then
    Classical.choose (exists_unique_interactionContrast_root m hm)
  else 0

theorem interactionContrastRoot_spec (m : ℕ) (hm : 2 ≤ m) :
    0 < interactionContrastRoot m ∧
      interactionContrast m (interactionContrastRoot m) = 1 := by
  rw [interactionContrastRoot, dif_pos hm]
  exact (Classical.choose_spec (exists_unique_interactionContrast_root m hm)).1

theorem interactionContrastRoot_unique
    (m : ℕ) (hm : 2 ≤ m) (δ : ℝ)
    (hδ : 0 < δ) (hroot : interactionContrast m δ = 1) :
    δ = interactionContrastRoot m := by
  rw [interactionContrastRoot, dif_pos hm]
  exact (Classical.choose_spec (exists_unique_interactionContrast_root m hm)).2
    δ ⟨hδ, hroot⟩

/-- The number called `W(1)` in the manuscript exists and is the unique
positive solution of `w * exp w = 1`. -/
theorem exists_unique_lambertOne :
    ∃! w : ℝ, 0 < w ∧ w * Real.exp w = 1 := by
  have hstrict : StrictMonoOn (fun x : ℝ ↦ x * Real.exp x) (Set.Ici 0) := by
    intro x hx y hy hxy
    exact mul_lt_mul hxy (Real.exp_le_exp.mpr hxy.le) (Real.exp_pos x) hy
  have htarget : (1 : ℝ) ∈ Set.Icc
      ((0 : ℝ) * Real.exp 0) ((1 : ℝ) * Real.exp 1) := by
    constructor
    · norm_num
    · rw [one_mul]
      exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).le
  obtain ⟨w, hwmem, hw⟩ := intermediate_value_Icc
    (show (0 : ℝ) ≤ 1 by norm_num)
    (by fun_prop : ContinuousOn (fun x : ℝ ↦ x * Real.exp x) (Set.Icc 0 1))
    htarget
  have hwpos : 0 < w := by
    rcases hwmem.1.eq_or_lt with hwzero | hwpos
    · rw [← hwzero] at hw
      norm_num at hw
    · exact hwpos
  refine ⟨w, ⟨hwpos, hw⟩, ?_⟩
  intro y hy
  apply hstrict.injOn
  · exact hy.1.le
  · exact hwpos.le
  · exact hy.2.trans hw.symm

/-- The canonical intrinsic value `W(1)`. -/
noncomputable def lambertOne : ℝ :=
  Classical.choose exists_unique_lambertOne

theorem lambertOne_spec :
    0 < lambertOne ∧ lambertOne * Real.exp lambertOne = 1 :=
  (Classical.choose_spec exists_unique_lambertOne).1

theorem lambertOne_unique (w : ℝ) (hwpos : 0 < w)
    (hw : w * Real.exp w = 1) : w = lambertOne :=
  (Classical.choose_spec exists_unique_lambertOne).2 w ⟨hwpos, hw⟩

/-- The root is the exact threshold for strict contraction. -/
theorem interactionContrast_lt_one_iff_lt_root
    (m : ℕ) (hm : 2 ≤ m) (root δ : ℝ)
    (hrootPos : 0 < root) (hroot : interactionContrast m root = 1)
    (hδ : 0 ≤ δ) :
    interactionContrast m δ < 1 ↔ δ < root := by
  have hstrict := interactionContrast_strictMonoOn m (hm.trans' (by norm_num))
  rw [← hroot]
  exact hstrict.lt_iff_lt hδ hrootPos.le

/-- The manuscript's elementary sufficient contrast bound. -/
theorem interactionContrast_lt_one_of_le_one_div_three_mul
    (m : ℕ) (hm : 2 ≤ m) (δ : ℝ)
    (hδpos : 0 < δ) (hδbound : δ ≤ 1 / (3 * (m : ℝ))) :
    interactionContrast m δ < 1 := by
  have hmpos : 0 < (m : ℝ) := by positivity
  have hdenpos : 0 < 3 * (m : ℝ) := mul_pos (by norm_num) hmpos
  have hmδ : (m : ℝ) * δ ≤ 1 / 3 := by
    have := mul_le_mul_of_nonneg_left hδbound hmpos.le
    field_simp [hdenpos.ne'] at this ⊢
    nlinarith
  have hbase : 1 + δ ≤ Real.exp δ := by
    simpa [add_comm] using Real.add_one_le_exp δ
  have hpow : (1 + δ) ^ (m - 1) ≤ Real.exp ((m - 1 : ℕ) * δ) := by
    calc
      (1 + δ) ^ (m - 1) ≤ (Real.exp δ) ^ (m - 1) :=
        pow_le_pow_left₀ (by linarith) hbase _
      _ = Real.exp ((m - 1 : ℕ) * δ) := by
        rw [Real.exp_nat_mul]
  have hcastSub : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.sub_le m 1
  have hexpMono : Real.exp ((m - 1 : ℕ) * δ) ≤ Real.exp ((m : ℝ) * δ) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hcastSub hδpos.le
  have hexpOne : Real.exp ((m : ℝ) * δ) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (hmδ.trans (by norm_num))
  calc
    interactionContrast m δ = (m : ℝ) * δ * (1 + δ) ^ (m - 1) := rfl
    _ ≤ (m : ℝ) * δ * Real.exp ((m : ℝ) * δ) := by
      exact mul_le_mul_of_nonneg_left (hpow.trans hexpMono)
        (mul_nonneg hmpos.le hδpos.le)
    _ ≤ (1 / 3) * Real.exp 1 := by
      exact mul_le_mul hmδ hexpOne (Real.exp_pos _).le
        (by norm_num)
    _ < 1 := by
      nlinarith [Real.exp_one_lt_three]

/-- Relative hazard bounds reduce the model-level common/excess condition to
the scalar interaction contrast. -/
theorem relative_hazard_bounds_imply_common_excess_contraction
    (m : ℕ) (hm : 2 ≤ m) (δ hminus hplus ell : ℝ)
    (hδ : 0 ≤ δ) (hhminus : 0 < hminus) (hhplus : 0 ≤ hplus)
    (hhplusBound : hplus ≤ (1 + δ) * hminus)
    (hellBound : ell ≤ δ * hminus)
    (hcontrast : interactionContrast m δ < 1) :
    (m : ℝ) * ell * hplus ^ (m - 1) < hminus ^ m := by
  have hbase : 0 ≤ (1 + δ) * hminus :=
    mul_nonneg (by linarith) hhminus.le
  have hpow : hplus ^ (m - 1) ≤ ((1 + δ) * hminus) ^ (m - 1) :=
    pow_le_pow_left₀ hhplus hhplusBound _
  calc
    (m : ℝ) * ell * hplus ^ (m - 1)
        ≤ (m : ℝ) * (δ * hminus) * ((1 + δ) * hminus) ^ (m - 1) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hellBound (Nat.cast_nonneg m)
          · exact hpow
          · exact pow_nonneg hhplus _
          · exact mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hδ hhminus.le)
    _ = interactionContrast m δ * hminus ^ m := by
      have hmexp : hminus ^ m = hminus * hminus ^ (m - 1) := by
        calc
          hminus ^ m = hminus ^ ((m - 1) + 1) := by congr 1; omega
          _ = hminus ^ (m - 1) * hminus := pow_succ _ _
          _ = hminus * hminus ^ (m - 1) := mul_comm _ _
      rw [mul_pow]
      unfold interactionContrast
      rw [hmexp]
      ring
    _ < 1 * hminus ^ m :=
      mul_lt_mul_of_pos_right hcontrast (pow_pos hhminus m)
    _ = hminus ^ m := one_mul _

/-- Fixed scaled contrasts have the expected exponential high-order limit. -/
theorem tendsto_scaled_interactionContrast (c : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ interactionContrast (n + 2)
        (c / ((n + 2 : ℕ) : ℝ))) Filter.atTop
      (nhds (c * Real.exp c)) := by
  let g : ℕ → ℝ := fun n ↦ c / ((n + 2 : ℕ) : ℝ)
  have hratio : Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 1) :=
    tendsto_natCast_div_add_atTop 2
  have hng : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * g n)
      Filter.atTop (nhds c) := by
    have h := hratio.mul_const c
    have heq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 2) * c) =ᶠ[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) * g n) := by
      filter_upwards with n
      dsimp [g]
      push_cast
      ring
    simpa only [one_mul] using h.congr' heq
  have hg0 : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hbase := tendsto_const_div_atTop_nhds_zero_nat c
    have hshift := (Filter.tendsto_add_atTop_iff_nat
      (f := fun n : ℕ ↦ c / (n : ℝ)) 2).2 hbase
    simpa only [g, Nat.cast_add, Nat.cast_ofNat] using hshift
  have hpow : Filter.Tendsto
      (fun n : ℕ ↦ (1 + g n) ^ (n + 1)) Filter.atTop
      (nhds (Real.exp c)) := by
    have hn := Real.tendsto_one_add_pow_exp_of_tendsto hng
    have hbase : Filter.Tendsto (fun n : ℕ ↦ 1 + g n)
        Filter.atTop (nhds 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ))
          Filter.atTop (nhds 1)).add hg0
    have hmul := hn.mul hbase
    simpa only [pow_succ, mul_one] using hmul
  have hscaled := hpow.const_mul c
  apply hscaled.congr'
  filter_upwards with n
  have hnpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  unfold interactionContrast
  rw [show n + 2 - 1 = n + 1 by omega]
  dsimp [g]
  field_simp [hnpos.ne']

/-- High-order root asymptotics, with `w` characterized intrinsically by
`w * exp w = 1` (the manuscript's `W(1)`). -/
theorem interactionContrast_root_scaled_tendsto_lambert
    (root : ℕ → ℝ) (w : ℝ)
    (hrootPos : ∀ n, 0 < root n)
    (hroot : ∀ n,
      interactionContrast (n + 2) (root n) = 1)
    (hwPos : 0 < w) (hw : w * Real.exp w = 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * root n)
      Filter.atTop (nhds w) := by
  apply tendsto_order.2
  constructor
  · intro lower hlower
    let c : ℝ := (max lower 0 + w) / 2
    have hclower : lower < c := by
      dsimp [c]
      have hlemax : lower ≤ max lower 0 := le_max_left _ _
      have hmaxlt : max lower 0 < w := by
        rcases le_total lower 0 with h | h
        · rw [max_eq_right h]
          exact hwPos
        · rw [max_eq_left h]
          exact hlower
      linarith
    have hcpos : 0 < c := by
      dsimp [c]
      have : 0 ≤ max lower 0 := le_max_right _ _
      linarith
    have hclt : c < w := by
      dsimp [c]
      have hmaxlt : max lower 0 < w := by
        rcases le_total lower 0 with h | h
        · rw [max_eq_right h]
          exact hwPos
        · rw [max_eq_left h]
          exact hlower
      linarith
    have hcexp : c * Real.exp c < 1 := by
      rw [← hw]
      exact mul_lt_mul hclt (Real.exp_lt_exp.mpr hclt).le
        (Real.exp_pos c) hwPos.le
    have hevent := (tendsto_scaled_interactionContrast c).eventually
      (Iio_mem_nhds hcexp)
    filter_upwards [hevent] with n hn
    have hm : 2 ≤ n + 2 := by omega
    have hδnonneg : 0 ≤ c / ((n + 2 : ℕ) : ℝ) := by positivity
    have hbelow : c / ((n + 2 : ℕ) : ℝ) < root n :=
      (interactionContrast_lt_one_iff_lt_root (n + 2) hm (root n)
        (c / ((n + 2 : ℕ) : ℝ)) (hrootPos n) (hroot n) hδnonneg).mp hn
    have hnreal : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hcscaled : c < ((n + 2 : ℕ) : ℝ) * root n := by
      have hscaled : c < root n * ((n + 2 : ℕ) : ℝ) :=
        (div_lt_iff₀ hnreal).mp hbelow
      simpa [mul_comm] using hscaled
    exact hclower.trans hcscaled
  · intro upper hupper
    have hupperPos : 0 < upper := hwPos.trans hupper
    have huexp : 1 < upper * Real.exp upper := by
      rw [← hw]
      exact mul_lt_mul hupper (Real.exp_lt_exp.mpr hupper).le
        (Real.exp_pos w) hupperPos.le
    have hevent := (tendsto_scaled_interactionContrast upper).eventually
      (Ioi_mem_nhds huexp)
    filter_upwards [hevent] with n hn
    have hm : 2 ≤ n + 2 := by omega
    have hstrict := interactionContrast_strictMonoOn (n + 2)
      (show 1 ≤ n + 2 by omega)
    have hupperδ : 0 ≤ upper / ((n + 2 : ℕ) : ℝ) := by positivity
    have hrootlt : root n < upper / ((n + 2 : ℕ) : ℝ) := by
      apply hstrict.lt_iff_lt (hrootPos n).le hupperδ |>.mp
      rw [hroot n]
      exact hn
    have hnreal : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hscaled : root n * ((n + 2 : ℕ) : ℝ) < upper :=
      (lt_div_iff₀ hnreal).mp hrootlt
    simpa [mul_comm] using hscaled

/-- The canonical cutoff has the manuscript's Lambert asymptotic. -/
theorem tendsto_scaled_interactionContrastRoot :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * interactionContrastRoot (n + 2))
      Filter.atTop (nhds lambertOne) := by
  apply interactionContrast_root_scaled_tendsto_lambert
  · intro n
    exact (interactionContrastRoot_spec (n + 2) (by omega)).1
  · intro n
    exact (interactionContrastRoot_spec (n + 2) (by omega)).2
  · exact lambertOne_spec.1
  · exact lambertOne_spec.2

/-- The complete finite/algebraic interaction-order cutoff proposition:
canonical existence and uniqueness, reduction of the common/excess criterion,
the elementary sufficient bound, and the `W(1)` asymptotic. -/
theorem interaction_order_cutoff :
    (∀ m : ℕ, 2 ≤ m →
      0 < interactionContrastRoot m ∧
      interactionContrast m (interactionContrastRoot m) = 1 ∧
      ∀ x : ℝ, 0 < x → interactionContrast m x = 1 →
        x = interactionContrastRoot m) ∧
    (∀ (m : ℕ), 2 ≤ m →
      ∀ δ hminus hplus ell : ℝ,
        0 < δ → 0 < hminus → 0 ≤ hplus →
        hplus ≤ (1 + δ) * hminus → ell ≤ δ * hminus →
        δ < interactionContrastRoot m →
        (m : ℝ) * ell * hplus ^ (m - 1) < hminus ^ m) ∧
    (∀ (m : ℕ), 2 ≤ m → ∀ δ : ℝ,
      0 < δ → δ ≤ 1 / (3 * (m : ℝ)) →
        interactionContrast m δ < 1) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * interactionContrastRoot (n + 2))
      Filter.atTop (nhds lambertOne) := by
  refine ⟨?_, ?_, ?_, tendsto_scaled_interactionContrastRoot⟩
  · intro m hm
    refine ⟨(interactionContrastRoot_spec m hm).1,
      (interactionContrastRoot_spec m hm).2, ?_⟩
    intro x hx hroot
    exact interactionContrastRoot_unique m hm x hx hroot
  · intro m hm δ hminus hplus ell hδ hhminus hhplus hhplusBound hellBound hδroot
    have hcontrast : interactionContrast m δ < 1 :=
      (interactionContrast_lt_one_iff_lt_root m hm
        (interactionContrastRoot m) δ
        (interactionContrastRoot_spec m hm).1
        (interactionContrastRoot_spec m hm).2 hδ.le).2 hδroot
    exact relative_hazard_bounds_imply_common_excess_contraction
      m hm δ hminus hplus ell hδ.le hhminus hhplus
      hhplusBound hellBound hcontrast
  · intro m hm δ hδ hbound
    exact interactionContrast_lt_one_of_le_one_div_three_mul
      m hm δ hδ hbound

/-! ## Reset-aware refinement -/

/-- Reset-aware contrast coefficient, with reset sensitivity fraction
`theta` in the manuscript interval `[0,1]`. -/
noncomputable def resetAwareInteractionContrast
    (m : ℕ) (theta δ : ℝ) : ℝ :=
  (((m - 1 : ℕ) : ℝ) + theta) * δ * (1 + δ) ^ (m - 1)

theorem continuous_resetAwareInteractionContrast (m : ℕ) (theta : ℝ) :
    Continuous (resetAwareInteractionContrast m theta) := by
  unfold resetAwareInteractionContrast
  fun_prop

theorem resetAwareInteractionContrast_strictMonoOn
    (m : ℕ) (hm : 2 ≤ m) (theta : ℝ) (htheta : 0 ≤ theta) :
    StrictMonoOn (resetAwareInteractionContrast m theta) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hcoef : 0 < ((m - 1 : ℕ) : ℝ) + theta := by
    have hmSub : 0 < m - 1 := by omega
    have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hmSub
    linarith
  have hx0 : 0 ≤ x := hx
  have hxbase : 0 < 1 + x := by linarith
  have hpowPos : 0 < (1 + x) ^ (m - 1) := pow_pos hxbase _
  have hpowLe : (1 + x) ^ (m - 1) ≤ (1 + y) ^ (m - 1) :=
    pow_le_pow_left₀ hxbase.le (by linarith) _
  calc
    resetAwareInteractionContrast m theta x =
        (((m - 1 : ℕ) : ℝ) + theta) * x * (1 + x) ^ (m - 1) := rfl
    _ < (((m - 1 : ℕ) : ℝ) + theta) * y * (1 + x) ^ (m - 1) := by
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hxy hcoef) hpowPos
    _ ≤ (((m - 1 : ℕ) : ℝ) + theta) * y * (1 + y) ^ (m - 1) := by
      exact mul_le_mul_of_nonneg_left hpowLe (mul_nonneg hcoef.le hy)
    _ = resetAwareInteractionContrast m theta y := rfl

theorem exists_unique_resetAwareInteractionContrast_root
    (m : ℕ) (hm : 2 ≤ m) (theta : ℝ)
    (htheta0 : 0 ≤ theta) :
    ∃! δ : ℝ, 0 < δ ∧ resetAwareInteractionContrast m theta δ = 1 := by
  have hstrict := resetAwareInteractionContrast_strictMonoOn m hm theta htheta0
  have hcoef : 1 ≤ ((m - 1 : ℕ) : ℝ) + theta := by
    have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    linarith
  have hone : (1 : ℝ) ≤ resetAwareInteractionContrast m theta 1 := by
    unfold resetAwareInteractionContrast
    have hpow : (1 : ℝ) ≤ 2 ^ (m - 1) := one_le_pow₀ (by norm_num)
    norm_num
    nlinarith
  have htarget : (1 : ℝ) ∈ Set.Icc
      (resetAwareInteractionContrast m theta 0)
      (resetAwareInteractionContrast m theta 1) := by
    constructor
    · simp [resetAwareInteractionContrast]
    · exact hone
  obtain ⟨δ, hδmem, hδroot⟩ := intermediate_value_Icc
    (show (0 : ℝ) ≤ 1 by norm_num)
    (continuous_resetAwareInteractionContrast m theta).continuousOn htarget
  have hδpos : 0 < δ := by
    rcases hδmem.1.eq_or_lt with hδzero | hδpos
    · rw [← hδzero] at hδroot
      simp [resetAwareInteractionContrast] at hδroot
    · exact hδpos
  refine ⟨δ, ⟨hδpos, hδroot⟩, ?_⟩
  intro y hy
  apply hstrict.injOn
  · exact hy.1.le
  · exact hδpos.le
  · exact hy.2.trans hδroot.symm

noncomputable def resetAwareInteractionContrastRoot
    (m : ℕ) (theta : ℝ) : ℝ :=
  if hm : 2 ≤ m then
    if ht0 : 0 ≤ theta then
      if _ht1 : theta ≤ 1 then
        Classical.choose
          (exists_unique_resetAwareInteractionContrast_root m hm theta ht0)
      else 0
    else 0
  else 0

theorem resetAwareInteractionContrastRoot_spec
    (m : ℕ) (hm : 2 ≤ m) (theta : ℝ)
    (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ 1) :
    0 < resetAwareInteractionContrastRoot m theta ∧
      resetAwareInteractionContrast m theta
        (resetAwareInteractionContrastRoot m theta) = 1 := by
  rw [resetAwareInteractionContrastRoot, dif_pos hm,
    dif_pos htheta0, dif_pos htheta1]
  exact (Classical.choose_spec
    (exists_unique_resetAwareInteractionContrast_root
      m hm theta htheta0)).1

theorem resetAwareInteractionContrastRoot_unique
    (m : ℕ) (hm : 2 ≤ m) (theta : ℝ)
    (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hroot : resetAwareInteractionContrast m theta δ = 1) :
    δ = resetAwareInteractionContrastRoot m theta := by
  rw [resetAwareInteractionContrastRoot, dif_pos hm,
    dif_pos htheta0, dif_pos htheta1]
  exact (Classical.choose_spec
    (exists_unique_resetAwareInteractionContrast_root
      m hm theta htheta0)).2 δ ⟨hδ, hroot⟩

theorem resetAwareInteractionContrast_lt_one_iff_lt_root
    (m : ℕ) (hm : 2 ≤ m) (theta root δ : ℝ)
    (htheta : 0 ≤ theta) (hrootPos : 0 < root)
    (hroot : resetAwareInteractionContrast m theta root = 1)
    (hδ : 0 ≤ δ) :
    resetAwareInteractionContrast m theta δ < 1 ↔ δ < root := by
  have hstrict := resetAwareInteractionContrast_strictMonoOn m hm theta htheta
  rw [← hroot]
  exact hstrict.lt_iff_lt hδ hrootPos.le

theorem resetAwareInteractionContrast_lt_one_of_simple_bound
    (m : ℕ) (hm : 2 ≤ m) (theta δ : ℝ)
    (htheta0 : 0 ≤ theta) (_htheta1 : theta ≤ 1)
    (hδpos : 0 < δ)
    (hδbound : δ ≤ 1 / (3 * (((m - 1 : ℕ) : ℝ) + theta))) :
    resetAwareInteractionContrast m theta δ < 1 := by
  have hcoef : 0 < ((m - 1 : ℕ) : ℝ) + theta := by
    have hmSub : 0 < m - 1 := by omega
    have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hmSub
    linarith
  have hcoefδ : (((m - 1 : ℕ) : ℝ) + theta) * δ ≤ 1 / 3 := by
    have h := mul_le_mul_of_nonneg_left hδbound hcoef.le
    field_simp [hcoef.ne'] at h ⊢
    nlinarith
  have hbase : 1 + δ ≤ Real.exp δ := by
    simpa [add_comm] using Real.add_one_le_exp δ
  have hpow : (1 + δ) ^ (m - 1) ≤ Real.exp ((m - 1 : ℕ) * δ) := by
    calc
      (1 + δ) ^ (m - 1) ≤ (Real.exp δ) ^ (m - 1) :=
        pow_le_pow_left₀ (by linarith) hbase _
      _ = Real.exp ((m - 1 : ℕ) * δ) := by rw [Real.exp_nat_mul]
  have hsubcoef : ((m - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) + theta := by
    linarith
  have hexpArg : ((m - 1 : ℕ) : ℝ) * δ ≤ 1 := by
    have := (mul_le_mul_of_nonneg_right hsubcoef hδpos.le).trans hcoefδ
    linarith
  calc
    resetAwareInteractionContrast m theta δ =
        (((m - 1 : ℕ) : ℝ) + theta) * δ * (1 + δ) ^ (m - 1) := rfl
    _ ≤ (((m - 1 : ℕ) : ℝ) + theta) * δ *
        Real.exp ((m - 1 : ℕ) * δ) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hcoef.le hδpos.le)
    _ ≤ (1 / 3) * Real.exp 1 := by
      exact mul_le_mul hcoefδ (Real.exp_le_exp.mpr hexpArg)
        (Real.exp_pos _).le (by norm_num)
    _ < 1 := by nlinarith [Real.exp_one_lt_three]

/-- The three reset-aware relative bounds imply the manuscript's sharpened
common/excess contraction inequality whenever the scalar contrast is below
one. -/
theorem resetAware_relative_hazard_bounds_imply_contraction
    (m : ℕ) (hm : 2 ≤ m) (theta δ hminus hplus ell chi : ℝ)
    (htheta : 0 ≤ theta) (hδ : 0 ≤ δ)
    (hhminus : 0 < hminus) (hhplus : 0 ≤ hplus)
    (hhplusBound : hplus ≤ (1 + δ) * hminus)
    (hellBound : ell ≤ δ * hminus)
    (hchiBound : chi ≤ theta * δ * hminus)
    (hcontrast : resetAwareInteractionContrast m theta δ < 1) :
    (((m - 1 : ℕ) : ℝ) * ell + chi) * hplus ^ (m - 1) <
      hminus ^ m := by
  have hmSub : 0 ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcoefficient : ((m - 1 : ℕ) : ℝ) * ell + chi ≤
      (((m - 1 : ℕ) : ℝ) + theta) * δ * hminus := by
    have hellScaled := mul_le_mul_of_nonneg_left hellBound hmSub
    calc
      ((m - 1 : ℕ) : ℝ) * ell + chi ≤
          ((m - 1 : ℕ) : ℝ) * (δ * hminus) + theta * δ * hminus :=
        add_le_add hellScaled hchiBound
      _ = (((m - 1 : ℕ) : ℝ) + theta) * δ * hminus := by ring
  have hpow : hplus ^ (m - 1) ≤ ((1 + δ) * hminus) ^ (m - 1) :=
    pow_le_pow_left₀ hhplus hhplusBound _
  have hcoefNonneg : 0 ≤ (((m - 1 : ℕ) : ℝ) + theta) * δ * hminus :=
    mul_nonneg (mul_nonneg (add_nonneg hmSub htheta) hδ) hhminus.le
  have hmexp : hminus ^ m = hminus * hminus ^ (m - 1) := by
    calc
      hminus ^ m = hminus ^ ((m - 1) + 1) := by congr 1; omega
      _ = hminus ^ (m - 1) * hminus := pow_succ _ _
      _ = hminus * hminus ^ (m - 1) := mul_comm _ _
  calc
    (((m - 1 : ℕ) : ℝ) * ell + chi) * hplus ^ (m - 1) ≤
        ((((m - 1 : ℕ) : ℝ) + theta) * δ * hminus) *
          ((1 + δ) * hminus) ^ (m - 1) := by
      exact mul_le_mul hcoefficient hpow (pow_nonneg hhplus _)
        hcoefNonneg
    _ = resetAwareInteractionContrast m theta δ * hminus ^ m := by
      rw [mul_pow, hmexp]
      unfold resetAwareInteractionContrast
      ring
    _ < 1 * hminus ^ m :=
      mul_lt_mul_of_pos_right hcontrast (pow_pos hhminus m)
    _ = hminus ^ m := one_mul _

theorem tendsto_scaled_resetAwareInteractionContrast (theta c : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ resetAwareInteractionContrast (n + 2) theta
        (c / ((n + 2 : ℕ) : ℝ)))
      Filter.atTop (nhds (c * Real.exp c)) := by
  have hzeroBase := tendsto_const_div_atTop_nhds_zero_nat (1 - theta)
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦ (1 - theta) / ((n + 2 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hshift := (Filter.tendsto_add_atTop_iff_nat
      (f := fun n : ℕ ↦ (1 - theta) / (n : ℝ)) 2).2 hzeroBase
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hshift
  have hratio : Filter.Tendsto
      (fun n : ℕ ↦ (((n + 2 - 1 : ℕ) : ℝ) + theta) /
        ((n + 2 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds : Filter.Tendsto
      (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1)).sub hzero
    have h' : Filter.Tendsto
        (fun n : ℕ ↦ 1 - (1 - theta) / ((n + 2 : ℕ) : ℝ))
        Filter.atTop (nhds 1) := by simpa only [sub_zero] using h
    apply h'.congr'
    filter_upwards with n
    rw [show n + 2 - 1 = n + 1 by omega]
    push_cast
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp [hn.ne']
    ring
  have hproduct := hratio.mul (tendsto_scaled_interactionContrast c)
  have hproduct' : Filter.Tendsto
      (fun n : ℕ ↦ (((n + 2 - 1 : ℕ) : ℝ) + theta) /
        ((n + 2 : ℕ) : ℝ) * interactionContrast (n + 2)
          (c / ((n + 2 : ℕ) : ℝ)))
      Filter.atTop (nhds (c * Real.exp c)) := by
    simpa only [one_mul] using hproduct
  apply hproduct'.congr'
  filter_upwards with n
  unfold resetAwareInteractionContrast interactionContrast
  rw [show n + 2 - 1 = n + 1 by omega]
  have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  field_simp [hn.ne']

theorem resetAwareInteractionContrast_root_scaled_tendsto_lambert
    (root : ℕ → ℝ) (theta w : ℝ)
    (htheta : 0 ≤ theta)
    (hrootPos : ∀ n, 0 < root n)
    (hroot : ∀ n,
      resetAwareInteractionContrast (n + 2) theta (root n) = 1)
    (hwPos : 0 < w) (hw : w * Real.exp w = 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * root n)
      Filter.atTop (nhds w) := by
  apply tendsto_order.2
  constructor
  · intro lower hlower
    let c : ℝ := (max lower 0 + w) / 2
    have hclower : lower < c := by
      dsimp [c]
      have hlemax : lower ≤ max lower 0 := le_max_left _ _
      have hmaxlt : max lower 0 < w := by
        rcases le_total lower 0 with h | h
        · rw [max_eq_right h]
          exact hwPos
        · rw [max_eq_left h]
          exact hlower
      linarith
    have hcpos : 0 < c := by
      dsimp [c]
      have : 0 ≤ max lower 0 := le_max_right _ _
      linarith
    have hclt : c < w := by
      dsimp [c]
      have hmaxlt : max lower 0 < w := by
        rcases le_total lower 0 with h | h
        · rw [max_eq_right h]
          exact hwPos
        · rw [max_eq_left h]
          exact hlower
      linarith
    have hcexp : c * Real.exp c < 1 := by
      rw [← hw]
      exact mul_lt_mul hclt (Real.exp_lt_exp.mpr hclt).le
        (Real.exp_pos c) hwPos.le
    have hevent := (tendsto_scaled_resetAwareInteractionContrast theta c).eventually
      (Iio_mem_nhds hcexp)
    filter_upwards [hevent] with n hn
    have hm : 2 ≤ n + 2 := by omega
    have hδnonneg : 0 ≤ c / ((n + 2 : ℕ) : ℝ) := by positivity
    have hbelow : c / ((n + 2 : ℕ) : ℝ) < root n :=
      (resetAwareInteractionContrast_lt_one_iff_lt_root
        (n + 2) hm theta (root n) (c / ((n + 2 : ℕ) : ℝ))
        htheta (hrootPos n) (hroot n) hδnonneg).mp hn
    have hnreal : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hscaled : c < root n * ((n + 2 : ℕ) : ℝ) :=
      (div_lt_iff₀ hnreal).mp hbelow
    exact hclower.trans (by simpa [mul_comm] using hscaled)
  · intro upper hupper
    have hupperPos : 0 < upper := hwPos.trans hupper
    have huexp : 1 < upper * Real.exp upper := by
      rw [← hw]
      exact mul_lt_mul hupper (Real.exp_lt_exp.mpr hupper).le
        (Real.exp_pos w) hupperPos.le
    have hevent := (tendsto_scaled_resetAwareInteractionContrast theta upper).eventually
      (Ioi_mem_nhds huexp)
    filter_upwards [hevent] with n hn
    have hm : 2 ≤ n + 2 := by omega
    have hstrict := resetAwareInteractionContrast_strictMonoOn
      (n + 2) hm theta htheta
    have hupperδ : 0 ≤ upper / ((n + 2 : ℕ) : ℝ) := by positivity
    have hrootlt : root n < upper / ((n + 2 : ℕ) : ℝ) := by
      apply (hstrict.lt_iff_lt (hrootPos n).le hupperδ).mp
      rw [hroot n]
      exact hn
    have hnreal : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hscaled : root n * ((n + 2 : ℕ) : ℝ) < upper :=
      (lt_div_iff₀ hnreal).mp hrootlt
    simpa [mul_comm] using hscaled

theorem tendsto_scaled_resetAwareInteractionContrastRoot
    (theta : ℝ) (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) *
        resetAwareInteractionContrastRoot (n + 2) theta)
      Filter.atTop (nhds lambertOne) := by
  apply resetAwareInteractionContrast_root_scaled_tendsto_lambert
  · exact htheta0
  · intro n
    exact (resetAwareInteractionContrastRoot_spec
      (n + 2) (by omega) theta htheta0 htheta1).1
  · intro n
    exact (resetAwareInteractionContrastRoot_spec
      (n + 2) (by omega) theta htheta0 htheta1).2
  · exact lambertOne_spec.1
  · exact lambertOne_spec.2

theorem interactionContrastRoot_lt_resetAwareInteractionContrastRoot
    (m : ℕ) (hm : 2 ≤ m) (theta : ℝ)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1) :
    interactionContrastRoot m < resetAwareInteractionContrastRoot m theta := by
  have hcoeflt : ((m - 1 : ℕ) : ℝ) + theta < (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    norm_num
    linarith
  have hrpos := (interactionContrastRoot_spec m hm).1
  have hfactor : 0 < interactionContrastRoot m *
      (1 + interactionContrastRoot m) ^ (m - 1) := by positivity
  have hresetlt : resetAwareInteractionContrast m theta
      (interactionContrastRoot m) < 1 := by
    calc
      resetAwareInteractionContrast m theta (interactionContrastRoot m) =
          (((m - 1 : ℕ) : ℝ) + theta) *
            (interactionContrastRoot m *
              (1 + interactionContrastRoot m) ^ (m - 1)) := by
        unfold resetAwareInteractionContrast
        ring
      _ < (m : ℝ) * (interactionContrastRoot m *
          (1 + interactionContrastRoot m) ^ (m - 1)) :=
        mul_lt_mul_of_pos_right hcoeflt hfactor
      _ = interactionContrast m (interactionContrastRoot m) := by
        unfold interactionContrast
        ring
      _ = 1 := (interactionContrastRoot_spec m hm).2
  exact (resetAwareInteractionContrast_lt_one_iff_lt_root
    m hm theta (resetAwareInteractionContrastRoot m theta)
    (interactionContrastRoot m) htheta0
    (resetAwareInteractionContrastRoot_spec m hm theta htheta0 htheta1.le).1
    (resetAwareInteractionContrastRoot_spec m hm theta htheta0 htheta1.le).2
    hrpos.le).mp hresetlt

/-- Complete reset-aware interaction-order cutoff from the manuscript. -/
theorem reset_aware_interaction_order_cutoff
    (theta : ℝ) (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ 1) :
    (∀ m : ℕ, 2 ≤ m →
      0 < resetAwareInteractionContrastRoot m theta ∧
      resetAwareInteractionContrast m theta
        (resetAwareInteractionContrastRoot m theta) = 1 ∧
      ∀ x : ℝ, 0 < x →
        resetAwareInteractionContrast m theta x = 1 →
        x = resetAwareInteractionContrastRoot m theta) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ δ : ℝ, 0 < δ →
      (resetAwareInteractionContrast m theta δ < 1 ↔
        δ < resetAwareInteractionContrastRoot m theta)) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ δ : ℝ, 0 < δ →
      δ ≤ 1 / (3 * (((m - 1 : ℕ) : ℝ) + theta)) →
        resetAwareInteractionContrast m theta δ < 1) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) *
        resetAwareInteractionContrastRoot (n + 2) theta)
      Filter.atTop (nhds lambertOne) ∧
    (theta < 1 → ∀ m : ℕ, 2 ≤ m →
      interactionContrastRoot m < resetAwareInteractionContrastRoot m theta) := by
  refine ⟨?_, ?_, ?_,
    tendsto_scaled_resetAwareInteractionContrastRoot theta htheta0 htheta1, ?_⟩
  · intro m hm
    refine ⟨(resetAwareInteractionContrastRoot_spec
      m hm theta htheta0 htheta1).1,
      (resetAwareInteractionContrastRoot_spec
        m hm theta htheta0 htheta1).2, ?_⟩
    intro x hx hroot
    exact resetAwareInteractionContrastRoot_unique
      m hm theta htheta0 htheta1 x hx hroot
  · intro m hm δ hδ
    exact resetAwareInteractionContrast_lt_one_iff_lt_root
      m hm theta (resetAwareInteractionContrastRoot m theta) δ htheta0
      (resetAwareInteractionContrastRoot_spec m hm theta htheta0 htheta1).1
      (resetAwareInteractionContrastRoot_spec m hm theta htheta0 htheta1).2 hδ.le
  · intro m hm δ hδ hbound
    exact resetAwareInteractionContrast_lt_one_of_simple_bound
      m hm theta δ htheta0 htheta1 hδ hbound
  · intro htheta m hm
    exact interactionContrastRoot_lt_resetAwareInteractionContrastRoot
      m hm theta htheta0 htheta

end Renewal
