import Renewal.HazardFamilies

/-!
# Balanced two-component hyperexponential calculus

This file develops the one-dimensional calculus behind the reset-aware
constant in Proposition `prop:balanced-hyp-reset` of the manuscript.
-/

namespace Renewal

open AgePDE Set

/-- Hazard of the equal mixture of exponentials with rates `mu` and
`mu + Delta`. -/
noncomputable def balancedHyperexponentialHazard
    (mu Delta age : ℝ) : ℝ :=
  mu + Delta / (1 + Real.exp (Delta * age))

/-- Derivative of the balanced hyperexponential hazard. -/
noncomputable def balancedHyperexponentialHazardDeriv
    (Delta age : ℝ) : ℝ :=
  -(Delta ^ 2 * Real.exp (Delta * age) /
    (1 + Real.exp (Delta * age)) ^ 2)

theorem balancedHyperexponentialHazard_hasDerivAt
    (mu Delta age : ℝ) :
    HasDerivAt (balancedHyperexponentialHazard mu Delta)
      (balancedHyperexponentialHazardDeriv Delta age) age := by
  have hexp :
      HasDerivAt (fun x : ℝ ↦ Real.exp (Delta * x))
        (Delta * Real.exp (Delta * age)) age := by
    convert (Real.hasDerivAt_exp (Delta * age)).comp age
      ((hasDerivAt_id age).const_mul Delta) using 1
    ring
  have hden : 1 + Real.exp (Delta * age) ≠ 0 := by positivity
  have hdenDeriv :
      HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (Delta * x))
        (Delta * Real.exp (Delta * age)) age := by
    convert (hasDerivAt_const age 1).add hexp using 1
    ring
  have hquot :
      HasDerivAt (fun x : ℝ ↦ Delta / (1 + Real.exp (Delta * x)))
        (-(Delta ^ 2 * Real.exp (Delta * age) /
          (1 + Real.exp (Delta * age)) ^ 2)) age := by
    convert (hasDerivAt_const age Delta).div hdenDeriv hden using 1
    dsimp
    ring
  unfold balancedHyperexponentialHazard
    balancedHyperexponentialHazardDeriv
  simpa only [Pi.add_apply, zero_add] using
    (hasDerivAt_const age mu).add hquot

theorem balancedHyperexponentialHazard_range
    (mu Delta age : ℝ) (hDelta : 0 ≤ Delta) (hage : 0 ≤ age) :
    balancedHyperexponentialHazard mu Delta age ∈
      Set.Icc mu (mu + Delta / 2) := by
  have hexpOne : 1 ≤ Real.exp (Delta * age) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hDelta hage)
  have hdenPos : 0 < 1 + Real.exp (Delta * age) := by positivity
  constructor
  · unfold balancedHyperexponentialHazard
    exact le_add_of_nonneg_right (div_nonneg hDelta hdenPos.le)
  · unfold balancedHyperexponentialHazard
    gcongr
    nlinarith

theorem balancedHyperexponentialHazard_oscillation
    (mu Delta a b : ℝ) (hDelta : 0 ≤ Delta)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |balancedHyperexponentialHazard mu Delta a -
      balancedHyperexponentialHazard mu Delta b| ≤ Delta / 2 := by
  have hA := balancedHyperexponentialHazard_range mu Delta a hDelta ha
  have hB := balancedHyperexponentialHazard_range mu Delta b hDelta hb
  rcases hA with ⟨hAlow, hAhigh⟩
  rcases hB with ⟨hBlow, hBhigh⟩
  rw [abs_le]
  constructor <;> linarith

theorem abs_balancedHyperexponentialHazardDeriv_le
    (Delta age : ℝ) :
    |balancedHyperexponentialHazardDeriv Delta age| ≤ Delta ^ 2 / 4 := by
  let y := Real.exp (Delta * age)
  have hy : 0 < y := Real.exp_pos _
  have hden : 0 < (1 + y) ^ 2 := sq_pos_of_pos (by positivity)
  have hquad : 4 * y ≤ (1 + y) ^ 2 := by nlinarith [sq_nonneg (y - 1)]
  unfold balancedHyperexponentialHazardDeriv
  rw [abs_neg, abs_div, abs_mul, abs_sq, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : 0 < (1 + Real.exp (Delta * age)) ^ 2)]
  change Delta ^ 2 * y / (1 + y) ^ 2 ≤ Delta ^ 2 / 4
  apply (div_le_iff₀ hden).2
  nlinarith [sq_nonneg Delta]

theorem balancedHyperexponentialHazard_metricModulus
    (mu Delta : ℝ) (hDelta : 0 < Delta) :
    HazardMetricLipschitzOnNonneg (Delta / 2) (Delta / 2)
      (balancedHyperexponentialHazard mu Delta) := by
  have heta : 0 < Delta / 2 := by positivity
  have hlip : ∀ a ∈ Set.Ici (0 : ℝ), ∀ b ∈ Set.Ici (0 : ℝ),
      |balancedHyperexponentialHazard mu Delta a -
        balancedHyperexponentialHazard mu Delta b| ≤
          Delta ^ 2 / 4 * |a - b| := by
    intro a ha b hb
    rcases le_total a b with hab | hba
    · simpa only [Real.norm_eq_abs, abs_sub_comm] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := Set.Icc a b)
          (f := balancedHyperexponentialHazard mu Delta)
          (f' := balancedHyperexponentialHazardDeriv Delta)
          (fun x _ ↦
            (balancedHyperexponentialHazard_hasDerivAt mu Delta x).hasDerivWithinAt)
          (fun x _ ↦ by
            rw [Real.norm_eq_abs]
            exact abs_balancedHyperexponentialHazardDeriv_le Delta x)
          (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    · rw [abs_sub_comm
        (balancedHyperexponentialHazard mu Delta a),
        abs_sub_comm a]
      simpa only [Real.norm_eq_abs, abs_sub_comm] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := Set.Icc b a)
          (f := balancedHyperexponentialHazard mu Delta)
          (f' := balancedHyperexponentialHazardDeriv Delta)
          (fun x _ ↦
            (balancedHyperexponentialHazard_hasDerivAt mu Delta x).hasDerivWithinAt)
          (fun x _ ↦ by
            rw [Real.norm_eq_abs]
            exact abs_balancedHyperexponentialHazardDeriv_le Delta x)
          (convex_Icc b a) ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩
  have hosc : ∀ a ∈ Set.Ici (0 : ℝ), ∀ b ∈ Set.Ici (0 : ℝ),
      |balancedHyperexponentialHazard mu Delta a -
        balancedHyperexponentialHazard mu Delta b| ≤ Delta / 2 := by
    intro a ha b hb
    exact balancedHyperexponentialHazard_oscillation mu Delta a b
      hDelta.le ha hb
  have hmetric :=
    hazardMetricLipschitzOnNonneg_of_lipschitz_and_oscillation
      (Delta / 2) (Delta ^ 2 / 4) (Delta / 2)
      (balancedHyperexponentialHazard mu Delta) heta hlip hosc
  have hratio : Delta ^ 2 / 4 / (Delta / 2) = Delta / 2 := by
    field_simp [hDelta.ne']
    norm_num
  simpa only [hratio, max_self] using hmetric

/-- Scalar equation defining the balanced hyperexponential optimum. -/
noncomputable def balancedHyperexponentialRootFunction (x : ℝ) : ℝ :=
  x * Real.tanh (x / 2)

theorem continuous_balancedHyperexponentialRootFunction :
    Continuous balancedHyperexponentialRootFunction := by
  have htanh : Continuous Real.tanh := by
    rw [show Real.tanh =
        fun x : ℝ ↦ Real.sinh x / Real.cosh x by
      funext x
      exact Real.tanh_eq_sinh_div_cosh x]
    exact Real.continuous_sinh.div Real.continuous_cosh
      (fun x ↦ (Real.cosh_pos x).ne')
  exact continuous_id.mul (htanh.comp (continuous_id.div_const 2))

theorem strictMono_tanh : StrictMono Real.tanh := by
  have htanh : Continuous Real.tanh := by
    rw [show Real.tanh =
        fun x : ℝ ↦ Real.sinh x / Real.cosh x by
      funext x
      exact Real.tanh_eq_sinh_div_cosh x]
    exact Real.continuous_sinh.div Real.continuous_cosh
      (fun x ↦ (Real.cosh_pos x).ne')
  rcases htanh.strictMono_of_inj Real.tanh_injective with hmono | hanti
  · exact hmono
  · have hpositive : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
    have hnegative : Real.tanh 1 < 0 := by
      simpa using hanti zero_lt_one
    linarith

theorem strictMonoOn_balancedHyperexponentialRootFunction :
    StrictMonoOn balancedHyperexponentialRootFunction (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have htanhxy : Real.tanh (x / 2) < Real.tanh (y / 2) :=
    strictMono_tanh (by linarith)
  have htanhx : 0 ≤ Real.tanh (x / 2) := by
    rw [← Real.tanh_zero]
    exact strictMono_tanh.monotone (by linarith)
  have htanhy : 0 < Real.tanh (y / 2) := by
    rw [← Real.tanh_zero]
    exact strictMono_tanh (by linarith)
  unfold balancedHyperexponentialRootFunction
  calc
    x * Real.tanh (x / 2) ≤ x * Real.tanh (y / 2) :=
      mul_le_mul_of_nonneg_left htanhxy.le hx0
    _ < y * Real.tanh (y / 2) :=
      mul_lt_mul_of_pos_right hxy htanhy

theorem balancedHyperexponentialRootFunction_zero :
    balancedHyperexponentialRootFunction 0 = 0 := by
  simp [balancedHyperexponentialRootFunction]

theorem one_lt_balancedHyperexponentialRootFunction_two :
    1 < balancedHyperexponentialRootFunction 2 := by
  have hexp : 3 < Real.exp 2 := by
    nlinarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  rw [balancedHyperexponentialRootFunction]
  norm_num
  rw [Real.tanh_eq]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hneg : Real.exp (-1) = (Real.exp 1)⁻¹ := by
    rw [Real.exp_neg]
  rw [hneg]
  have hE : 3 < (Real.exp 1) ^ 2 := by
    calc
      3 < Real.exp 2 := hexp
      _ = (Real.exp 1) ^ 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        ring
  have hden : 0 < Real.exp 1 + (Real.exp 1)⁻¹ := by positivity
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hden).2
  have hmul := hE
  field_simp [hpos.ne'] at hmul ⊢
  nlinarith

theorem exists_balancedHyperexponentialRoot :
    ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) 2 ∧
      balancedHyperexponentialRootFunction x = 1 := by
  have hcont : ContinuousOn balancedHyperexponentialRootFunction
      (Set.Icc (0 : ℝ) 2) :=
    continuous_balancedHyperexponentialRootFunction.continuousOn
  have hone :
      (1 : ℝ) ∈ Set.Icc
        (balancedHyperexponentialRootFunction 0)
        (balancedHyperexponentialRootFunction 2) := by
    constructor
    · rw [balancedHyperexponentialRootFunction_zero]
      norm_num
    · exact one_lt_balancedHyperexponentialRootFunction_two.le
  obtain ⟨x, hx, hxeq⟩ :=
    (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hcont) hone
  exact ⟨x, hx, hxeq⟩

/-- The unique positive solution of `x * tanh (x/2) = 1`. -/
noncomputable def balancedHyperexponentialRoot : ℝ :=
  Classical.choose exists_balancedHyperexponentialRoot

theorem balancedHyperexponentialRoot_spec :
    balancedHyperexponentialRoot ∈ Set.Ioo (0 : ℝ) 2 ∧
      balancedHyperexponentialRootFunction
        balancedHyperexponentialRoot = 1 := by
  have hchosen := Classical.choose_spec exists_balancedHyperexponentialRoot
  have hpos : 0 < Classical.choose exists_balancedHyperexponentialRoot := by
    by_contra hnot
    have hz : Classical.choose exists_balancedHyperexponentialRoot = 0 := le_antisymm
      (le_of_not_gt hnot) hchosen.1.1
    rw [hz, balancedHyperexponentialRootFunction_zero] at hchosen
    norm_num at hchosen
  have hlt : Classical.choose exists_balancedHyperexponentialRoot < 2 := by
    by_contra hnot
    have hz : Classical.choose exists_balancedHyperexponentialRoot = 2 := le_antisymm
      hchosen.1.2 (le_of_not_gt hnot)
    rw [hz] at hchosen
    exact (ne_of_gt one_lt_balancedHyperexponentialRootFunction_two)
      hchosen.2
  simpa only [balancedHyperexponentialRoot] using
    ⟨⟨hpos, hlt⟩, hchosen.2⟩

theorem balancedHyperexponentialRoot_unique
    {x : ℝ} (hx : 0 < x)
    (hroot : balancedHyperexponentialRootFunction x = 1) :
    x = balancedHyperexponentialRoot := by
  apply (strictMonoOn_balancedHyperexponentialRootFunction.injOn
    (show x ∈ Set.Ici 0 by exact hx.le)
    (show balancedHyperexponentialRoot ∈ Set.Ici 0 by
      exact balancedHyperexponentialRoot_spec.1.1.le))
  rw [hroot, balancedHyperexponentialRoot_spec.2]

/-- Exact reset-gain coefficient for the balanced two-component mixture. -/
noncomputable def balancedHyperexponentialTheta : ℝ :=
  balancedHyperexponentialRoot /
    (4 * Real.cosh (balancedHyperexponentialRoot / 2) ^ 2)

theorem balancedHyperexponentialTheta_pos_lt_half :
    0 < balancedHyperexponentialTheta ∧
      balancedHyperexponentialTheta < 1 / 2 := by
  have hx := balancedHyperexponentialRoot_spec.1
  have hcosh : 1 ≤ Real.cosh (balancedHyperexponentialRoot / 2) := by
    exact Real.one_le_cosh _
  have hden : 0 < 4 * Real.cosh (balancedHyperexponentialRoot / 2) ^ 2 := by
    positivity
  constructor
  · exact div_pos hx.1 hden
  · apply (div_lt_iff₀ hden).2
    have hsquare :
        1 ≤ Real.cosh (balancedHyperexponentialRoot / 2) ^ 2 := by
      nlinarith [sq_nonneg
        (Real.cosh (balancedHyperexponentialRoot / 2) - 1)]
    exact lt_of_lt_of_le hx.2 (by nlinarith)

/-- The interior branch of the normalized derivative-weight profile. -/
noncomputable def balancedHyperexponentialProfile (x : ℝ) : ℝ :=
  x / (4 * Real.cosh (x / 2) ^ 2)

theorem balancedHyperexponentialProfile_hasDerivAt (x : ℝ) :
    HasDerivAt balancedHyperexponentialProfile
      ((1 - balancedHyperexponentialRootFunction x) /
        (4 * Real.cosh (x / 2) ^ 2)) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x := by
    exact (hasDerivAt_id x).div_const 2
  have hcosh :
      HasDerivAt (fun y : ℝ ↦ Real.cosh (y / 2))
        (Real.sinh (x / 2) / 2) x := by
    convert (Real.hasDerivAt_cosh (x / 2)).comp x hinner using 1
    ring
  have hsq :
      HasDerivAt (fun y : ℝ ↦ 4 * Real.cosh (y / 2) ^ 2)
        (4 * Real.cosh (x / 2) * Real.sinh (x / 2)) x := by
    convert ((hcosh.pow 2).const_mul 4) using 1
    ring
  have hden : 4 * Real.cosh (x / 2) ^ 2 ≠ 0 := by positivity
  have hquot := (hasDerivAt_id x).div hsq hden
  unfold balancedHyperexponentialProfile
    balancedHyperexponentialRootFunction
  convert hquot using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hden, (Real.cosh_pos (x / 2)).ne']
  simp only [id_eq]
  ring

theorem continuous_balancedHyperexponentialProfile :
    Continuous balancedHyperexponentialProfile := by
  exact continuous_iff_continuousAt.2 fun x ↦
    (balancedHyperexponentialProfile_hasDerivAt x).continuousAt

theorem balancedHyperexponentialProfile_mono_left :
    MonotoneOn balancedHyperexponentialProfile
      (Set.Icc 0 balancedHyperexponentialRoot) := by
  apply monotoneOn_of_deriv_nonneg
    (convex_Icc (0 : ℝ) balancedHyperexponentialRoot)
    continuous_balancedHyperexponentialProfile.continuousOn
    (fun x _ ↦
      (balancedHyperexponentialProfile_hasDerivAt x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hxIcc : x ∈ Set.Icc 0 balancedHyperexponentialRoot :=
    interior_subset hx
  rw [(balancedHyperexponentialProfile_hasDerivAt x).deriv]
  have hrootLe :
      balancedHyperexponentialRootFunction x ≤ 1 := by
    rw [← balancedHyperexponentialRoot_spec.2]
    exact strictMonoOn_balancedHyperexponentialRootFunction.monotoneOn
      hxIcc.1 (balancedHyperexponentialRoot_spec.1.1.le) hxIcc.2
  exact div_nonneg (sub_nonneg.mpr hrootLe) (by positivity)

theorem balancedHyperexponentialProfile_anti_right :
    AntitoneOn balancedHyperexponentialProfile
      (Set.Ici balancedHyperexponentialRoot) := by
  apply antitoneOn_of_deriv_nonpos
    (convex_Ici balancedHyperexponentialRoot)
    continuous_balancedHyperexponentialProfile.continuousOn
    (fun x _ ↦
      (balancedHyperexponentialProfile_hasDerivAt x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hxIci : balancedHyperexponentialRoot ≤ x :=
    interior_subset hx
  rw [(balancedHyperexponentialProfile_hasDerivAt x).deriv]
  have honeLe :
      1 ≤ balancedHyperexponentialRootFunction x := by
    rw [← balancedHyperexponentialRoot_spec.2]
    exact strictMonoOn_balancedHyperexponentialRootFunction.monotoneOn
      (balancedHyperexponentialRoot_spec.1.1.le)
      (balancedHyperexponentialRoot_spec.1.1.le.trans hxIci) hxIci
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr honeLe) (by positivity)

theorem balancedHyperexponentialProfile_le_theta
    (x : ℝ) (hx : 0 ≤ x) :
    balancedHyperexponentialProfile x ≤ balancedHyperexponentialTheta := by
  change balancedHyperexponentialProfile x ≤
    balancedHyperexponentialProfile balancedHyperexponentialRoot
  rcases le_total x balancedHyperexponentialRoot with hleft | hright
  · exact balancedHyperexponentialProfile_mono_left
      ⟨hx, hleft⟩
      ⟨balancedHyperexponentialRoot_spec.1.1.le, le_rfl⟩ hleft
  · exact balancedHyperexponentialProfile_anti_right
      (le_refl balancedHyperexponentialRoot) hright hright

theorem exp_logistic_eq_cosh (x : ℝ) :
    Real.exp x / (1 + Real.exp x) ^ 2 =
      1 / (4 * Real.cosh (x / 2) ^ 2) := by
  have hy : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hexp :
      Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [show x = x / 2 + x / 2 by ring, Real.exp_add]
    ring
  have hneg : Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := by
    rw [Real.exp_neg]
  rw [Real.cosh_eq, hneg, hexp]
  field_simp [hy.ne']
  ring

/-- The clipped normalized derivative profile has its global maximum at the
unique positive root. -/
theorem balancedHyperexponential_clippedProfile_le_theta
    (x : ℝ) (hx : 0 ≤ x) :
    Real.exp x / (1 + Real.exp x) ^ 2 * min x 2 ≤
      balancedHyperexponentialTheta := by
  rw [exp_logistic_eq_cosh]
  by_cases hsmall : x ≤ 2
  · rw [min_eq_left hsmall]
    calc
      1 / (4 * Real.cosh (x / 2) ^ 2) * x =
          balancedHyperexponentialProfile x := by
            unfold balancedHyperexponentialProfile
            field_simp
      _ ≤ balancedHyperexponentialTheta :=
        balancedHyperexponentialProfile_le_theta x hx
  · have hxTwo : 2 ≤ x := le_of_not_ge hsmall
    rw [min_eq_right hxTwo]
    have hcosh :
        Real.cosh (2 / 2) ≤ Real.cosh (x / 2) := by
      exact Real.cosh_strictMonoOn.monotoneOn
        (by norm_num : (2 / 2 : ℝ) ∈ Set.Ici 0)
        (show x / 2 ∈ Set.Ici 0 by
          rw [Set.mem_Ici]
          linarith)
        (show (2 / 2 : ℝ) ≤ x / 2 by linarith)
    have hden :
        0 < 4 * Real.cosh (2 / 2) ^ 2 := by positivity
    have hdenx :
        0 < 4 * Real.cosh (x / 2) ^ 2 := by positivity
    calc
      1 / (4 * Real.cosh (x / 2) ^ 2) * 2
          ≤ 1 / (4 * Real.cosh (2 / 2) ^ 2) * 2 := by
            gcongr
      _ = balancedHyperexponentialProfile 2 := by
            unfold balancedHyperexponentialProfile
            norm_num
            field_simp
      _ ≤ balancedHyperexponentialTheta :=
        balancedHyperexponentialProfile_le_theta 2 (by norm_num)

theorem balancedHyperexponential_derivative_weighted
    (Delta age : ℝ) (hDelta : 0 < Delta) (hage : 0 ≤ age) :
    |balancedHyperexponentialHazardDeriv Delta age| *
        min age (Delta / 2)⁻¹ ≤
      balancedHyperexponentialTheta * Delta := by
  have hx : 0 ≤ Delta * age := mul_nonneg hDelta.le hage
  have hprofile :=
    balancedHyperexponential_clippedProfile_le_theta (Delta * age) hx
  have hmin :
      Delta * min age (Delta / 2)⁻¹ = min (Delta * age) 2 := by
    have hinv : (Delta / 2)⁻¹ = 2 / Delta := by
      field_simp [hDelta.ne']
    by_cases hsmall : age ≤ (Delta / 2)⁻¹
    · rw [min_eq_left hsmall]
      have hscaled : Delta * age ≤ 2 := by
        rw [hinv] at hsmall
        simpa [mul_comm] using (le_div_iff₀ hDelta).mp hsmall
      rw [min_eq_left hscaled]
    · have hlarge : (Delta / 2)⁻¹ ≤ age := le_of_not_ge hsmall
      rw [min_eq_right hlarge]
      have hscaled : 2 ≤ Delta * age := by
        rw [hinv] at hlarge
        simpa [mul_comm] using (div_le_iff₀ hDelta).mp hlarge
      rw [min_eq_right hscaled, hinv]
      field_simp [hDelta.ne']
  unfold balancedHyperexponentialHazardDeriv
  rw [abs_neg, abs_div, abs_mul, abs_sq,
    abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity :
      0 < (1 + Real.exp (Delta * age)) ^ 2)]
  have hrewrite :
      Delta ^ 2 * Real.exp (Delta * age) /
          (1 + Real.exp (Delta * age)) ^ 2 *
          min age (Delta / 2)⁻¹ =
        Delta *
          (Real.exp (Delta * age) /
            (1 + Real.exp (Delta * age)) ^ 2 *
              min (Delta * age) 2) := by
    rw [← hmin]
    field_simp [hDelta.ne']
  rw [hrewrite]
  simpa [mul_comm] using
    mul_le_mul_of_nonneg_left hprofile hDelta.le

theorem balancedHyperexponential_resetAwareModulus
    (mu Delta : ℝ) (hDelta : 0 < Delta) :
    ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess (Delta / 2)
          (balancedHyperexponentialHazard mu Delta) a b ≤
        (balancedHyperexponentialTheta * Delta) *
          boundedAgeCost (Delta / 2) a b := by
  apply derivative_weighted_reset_bound
    (Delta / 2) (balancedHyperexponentialTheta * Delta)
    (balancedHyperexponentialHazard mu Delta)
    (balancedHyperexponentialHazardDeriv Delta)
  · positivity
  · exact mul_nonneg
      balancedHyperexponentialTheta_pos_lt_half.1.le hDelta.le
  · intro age _
    exact balancedHyperexponentialHazard_hasDerivAt mu Delta age
  · intro age hage
    exact balancedHyperexponential_derivative_weighted Delta age hDelta hage

/-- Full kernel-checked form of the balanced hyperexponential reset-gain
proposition.  It includes the actual hazard range, metric modulus, strict
reset improvement, reset-aware pointwise coupling estimate, interaction
coefficient, and the exact three-body improvement. -/
theorem balancedHyperexponential_resetAware_interaction_criterion
    (m : ℕ) (mu Delta : ℝ)
    (_hm : 2 ≤ m) (_hmu : 0 < mu) (hDelta : 0 < Delta)
    (hCriterion :
      mu ^ m >
        ((((m - 1 : ℕ) : ℝ) / 2 + balancedHyperexponentialTheta) *
          Delta * (mu + Delta / 2) ^ (m - 1))) :
    (∀ age ∈ Set.Ici (0 : ℝ),
      balancedHyperexponentialHazard mu Delta age ∈
        Set.Icc mu (mu + Delta / 2)) ∧
    HazardMetricLipschitzOnNonneg (Delta / 2) (Delta / 2)
      (balancedHyperexponentialHazard mu Delta) ∧
    balancedHyperexponentialTheta * Delta < Delta / 2 ∧
    (∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      positiveResetExcess (Delta / 2)
          (balancedHyperexponentialHazard mu Delta) a b ≤
        (balancedHyperexponentialTheta * Delta) *
          boundedAgeCost (Delta / 2) a b) ∧
    (((((m - 1 : ℕ) : ℝ) / 2 * Delta +
          balancedHyperexponentialTheta * Delta) *
        (mu + Delta / 2) ^ (m - 1) < mu ^ m)) ∧
    (1 + balancedHyperexponentialTheta < 3 / 2) := by
  refine ⟨fun age hage ↦
      balancedHyperexponentialHazard_range mu Delta age hDelta.le hage,
    balancedHyperexponentialHazard_metricModulus mu Delta hDelta,
    ?_, balancedHyperexponential_resetAwareModulus mu Delta hDelta,
    ?_, ?_⟩
  · exact mul_lt_mul_of_pos_right
      balancedHyperexponentialTheta_pos_lt_half.2 hDelta |>.trans_eq (by ring)
  · calc
      ((((m - 1 : ℕ) : ℝ) / 2 * Delta +
          balancedHyperexponentialTheta * Delta) *
          (mu + Delta / 2) ^ (m - 1)) =
        ((((m - 1 : ℕ) : ℝ) / 2 + balancedHyperexponentialTheta) *
          Delta * (mu + Delta / 2) ^ (m - 1)) := by ring
      _ < mu ^ m := hCriterion
  · linarith [balancedHyperexponentialTheta_pos_lt_half.2]

end Renewal
