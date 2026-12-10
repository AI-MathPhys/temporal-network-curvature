import Renewal.AgePDEBackwardDensity

/-!
# Arbitrary-horizon backward renewal propagators

The ordinary sup norm makes the backward Volterra map contractive only on
short time slabs.  Conjugating it by the Bielecki weight

`b(t) = exp (α * (T - t)) * y(t)`

replaces the factor `T * C * H` by `C * H / α`.  Thus every finite horizon
admits a unique backward boundary trace, with no subdivision and no
small-time assumption.
-/

open MeasureTheory Set

namespace Renewal.AgePDE

noncomputable section

/-- Exact integral of the decaying Bielecki kernel. -/
theorem integral_exp_neg_mul_sub (α t T : ℝ) (hα : α ≠ 0) :
    (∫ r in t..T, Real.exp (-α * (r - t))) =
      (1 - Real.exp (-α * (T - t))) / α := by
  let F : ℝ → ℝ := fun r =>
    -(1 / α) * Real.exp (-α * (r - t))
  have hderiv (r : ℝ) :
      HasDerivAt F (Real.exp (-α * (r - t))) r := by
    dsimp [F]
    have hinner : HasDerivAt (fun x : ℝ => -α * (x - t)) (-α) r := by
      convert (hasDerivAt_id r).sub_const t |>.const_mul (-α) using 1
      · ring
    have hexp : HasDerivAt
        (fun x : ℝ => Real.exp (-α * (x - t)))
        (Real.exp (-α * (r - t)) * (-α)) r := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using
        (Real.hasDerivAt_exp _).scomp r hinner
    convert hexp.const_mul (-(1 / α)) using 1
    · field_simp
  have hcont : Continuous (fun r : ℝ => Real.exp (-α * (r - t))) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _hr => hderiv r) (hcont.intervalIntegrable t T)]
  dsimp [F]
  rw [sub_self, mul_zero, Real.exp_zero]
  field_simp
  ring

/-- The decaying Bielecki kernel has mass at most `1 / α` on every forward
subinterval. -/
theorem integral_exp_neg_mul_sub_le_inv
    {α t T : ℝ} (hα : 0 < α) (_ht : t ≤ T) :
    (∫ r in t..T, Real.exp (-α * (r - t))) ≤ 1 / α := by
  rw [integral_exp_neg_mul_sub α t T hα.ne']
  have hexp : 0 ≤ Real.exp (-α * (T - t)) := (Real.exp_pos _).le
  exact (div_le_div_iff_of_pos_right hα).2 (by linarith)

/-- Multiply a continuous trace by the backward Bielecki weight. -/
noncomputable def backwardBoundaryUnweight {T : ℝ} (α : ℝ)
    (path : FiniteHorizonMeanPath T) : FiniteHorizonMeanPath T :=
  ⟨fun t => Real.exp (α * (T - t.1)) * path t,
    (Real.continuous_exp.comp
      (continuous_const.mul
        (continuous_const.sub continuous_subtype_val))).mul path.continuous⟩

@[simp] theorem backwardBoundaryUnweight_apply {T α : ℝ}
    (path : FiniteHorizonMeanPath T) (t : Set.Icc (0 : ℝ) T) :
    backwardBoundaryUnweight α path t =
      Real.exp (α * (T - t.1)) * path t := rfl

/-- Divide a continuous boundary trace by the backward Bielecki weight. -/
noncomputable def backwardBoundaryWeight {T : ℝ} (α : ℝ)
    (path : FiniteHorizonMeanPath T) : FiniteHorizonMeanPath T :=
  ⟨fun t => Real.exp (-α * (T - t.1)) * path t,
    (Real.continuous_exp.comp
      (continuous_const.mul
        (continuous_const.sub continuous_subtype_val))).mul path.continuous⟩

@[simp] theorem backwardBoundaryWeight_apply {T α : ℝ}
    (path : FiniteHorizonMeanPath T) (t : Set.Icc (0 : ℝ) T) :
    backwardBoundaryWeight α path t =
      Real.exp (-α * (T - t.1)) * path t := rfl

@[simp] theorem backwardBoundaryUnweight_weight {T α : ℝ}
    (path : FiniteHorizonMeanPath T) :
    backwardBoundaryUnweight α (backwardBoundaryWeight α path) = path := by
  ext t
  simp only [backwardBoundaryUnweight_apply, backwardBoundaryWeight_apply]
  rw [← mul_assoc, ← Real.exp_add]
  have : α * (T - t.1) + -α * (T - t.1) = 0 := by ring
  rw [this, Real.exp_zero, one_mul]

@[simp] theorem backwardBoundaryWeight_unweight {T α : ℝ}
    (path : FiniteHorizonMeanPath T) :
    backwardBoundaryWeight α (backwardBoundaryUnweight α path) = path := by
  ext t
  simp only [backwardBoundaryWeight_apply, backwardBoundaryUnweight_apply]
  rw [← mul_assoc, ← Real.exp_add]
  have : -α * (T - t.1) + α * (T - t.1) = 0 := by ring
  rw [this, Real.exp_zero, one_mul]

/-- The Volterra boundary map conjugated by the Bielecki weight. -/
noncomputable def weightedBackwardBoundaryMap {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (α : ℝ) :
    FiniteHorizonMeanPath T → FiniteHorizonMeanPath T := fun path =>
  ⟨fun t =>
      Real.exp (-α * (T - t.1)) *
        backwardBoundaryUpdate terminal multiplier hazard T
          (extendMeanPath hT (backwardBoundaryUnweight α path)) t.1,
    ((Real.continuous_exp.comp
      (continuous_const.mul
        (continuous_const.sub continuous_subtype_val))).mul
      ((continuous_backwardBoundaryUpdate terminal
        (extendMeanPath hT (backwardBoundaryUnweight α path))
        multiplier hazard hterminal
        (continuous_extendMeanPath hT (backwardBoundaryUnweight α path))
        hmultiplier hhazard T).comp continuous_subtype_val))⟩

@[simp] theorem weightedBackwardBoundaryMap_apply {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (α : ℝ) (path : FiniteHorizonMeanPath T)
    (t : Set.Icc (0 : ℝ) T) :
    weightedBackwardBoundaryMap hT terminal multiplier hazard hterminal
        hmultiplier hhazard α path t =
      Real.exp (-α * (T - t.1)) *
        backwardBoundaryUpdate terminal multiplier hazard T
          (extendMeanPath hT (backwardBoundaryUnweight α path)) t.1 := rfl

/-- Pointwise Lipschitz estimate for the conjugated Volterra map. -/
theorem abs_weightedBackwardBoundaryMap_sub_le_dist
    {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (C H α : ℝ) (hα : 0 < α)
    (hmultiplierBound : ∀ r ∈ Set.Icc (0 : ℝ) T,
      multiplier r ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ a ∈ Set.Icc (0 : ℝ) T,
      hazard a ∈ Set.Icc (0 : ℝ) H)
    (path₁ path₂ : FiniteHorizonMeanPath T)
    (t : Set.Icc (0 : ℝ) T) :
    |weightedBackwardBoundaryMap hT terminal multiplier hazard hterminal
          hmultiplier hhazard α path₁ t -
        weightedBackwardBoundaryMap hT terminal multiplier hazard hterminal
          hmultiplier hhazard α path₂ t| ≤
      (C * H / α) * dist path₁ path₂ := by
  let boundary₁ : FiniteHorizonMeanPath T :=
    backwardBoundaryUnweight α path₁
  let boundary₂ : FiniteHorizonMeanPath T :=
    backwardBoundaryUnweight α path₂
  let k : ℝ → ℝ := fun r =>
    backwardAgeKilling multiplier hazard 0 t.1 r
  let f₁ : ℝ → ℝ := fun r =>
    multiplier r * hazard (r - t.1) *
      extendMeanPath hT boundary₁ r * Real.exp (-k r)
  let f₂ : ℝ → ℝ := fun r =>
    multiplier r * hazard (r - t.1) *
      extendMeanPath hT boundary₂ r * Real.exp (-k r)
  let weightedDifference : ℝ → ℝ := fun r =>
    Real.exp (-α * (T - t.1)) * (f₁ r - f₂ r)
  have hk : Continuous k := by
    dsimp [k]
    exact (continuous_backwardAgeKilling_zero multiplier hazard
      hmultiplier hhazard).comp (continuous_const.prodMk continuous_id)
  have hf₁ : Continuous f₁ := by
    dsimp [f₁]
    exact (((hmultiplier.mul
      (hhazard.comp (continuous_id.sub continuous_const))).mul
      (continuous_extendMeanPath hT boundary₁)).mul
      (Real.continuous_exp.comp hk.neg))
  have hf₂ : Continuous f₂ := by
    dsimp [f₂]
    exact (((hmultiplier.mul
      (hhazard.comp (continuous_id.sub continuous_const))).mul
      (continuous_extendMeanPath hT boundary₂)).mul
      (Real.continuous_exp.comp hk.neg))
  have hweightedContinuous : Continuous weightedDifference := by
    dsimp [weightedDifference]
    exact continuous_const.mul (hf₁.sub hf₂)
  have hC : 0 ≤ C :=
    (hmultiplierBound 0 ⟨le_rfl, hT⟩).1.trans
      (hmultiplierBound 0 ⟨le_rfl, hT⟩).2
  have hH : 0 ≤ H :=
    (hhazardBound 0 ⟨le_rfl, hT⟩).1.trans
      (hhazardBound 0 ⟨le_rfl, hT⟩).2
  have hpoint : ∀ r ∈ Set.Icc t.1 T,
      ‖weightedDifference r‖ ≤
        C * H * dist path₁ path₂ *
          Real.exp (-α * (r - t.1)) := by
    intro r hr
    have hrIcc : r ∈ Set.Icc (0 : ℝ) T :=
      ⟨t.property.1.trans hr.1, hr.2⟩
    have hageIcc : r - t.1 ∈ Set.Icc (0 : ℝ) T :=
      ⟨sub_nonneg.mpr hr.1, by linarith [hr.2, t.property.1]⟩
    have hk0 : 0 ≤ k r := by
      dsimp [k, backwardAgeKilling]
      simp only [zero_add]
      apply intervalIntegral.integral_nonneg hr.1
      intro u hu
      have huIcc : u ∈ Set.Icc (0 : ℝ) T :=
        ⟨t.property.1.trans hu.1, hu.2.trans hr.2⟩
      have huAgeIcc : u - t.1 ∈ Set.Icc (0 : ℝ) T :=
        ⟨sub_nonneg.mpr hu.1, by linarith [hu.2, hr.2, t.property.1]⟩
      exact mul_nonneg (hmultiplierBound u huIcc).1
        (hhazardBound (u - t.1) huAgeIcc).1
    have hexpK : Real.exp (-k r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
    have hmulAbs : |multiplier r| ≤ C := by
      rw [abs_of_nonneg (hmultiplierBound r hrIcc).1]
      exact (hmultiplierBound r hrIcc).2
    have hhazAbs : |hazard (r - t.1)| ≤ H := by
      rw [abs_of_nonneg (hhazardBound (r - t.1) hageIcc).1]
      exact (hhazardBound (r - t.1) hageIcc).2
    have hpath :
        |path₁ ⟨r, hrIcc⟩ - path₂ ⟨r, hrIcc⟩| ≤
          dist path₁ path₂ := by
      simpa [Real.dist_eq] using
        (ContinuousMap.dist_apply_le_dist
          (f := path₁) (g := path₂) ⟨r, hrIcc⟩)
    have hboundary :
        extendMeanPath hT boundary₁ r -
            extendMeanPath hT boundary₂ r =
          Real.exp (α * (T - r)) *
            (path₁ ⟨r, hrIcc⟩ - path₂ ⟨r, hrIcc⟩) := by
      rw [extendMeanPath_apply_of_mem hT boundary₁ hrIcc,
        extendMeanPath_apply_of_mem hT boundary₂ hrIcc]
      dsimp [boundary₁, boundary₂, backwardBoundaryUnweight]
      ring
    have hweight :
        Real.exp (-α * (T - t.1)) * Real.exp (α * (T - r)) =
          Real.exp (-α * (r - t.1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.norm_eq_abs]
    dsimp [weightedDifference, f₁, f₂]
    rw [show multiplier r * hazard (r - t.1) *
          extendMeanPath hT boundary₁ r * Real.exp (-k r) -
        multiplier r * hazard (r - t.1) *
          extendMeanPath hT boundary₂ r * Real.exp (-k r) =
        multiplier r * hazard (r - t.1) *
          (extendMeanPath hT boundary₁ r -
            extendMeanPath hT boundary₂ r) * Real.exp (-k r) by ring,
      hboundary]
    simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [show Real.exp (-α * (T - t.1)) *
          (|multiplier r| * |hazard (r - t.1)| *
            (Real.exp (α * (T - r)) *
              |path₁ ⟨r, hrIcc⟩ - path₂ ⟨r, hrIcc⟩|) *
            Real.exp (-k r)) =
        (Real.exp (-α * (T - t.1)) * Real.exp (α * (T - r))) *
          |multiplier r| * |hazard (r - t.1)| *
          |path₁ ⟨r, hrIcc⟩ - path₂ ⟨r, hrIcc⟩| *
          Real.exp (-k r) by ring,
      hweight]
    calc
      Real.exp (-α * (r - t.1)) * |multiplier r| *
          |hazard (r - t.1)| *
          |path₁ ⟨r, hrIcc⟩ - path₂ ⟨r, hrIcc⟩| *
          Real.exp (-k r) ≤
        Real.exp (-α * (r - t.1)) * C * H *
          dist path₁ path₂ * 1 := by
            gcongr
      _ = C * H * dist path₁ path₂ *
          Real.exp (-α * (r - t.1)) := by ring
  rw [weightedBackwardBoundaryMap_apply,
    weightedBackwardBoundaryMap_apply]
  unfold backwardBoundaryUpdate backwardAgeObservable
  simp only [zero_add]
  change |Real.exp (-α * (T - t.1)) * (_ + ∫ r in t.1..T, f₁ r) -
      Real.exp (-α * (T - t.1)) * (_ + ∫ r in t.1..T, f₂ r)| ≤ _
  rw [show ∀ (w A B C : ℝ), w * (A + B) - w * (A + C) =
      w * (B - C) by
    intro w A B C
    ring]
  rw [← intervalIntegral.integral_sub
    (hf₁.intervalIntegrable t.1 T) (hf₂.intervalIntegrable t.1 T),
    ← intervalIntegral.integral_const_mul]
  change ‖∫ r in t.1..T, weightedDifference r‖ ≤ _
  calc
    ‖∫ r in t.1..T, weightedDifference r‖ ≤
        ∫ r in t.1..T, ‖weightedDifference r‖ :=
      intervalIntegral.norm_integral_le_integral_norm t.property.2
    _ ≤ ∫ r in t.1..T,
        C * H * dist path₁ path₂ *
          Real.exp (-α * (r - t.1)) := by
      apply intervalIntegral.integral_mono_on t.property.2
      · exact hweightedContinuous.norm.intervalIntegrable t.1 T
      · exact (continuous_const.mul
          (Real.continuous_exp.comp
            (continuous_const.mul
              (continuous_id.sub continuous_const)))).intervalIntegrable t.1 T
      · exact hpoint
    _ = C * H * dist path₁ path₂ *
        (∫ r in t.1..T, Real.exp (-α * (r - t.1))) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ C * H * dist path₁ path₂ * (1 / α) := by
      gcongr
      exact integral_exp_neg_mul_sub_le_inv hα t.property.2
    _ = (C * H / α) * dist path₁ path₂ := by ring

/-- The weighted map is a strict contraction whenever `α > C * H`. -/
theorem weightedBackwardBoundaryMap_contracting
    {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (C H α : ℝ) (hα : 0 < α)
    (hmultiplierBound : ∀ r ∈ Set.Icc (0 : ℝ) T,
      multiplier r ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ a ∈ Set.Icc (0 : ℝ) T,
      hazard a ∈ Set.Icc (0 : ℝ) H)
    (hcontract : C * H / α < 1) :
    ContractingWith
      (⟨C * H / α, by
        have hC : 0 ≤ C :=
          (hmultiplierBound 0 ⟨le_rfl, hT⟩).1.trans
            (hmultiplierBound 0 ⟨le_rfl, hT⟩).2
        have hH : 0 ≤ H :=
          (hhazardBound 0 ⟨le_rfl, hT⟩).1.trans
            (hhazardBound 0 ⟨le_rfl, hT⟩).2
        positivity⟩ : NNReal)
      (weightedBackwardBoundaryMap hT terminal multiplier hazard hterminal
        hmultiplier hhazard α) := by
  constructor
  · exact_mod_cast hcontract
  · apply LipschitzWith.of_dist_le_mul
    intro path₁ path₂
    have hC : 0 ≤ C :=
      (hmultiplierBound 0 ⟨le_rfl, hT⟩).1.trans
        (hmultiplierBound 0 ⟨le_rfl, hT⟩).2
    have hH : 0 ≤ H :=
      (hhazardBound 0 ⟨le_rfl, hT⟩).1.trans
        (hhazardBound 0 ⟨le_rfl, hT⟩).2
    rw [ContinuousMap.dist_le
      (mul_nonneg (by positivity) dist_nonneg)]
    intro t
    rw [Real.dist_eq]
    exact abs_weightedBackwardBoundaryMap_sub_le_dist hT terminal multiplier
      hazard hterminal hmultiplier hhazard C H α hα hmultiplierBound
      hhazardBound path₁ path₂ t

/-- The weighted Volterra map has a unique fixed point. -/
theorem exists_unique_weightedBackwardBoundaryMap_fixedPoint
    {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (C H α : ℝ) (hα : 0 < α)
    (hmultiplierBound : ∀ r ∈ Set.Icc (0 : ℝ) T,
      multiplier r ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ a ∈ Set.Icc (0 : ℝ) T,
      hazard a ∈ Set.Icc (0 : ℝ) H)
    (hcontract : C * H / α < 1) :
    ∃! path : FiniteHorizonMeanPath T,
      Function.IsFixedPt
        (weightedBackwardBoundaryMap hT terminal multiplier hazard hterminal
          hmultiplier hhazard α) path := by
  have hc := weightedBackwardBoundaryMap_contracting hT terminal multiplier
    hazard hterminal hmultiplier hhazard C H α hα hmultiplierBound
    hhazardBound hcontract
  let F := weightedBackwardBoundaryMap hT terminal multiplier hazard
    hterminal hmultiplier hhazard α
  refine ⟨ContractingWith.fixedPoint F hc, hc.fixedPoint_isFixedPt, ?_⟩
  intro path hpath
  exact hc.fixedPoint_unique hpath

/-- A weighted fixed point unweights to an ordinary backward boundary
solution. -/
theorem backwardBoundaryUnweight_isFixedPt
    {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (α : ℝ) (path : FiniteHorizonMeanPath T)
    (hfixed : Function.IsFixedPt
      (weightedBackwardBoundaryMap hT terminal multiplier hazard hterminal
        hmultiplier hhazard α) path) :
    Function.IsFixedPt
      (backwardBoundaryMap hT terminal multiplier hazard hterminal
        hmultiplier hhazard)
      (backwardBoundaryUnweight α path) := by
  ext t
  have heval := congrArg
    (fun candidate : FiniteHorizonMeanPath T => candidate t) hfixed
  change
    backwardBoundaryUpdate terminal multiplier hazard T
        (extendMeanPath hT (backwardBoundaryUnweight α path)) t.1 =
      Real.exp (α * (T - t.1)) * path t
  change Real.exp (-α * (T - t.1)) *
      backwardBoundaryUpdate terminal multiplier hazard T
        (extendMeanPath hT (backwardBoundaryUnweight α path)) t.1 =
      path t at heval
  have hexp : Real.exp (-α * (T - t.1)) ≠ 0 := Real.exp_ne_zero _
  apply (mul_left_cancel₀ hexp)
  rw [heval]
  rw [← mul_assoc, ← Real.exp_add]
  have : -α * (T - t.1) + α * (T - t.1) = 0 := by ring
  rw [this, Real.exp_zero, one_mul]

/-- Conversely, weighting any ordinary boundary solution produces a fixed
point of the conjugated map. -/
theorem backwardBoundaryWeight_isFixedPt
    {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (α : ℝ) (boundary : FiniteHorizonMeanPath T)
    (hfixed : Function.IsFixedPt
      (backwardBoundaryMap hT terminal multiplier hazard hterminal
        hmultiplier hhazard) boundary) :
    Function.IsFixedPt
      (weightedBackwardBoundaryMap hT terminal multiplier hazard hterminal
        hmultiplier hhazard α)
      (backwardBoundaryWeight α boundary) := by
  ext t
  have heval := congrArg
    (fun candidate : FiniteHorizonMeanPath T => candidate t) hfixed
  change backwardBoundaryUpdate terminal multiplier hazard T
      (extendMeanPath hT boundary) t.1 = boundary t at heval
  change Real.exp (-α * (T - t.1)) *
      backwardBoundaryUpdate terminal multiplier hazard T
        (extendMeanPath hT
          (backwardBoundaryUnweight α
            (backwardBoundaryWeight α boundary))) t.1 =
      Real.exp (-α * (T - t.1)) * boundary t
  rw [backwardBoundaryUnweight_weight, ← heval]

/-- Every finite horizon has a unique continuous backward reset-boundary
trace.  The Bielecki parameter is chosen canonically as `C * H + 1`. -/
theorem exists_unique_backwardBoundaryEquation_on_Icc_global
    {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (C H : ℝ)
    (hmultiplierBound : ∀ r ∈ Set.Icc (0 : ℝ) T,
      multiplier r ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ a ∈ Set.Icc (0 : ℝ) T,
      hazard a ∈ Set.Icc (0 : ℝ) H) :
    ∃! boundary : FiniteHorizonMeanPath T,
      ∀ t : Set.Icc (0 : ℝ) T,
        boundary t =
          backwardAgeObservable terminal (extendMeanPath hT boundary)
            multiplier hazard T 0 t.1 := by
  have hC : 0 ≤ C :=
    (hmultiplierBound 0 ⟨le_rfl, hT⟩).1.trans
      (hmultiplierBound 0 ⟨le_rfl, hT⟩).2
  have hH : 0 ≤ H :=
    (hhazardBound 0 ⟨le_rfl, hT⟩).1.trans
      (hhazardBound 0 ⟨le_rfl, hT⟩).2
  let α : ℝ := C * H + 1
  have hα : 0 < α := by
    dsimp [α]
    positivity
  have hcontract : C * H / α < 1 := by
    apply (div_lt_one hα).2
    dsimp [α]
    linarith
  obtain ⟨path, hpathFixed, hpathUnique⟩ :=
    exists_unique_weightedBackwardBoundaryMap_fixedPoint hT terminal
      multiplier hazard hterminal hmultiplier hhazard C H α hα
      hmultiplierBound hhazardBound hcontract
  let boundary : FiniteHorizonMeanPath T :=
    backwardBoundaryUnweight α path
  have hboundaryFixed : Function.IsFixedPt
      (backwardBoundaryMap hT terminal multiplier hazard hterminal
        hmultiplier hhazard) boundary :=
    backwardBoundaryUnweight_isFixedPt hT terminal multiplier hazard
      hterminal hmultiplier hhazard α path hpathFixed
  refine ⟨boundary, ?_, ?_⟩
  · intro t
    have heval := congrArg
      (fun candidate : FiniteHorizonMeanPath T => candidate t)
      hboundaryFixed
    exact heval.symm
  · intro other hother
    have hotherFixed : Function.IsFixedPt
        (backwardBoundaryMap hT terminal multiplier hazard hterminal
          hmultiplier hhazard) other := by
      ext t
      exact (hother t).symm
    have hotherWeighted : Function.IsFixedPt
        (weightedBackwardBoundaryMap hT terminal multiplier hazard hterminal
          hmultiplier hhazard α)
        (backwardBoundaryWeight α other) :=
      backwardBoundaryWeight_isFixedPt hT terminal multiplier hazard
        hterminal hmultiplier hhazard α other hotherFixed
    have hweightedEq :
        backwardBoundaryWeight α other = path :=
      hpathUnique (backwardBoundaryWeight α other) hotherWeighted
    calc
      other =
          backwardBoundaryUnweight α
            (backwardBoundaryWeight α other) :=
        (backwardBoundaryUnweight_weight other).symm
      _ = backwardBoundaryUnweight α path := congrArg _ hweightedEq
      _ = boundary := rfl

/-! ## Arbitrary-horizon PDMP--PDE marginal identification -/

/-- The scalar renewal PDMP has exactly the characteristic-density marginal
on every finite horizon.  Unlike the earlier short-slab theorem, no
smallness condition on `T * C * H` is required. -/
theorem scalarAgeRealTimeMarginal_eq_densityFromMeanPath
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M) :
    scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) hazard
          ((B / rho) ^ (m - 1)) H
          (pow_nonneg (div_nonneg
            ((hM (Set.projIcc 0 T hT 0)).1.trans
              (hM (Set.projIcc 0 T hT 0)).2) hrho.le) _)
          ((hhazardBound 0).1.trans (hhazardBound 0).2)
          (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
            meanPathFeedback_le hT m hrho hM t⟩)
          (fun age => hhazardBound age)
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable
          (ageDensitySliceMeasure (fun a _time => initial a) 0)) T =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) T := by
  let C : ℝ := (B / rho) ^ (m - 1)
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hH : 0 ≤ H := (hhazardBound 0).1.trans (hhazardBound 0).2
  let Γ : Measure ℝ := ageDensitySliceMeasure (fun a _time => initial a) 0
  have hinitialIntegrable : Integrable initial :=
    hinitial.integrable_of_hasCompactSupport hinitialCompact
  have hinitialSlice :
      IsProbabilityDensitySlice (fun a _time => initial a) 0 := by
    refine ⟨hinitialIntegrable.integrableOn, ?_, ?_⟩
    · intro age _hage
      exact hinitialNonneg age
    · calc
        (∫ age in Set.Ici (0 : ℝ), initial age) = ∫ age : ℝ, initial age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          exact hinitialNegative age
            (lt_of_not_ge fun hage0 => hage hage0)
        _ = 1 := hinitialMass
  letI : IsProbabilityMeasure Γ :=
    ageDensitySliceMeasure_isProbability _ _ hinitialSlice
  let density := densityFromMeanPath hT initial hazard M rho m
  have hdensitySlice : IsProbabilityDensitySlice density T :=
    densityFromMeanPath_isProbabilityDensitySlice hT initial hazard hinitial
      hinitialCompact hinitialNonneg hinitialNegative hinitialMass hhazard M
      B rho H m hrho hM
      (fun age _hage => hhazardBound age) hfixed ⟨hT, le_rfl⟩
  letI : IsProbabilityMeasure (ageDensitySliceMeasure density T) :=
    ageDensitySliceMeasure_isProbability density T hdensitySlice
  let Q : Measure ℝ :=
    scalarAgeRealTimeMarginal
      (scalarAgeRealTimeTrajectoryMeasureFrom
        (meanPathFeedback hT M rho m) hazard C H hC hH
        (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
          meanPathFeedback_le hT m hrho hM t⟩)
        (fun age => hhazardBound age)
        (continuous_meanPathFeedback hT M rho m).measurable
        hhazard.measurable Γ) T
  letI : IsProbabilityMeasure
      (scalarAgeRealTimeTrajectoryMeasureFrom
        (meanPathFeedback hT M rho m) hazard C H hC hH
        (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
          meanPathFeedback_le hT m hrho hM t⟩)
        (fun age => hhazardBound age)
        (continuous_meanPathFeedback hT M rho m).measurable
        hhazard.measurable Γ) :=
    scalarAgeRealTimeTrajectoryMeasureFrom_isProbability
      (meanPathFeedback hT M rho m) hazard C H hC hH
      (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
        meanPathFeedback_le hT m hrho hM t⟩)
      (fun age => hhazardBound age)
      (continuous_meanPathFeedback hT M rho m).measurable
      hhazard.measurable Γ
  letI : IsProbabilityMeasure Q :=
    scalarAgeRealTimeMarginal_isProbability _ T
  change Q = ageDensitySliceMeasure density T
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro terminal
  obtain ⟨R₀, hterminalBound⟩ :=
    terminal.continuous.bounded_above_of_compact_support
      terminal.hasCompactSupport
  obtain ⟨boundary, hboundaryEq, _hboundaryUnique⟩ :=
    exists_unique_backwardBoundaryEquation_on_Icc_global hT
      (terminal : ℝ → ℝ) (meanPathFeedback hT M rho m) hazard
      terminal.continuous (continuous_meanPathFeedback hT M rho m)
      hhazard C H
      (fun t _ht => ⟨meanPathFeedback_nonneg hT m hrho hM t,
        meanPathFeedback_le hT m hrho hM t⟩)
      (fun age _hage => hhazardBound age)
  have hpdmp :=
    integral_terminal_marginal_eq_initial_backwardObservable hT
      (terminal : ℝ → ℝ) (meanPathFeedback hT M rho m) hazard
      terminal.continuous (continuous_meanPathFeedback hT M rho m) hhazard
      boundary C H R₀
      (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
        meanPathFeedback_le hT m hrho hM t⟩)
      (fun age => hhazardBound age) hterminalBound hboundaryEq Γ
  have hdensity :=
    densityFromMeanPath_backward_duality hT initial (terminal : ℝ → ℝ)
      hazard hinitial hinitialCompact hinitialNegative terminal.continuous
      terminal.hasCompactSupport hhazard M rho m hfixed boundary hboundaryEq
  have hinitialMeasure :
      (∫ age,
        backwardAgeObservable (terminal : ℝ → ℝ)
          (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
          hazard T age 0 ∂Γ) =
        ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := by
    exact integral_ageDensitySliceMeasure (fun a _time => initial a) 0
      hinitial.measurable.aemeasurable
      (ae_of_all _ fun age => hinitialNonneg age) _
  have hinitialRestricted :
      (∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age) =
        ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := by
    calc
      (∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age) =
        ∫ age : ℝ,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          have hneg : age < 0 :=
            lt_of_not_ge fun hage0 => hage hage0
          simp [hinitialNegative age hneg]
      _ = ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := by
          apply integral_congr_ae
          filter_upwards with age
          ring
  have hdensityMeasure :
      (∫ age, terminal age ∂ageDensitySliceMeasure density T) =
        ∫ age in Set.Ici (0 : ℝ), terminal age * density age T := by
    exact integral_ageDensitySliceMeasure density T
      hdensitySlice.1.aemeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
        exact hdensitySlice.2.1 age hage) terminal
  calc
    (∫ age, terminal age ∂Q) =
        ∫ age,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 ∂Γ := by
      simpa [Q, C] using hpdmp
    _ = ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := hinitialMeasure
    _ = ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := hinitialRestricted
    _ = ∫ age in Set.Ici (0 : ℝ), terminal age * density age T :=
      hdensity.symm
    _ = ∫ age, terminal age ∂ageDensitySliceMeasure density T :=
      hdensityMeasure.symm

/-- Arbitrary-horizon PDMP--PDE marginal identification for integrable
initial densities.  This removes the compact-support restriction and hence
applies to stationary renewal densities with unbounded support. -/
theorem scalarAgeRealTimeMarginal_eq_densityFromMeanPath_of_integrable
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M) :
    scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) hazard
          ((B / rho) ^ (m - 1)) H
          (pow_nonneg (div_nonneg
            ((hM (Set.projIcc 0 T hT 0)).1.trans
              (hM (Set.projIcc 0 T hT 0)).2) hrho.le) _)
          ((hhazardBound 0).1.trans (hhazardBound 0).2)
          (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
            meanPathFeedback_le hT m hrho hM t⟩)
          (fun age => hhazardBound age)
          (continuous_meanPathFeedback hT M rho m).measurable
          hhazard.measurable
          (ageDensitySliceMeasure (fun a _time => initial a) 0)) T =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) T := by
  let C : ℝ := (B / rho) ^ (m - 1)
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hH : 0 ≤ H := (hhazardBound 0).1.trans (hhazardBound 0).2
  let Γ : Measure ℝ := ageDensitySliceMeasure (fun a _time => initial a) 0
  have hinitialSlice :
      IsProbabilityDensitySlice (fun a _time => initial a) 0 := by
    refine ⟨hinitial.integrableOn, ?_, ?_⟩
    · intro age _hage
      exact hinitialNonneg age
    · calc
        (∫ age in Set.Ici (0 : ℝ), initial age) = ∫ age : ℝ, initial age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          exact hinitialNegative age
            (lt_of_not_ge fun hage0 => hage hage0)
        _ = 1 := hinitialMass
  letI : IsProbabilityMeasure Γ :=
    ageDensitySliceMeasure_isProbability _ _ hinitialSlice
  let density := densityFromMeanPath hT initial hazard M rho m
  have hdensitySlice : IsProbabilityDensitySlice density T :=
    densityFromMeanPath_isProbabilityDensitySlice_of_integrable hT initial
      hazard hinitial hinitialNonneg hinitialNegative hinitialMass hhazard M
      B rho H m hrho hM (fun age _hage => hhazardBound age) hfixed
      ⟨hT, le_rfl⟩
  letI : IsProbabilityMeasure (ageDensitySliceMeasure density T) :=
    ageDensitySliceMeasure_isProbability density T hdensitySlice
  let Q : Measure ℝ :=
    scalarAgeRealTimeMarginal
      (scalarAgeRealTimeTrajectoryMeasureFrom
        (meanPathFeedback hT M rho m) hazard C H hC hH
        (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
          meanPathFeedback_le hT m hrho hM t⟩)
        (fun age => hhazardBound age)
        (continuous_meanPathFeedback hT M rho m).measurable
        hhazard.measurable Γ) T
  letI : IsProbabilityMeasure
      (scalarAgeRealTimeTrajectoryMeasureFrom
        (meanPathFeedback hT M rho m) hazard C H hC hH
        (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
          meanPathFeedback_le hT m hrho hM t⟩)
        (fun age => hhazardBound age)
        (continuous_meanPathFeedback hT M rho m).measurable
        hhazard.measurable Γ) :=
    scalarAgeRealTimeTrajectoryMeasureFrom_isProbability
      (meanPathFeedback hT M rho m) hazard C H hC hH
      (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
        meanPathFeedback_le hT m hrho hM t⟩)
      (fun age => hhazardBound age)
      (continuous_meanPathFeedback hT M rho m).measurable
      hhazard.measurable Γ
  letI : IsProbabilityMeasure Q :=
    scalarAgeRealTimeMarginal_isProbability _ T
  change Q = ageDensitySliceMeasure density T
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro terminal
  obtain ⟨R₀, hterminalBound⟩ :=
    terminal.continuous.bounded_above_of_compact_support
      terminal.hasCompactSupport
  obtain ⟨boundary, hboundaryEq, _hboundaryUnique⟩ :=
    exists_unique_backwardBoundaryEquation_on_Icc_global hT
      (terminal : ℝ → ℝ) (meanPathFeedback hT M rho m) hazard
      terminal.continuous (continuous_meanPathFeedback hT M rho m)
      hhazard C H
      (fun t _ht => ⟨meanPathFeedback_nonneg hT m hrho hM t,
        meanPathFeedback_le hT m hrho hM t⟩)
      (fun age _hage => hhazardBound age)
  have hpdmp :=
    integral_terminal_marginal_eq_initial_backwardObservable hT
      (terminal : ℝ → ℝ) (meanPathFeedback hT M rho m) hazard
      terminal.continuous (continuous_meanPathFeedback hT M rho m) hhazard
      boundary C H R₀
      (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
        meanPathFeedback_le hT m hrho hM t⟩)
      (fun age => hhazardBound age) hterminalBound hboundaryEq Γ
  have hdensity :=
    densityFromMeanPath_backward_duality_of_integrable hT initial
      (terminal : ℝ → ℝ) hazard hinitial hinitialNegative
      terminal.continuous terminal.hasCompactSupport hhazard M B rho H m
      hrho hM (fun age _hage => hhazardBound age) hfixed boundary hboundaryEq
  have hinitialMeasure :
      (∫ age,
        backwardAgeObservable (terminal : ℝ → ℝ)
          (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
          hazard T age 0 ∂Γ) =
        ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := by
    exact integral_ageDensitySliceMeasure (fun a _time => initial a) 0
      hinitial.aemeasurable.restrict
      (ae_of_all _ fun age => hinitialNonneg age) _
  have hinitialRestricted :
      (∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age) =
        ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := by
    calc
      (∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age) =
        ∫ age : ℝ,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          have hneg : age < 0 :=
            lt_of_not_ge fun hage0 => hage hage0
          simp [hinitialNegative age hneg]
      _ = ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := by
          apply integral_congr_ae
          filter_upwards with age
          ring
  have hdensityMeasure :
      (∫ age, terminal age ∂ageDensitySliceMeasure density T) =
        ∫ age in Set.Ici (0 : ℝ), terminal age * density age T := by
    exact integral_ageDensitySliceMeasure density T
      hdensitySlice.1.aemeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
        exact hdensitySlice.2.1 age hage) terminal
  calc
    (∫ age, terminal age ∂Q) =
        ∫ age,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 ∂Γ := by
      simpa [Q, C] using hpdmp
    _ = ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := hinitialMeasure
    _ = ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := hinitialRestricted
    _ = ∫ age in Set.Ici (0 : ℝ), terminal age * density age T :=
      hdensity.symm
    _ = ∫ age, terminal age ∂ageDensitySliceMeasure density T :=
      hdensityMeasure.symm

/-- Physical half-line specialization on an arbitrary horizon.  The process
uses the measurable clamped hazard, while the characteristic density keeps
the manuscript's original hazard on nonnegative ages. -/
theorem scalarAgeRealTimeMarginal_clamped_eq_densityFromMeanPath
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho)
    (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      hazard age ∈ Set.Icc (0 : ℝ) H)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M) :
    scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom
          (meanPathFeedback hT M rho m) (clampedAgeHazard hazard)
          ((B / rho) ^ (m - 1)) H
          (pow_nonneg (div_nonneg
            ((hM (Set.projIcc 0 T hT 0)).1.trans
              (hM (Set.projIcc 0 T hT 0)).2) hrho.le) _)
          (((clampedAgeHazard_bounds hazard H hhazardBound) 0).1.trans
            ((clampedAgeHazard_bounds hazard H hhazardBound) 0).2)
          (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
            meanPathFeedback_le hT m hrho hM t⟩)
          (clampedAgeHazard_bounds hazard H hhazardBound)
          (continuous_meanPathFeedback hT M rho m).measurable
          (continuous_clampedAgeHazard hazard hhazard).measurable
          (ageDensitySliceMeasure (fun a _time => initial a) 0)) T =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) T := by
  let C : ℝ := (B / rho) ^ (m - 1)
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hclampedBounds :
      ∀ age, clampedAgeHazard hazard age ∈ Set.Icc (0 : ℝ) H :=
    clampedAgeHazard_bounds hazard H hhazardBound
  have hH : 0 ≤ H := (hclampedBounds 0).1.trans (hclampedBounds 0).2
  let Γ : Measure ℝ := ageDensitySliceMeasure (fun a _time => initial a) 0
  have hinitialIntegrable : Integrable initial :=
    hinitial.integrable_of_hasCompactSupport hinitialCompact
  have hinitialSlice :
      IsProbabilityDensitySlice (fun a _time => initial a) 0 := by
    refine ⟨hinitialIntegrable.integrableOn, ?_, ?_⟩
    · intro age _hage
      exact hinitialNonneg age
    · calc
        (∫ age in Set.Ici (0 : ℝ), initial age) = ∫ age : ℝ, initial age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          exact hinitialNegative age
            (lt_of_not_ge fun hage0 => hage hage0)
        _ = 1 := hinitialMass
  letI : IsProbabilityMeasure Γ :=
    ageDensitySliceMeasure_isProbability _ _ hinitialSlice
  let density := densityFromMeanPath hT initial hazard M rho m
  have hdensitySlice : IsProbabilityDensitySlice density T :=
    densityFromMeanPath_isProbabilityDensitySlice hT initial hazard hinitial
      hinitialCompact hinitialNonneg hinitialNegative hinitialMass hhazard M
      B rho H m hrho hM hhazardBound hfixed ⟨hT, le_rfl⟩
  letI : IsProbabilityMeasure (ageDensitySliceMeasure density T) :=
    ageDensitySliceMeasure_isProbability density T hdensitySlice
  let Q : Measure ℝ :=
    scalarAgeRealTimeMarginal
      (scalarAgeRealTimeTrajectoryMeasureFrom
        (meanPathFeedback hT M rho m) (clampedAgeHazard hazard) C H hC hH
        (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
          meanPathFeedback_le hT m hrho hM t⟩)
        hclampedBounds
        (continuous_meanPathFeedback hT M rho m).measurable
        (continuous_clampedAgeHazard hazard hhazard).measurable Γ) T
  letI : IsProbabilityMeasure
      (scalarAgeRealTimeTrajectoryMeasureFrom
        (meanPathFeedback hT M rho m) (clampedAgeHazard hazard) C H hC hH
        (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
          meanPathFeedback_le hT m hrho hM t⟩)
        hclampedBounds
        (continuous_meanPathFeedback hT M rho m).measurable
        (continuous_clampedAgeHazard hazard hhazard).measurable Γ) :=
    scalarAgeRealTimeTrajectoryMeasureFrom_isProbability
      (meanPathFeedback hT M rho m) (clampedAgeHazard hazard) C H hC hH
      (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
        meanPathFeedback_le hT m hrho hM t⟩)
      hclampedBounds (continuous_meanPathFeedback hT M rho m).measurable
      (continuous_clampedAgeHazard hazard hhazard).measurable Γ
  letI : IsProbabilityMeasure Q :=
    scalarAgeRealTimeMarginal_isProbability _ T
  change Q = ageDensitySliceMeasure density T
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro terminal
  obtain ⟨R₀, hterminalBound⟩ :=
    terminal.continuous.bounded_above_of_compact_support
      terminal.hasCompactSupport
  obtain ⟨boundary, hboundaryClamped, _hboundaryUnique⟩ :=
    exists_unique_backwardBoundaryEquation_on_Icc_global hT
      (terminal : ℝ → ℝ) (meanPathFeedback hT M rho m)
      (clampedAgeHazard hazard) terminal.continuous
      (continuous_meanPathFeedback hT M rho m)
      (continuous_clampedAgeHazard hazard hhazard) C H
      (fun t _ht => ⟨meanPathFeedback_nonneg hT m hrho hM t,
        meanPathFeedback_le hT m hrho hM t⟩)
      (fun age _hage => hclampedBounds age)
  have hboundaryOriginal :
      ∀ t : Set.Icc (0 : ℝ) T,
        boundary t =
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T 0 t.1 :=
    (backwardBoundaryEquation_clamped_iff hT (terminal : ℝ → ℝ)
      (meanPathFeedback hT M rho m) hazard boundary).1 hboundaryClamped
  have hpdmp :=
    integral_terminal_marginal_eq_initial_backwardObservable hT
      (terminal : ℝ → ℝ) (meanPathFeedback hT M rho m)
      (clampedAgeHazard hazard) terminal.continuous
      (continuous_meanPathFeedback hT M rho m)
      (continuous_clampedAgeHazard hazard hhazard) boundary C H R₀
      (fun t => ⟨meanPathFeedback_nonneg hT m hrho hM t,
        meanPathFeedback_le hT m hrho hM t⟩)
      hclampedBounds hterminalBound hboundaryClamped Γ
  have hdensity :=
    densityFromMeanPath_backward_duality hT initial (terminal : ℝ → ℝ)
      hazard hinitial hinitialCompact hinitialNegative terminal.continuous
      terminal.hasCompactSupport hhazard M rho m hfixed boundary
      hboundaryOriginal
  have hinitialMeasure :
      (∫ age,
        backwardAgeObservable (terminal : ℝ → ℝ)
          (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
          (clampedAgeHazard hazard) T age 0 ∂Γ) =
        ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            (clampedAgeHazard hazard) T age 0 * initial age := by
    exact integral_ageDensitySliceMeasure (fun a _time => initial a) 0
      hinitial.measurable.aemeasurable
      (ae_of_all _ fun age => hinitialNonneg age) _
  have hclampedRestricted :
      (∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            (clampedAgeHazard hazard) T age 0 * initial age) =
        ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
    rw [backwardAgeObservable_clamped_eq (terminal : ℝ → ℝ)
      (extendMeanPath hT boundary) (meanPathFeedback hT M rho m) hazard
      hage hT]
  have hinitialRestricted :
      (∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age) =
        ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := by
    calc
      (∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age) =
        ∫ age : ℝ,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro age hage
          have hneg : age < 0 :=
            lt_of_not_ge fun hage0 => hage hage0
          simp [hinitialNegative age hneg]
      _ = ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := by
          apply integral_congr_ae
          filter_upwards with age
          ring
  have hdensityMeasure :
      (∫ age, terminal age ∂ageDensitySliceMeasure density T) =
        ∫ age in Set.Ici (0 : ℝ), terminal age * density age T := by
    exact integral_ageDensitySliceMeasure density T
      hdensitySlice.1.aemeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with age hage
        exact hdensitySlice.2.1 age hage) terminal
  calc
    (∫ age, terminal age ∂Q) =
        ∫ age,
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            (clampedAgeHazard hazard) T age 0 ∂Γ := by
      simpa [Q, C] using hpdmp
    _ = ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            (clampedAgeHazard hazard) T age 0 * initial age := hinitialMeasure
    _ = ∫ age in Set.Ici (0 : ℝ),
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 * initial age := hclampedRestricted
    _ = ∫ age : ℝ, initial age *
          backwardAgeObservable (terminal : ℝ → ℝ)
            (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
            hazard T age 0 := hinitialRestricted
    _ = ∫ age in Set.Ici (0 : ℝ), terminal age * density age T :=
      hdensity.symm
    _ = ∫ age, terminal age ∂ageDensitySliceMeasure density T :=
      hdensityMeasure.symm

/-- The concrete PDMP attached to a nonlinear mild solution has its analytic
density slice as terminal marginal on every finite horizon. -/
theorem finiteHorizonMildSolutionRealTimeMarginal_eq_ageDensitySliceMeasure
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNonneg : ∀ x, 0 ≤ initial x)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hinitialMass : (∫ x : ℝ, initial x) = 1)
    (hhazard : Continuous hazard)
    (B rho H : ℝ) (m : ℕ) (hrho : 0 < rho)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      hazard age ∈ Set.Icc (0 : ℝ) H)
    (density : ℝ → ℝ → ℝ)
    (hsolution : IsFiniteHorizonNonlinearMildSolution hT initial hazard
      hinitial hinitialCompact hhazard B rho m density) :
    scalarAgeRealTimeMarginal
        (finiteHorizonMildSolutionRealTimeTrajectoryMeasure hT initial hazard
          hinitial hinitialCompact hhazard B rho H m hrho hhazardBound density
          hsolution) T =
      ageDensitySliceMeasure density T := by
  let M := hsolution.choose
  have hM : IsBoundedNonnegativeMeanPath M B := hsolution.choose_spec.1
  have hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M := hsolution.choose_spec.2.1
  have hdensity :
      density = densityFromMeanPath hT initial hazard M rho m :=
    hsolution.choose_spec.2.2.1
  have hidentification :=
    scalarAgeRealTimeMarginal_clamped_eq_densityFromMeanPath hT
      initial hazard hinitial hinitialCompact hinitialNonneg hinitialNegative
      hinitialMass hhazard M B rho H m hrho hM hhazardBound hfixed
  calc
    scalarAgeRealTimeMarginal
        (finiteHorizonMildSolutionRealTimeTrajectoryMeasure hT initial hazard
          hinitial hinitialCompact hhazard B rho H m hrho hhazardBound density
          hsolution) T =
      ageDensitySliceMeasure
        (densityFromMeanPath hT initial hazard M rho m) T := by
      simpa [finiteHorizonMildSolutionRealTimeTrajectoryMeasure, M] using
        hidentification
    _ = ageDensitySliceMeasure density T :=
      congrArg (fun d => ageDensitySliceMeasure d T) hdensity.symm

end

end Renewal.AgePDE
