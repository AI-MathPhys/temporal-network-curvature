import Renewal.AgePDETimeDependentCompensator
import Renewal.AgePDEMarginalDynkin

/-!
# Backward characteristic propagators for the renewal-age generator

For a deterministic multiplier `c(t)`, the backward equation is

`∂ₜu + ∂ₐu + c(t) h(a) (u(0,t) - u(a,t)) = 0`.

This file constructs its characteristic formula from a supplied boundary
trace `b(t) = u(0,t)`.  The remaining scalar equation for `b` is Volterra.
The key simplification is that along the ray `a = x + t - start`, the hazard
argument at a later time `r` is `x + r - start`, independent of the current
ray parameter.
-/

open MeasureTheory

namespace Renewal.AgePDE

noncomputable section

/-- Integrated reset intensity from `(age,start)` to a later physical
time. -/
noncomputable def backwardAgeKilling
    (multiplier hazard : ℝ → ℝ) (age start finish : ℝ) : ℝ :=
  ∫ r in start..finish,
    multiplier r * hazard (age + r - start)

/-- Backward characteristic formula with supplied reset-boundary trace
`boundary`. -/
noncomputable def backwardAgeObservable
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (horizon age time : ℝ) : ℝ :=
  terminal (age + horizon - time) *
      Real.exp (-backwardAgeKilling multiplier hazard age time horizon) +
    ∫ r in time..horizon,
      multiplier r * hazard (age + r - time) * boundary r *
        Real.exp (-backwardAgeKilling multiplier hazard age time r)

/-- Exact terminal trace of the backward characteristic formula. -/
@[simp] theorem backwardAgeObservable_terminal
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (horizon age : ℝ) :
    backwardAgeObservable terminal boundary multiplier hazard horizon
        age horizon = terminal age := by
  simp [backwardAgeObservable, backwardAgeKilling]

/-- Scalar Volterra update for the reset-boundary trace. -/
noncomputable def backwardBoundaryUpdate
    (terminal multiplier hazard : ℝ → ℝ) (horizon : ℝ)
    (boundary : ℝ → ℝ) (time : ℝ) : ℝ :=
  backwardAgeObservable terminal boundary multiplier hazard horizon 0 time

/-! ## Continuity of the scalar Volterra operator -/

/-- A continuous two-variable integrand remains continuous after integration
from its first parameter to a fixed endpoint. -/
theorem continuous_parametric_integral_from_self_to_const
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (finish : ℝ) :
    Continuous (fun start : ℝ => ∫ r in start..finish, f (start, r)) := by
  let primitive : ℝ × ℝ → ℝ := fun p =>
    ∫ r in (0 : ℝ)..p.2, f (p.1, r)
  have hprimitive : Continuous primitive := by
    dsimp [primitive]
    have hf' : Continuous
        (Function.uncurry (fun start : ℝ => fun r : ℝ => f (start, r))) := by
      simpa [Function.uncurry] using hf
    simpa only using
      (intervalIntegral.continuous_parametric_primitive_of_continuous
        (μ := volume) hf')
  have hrepr :
      (fun start : ℝ => ∫ r in start..finish, f (start, r)) =
        fun start =>
          primitive (start, finish) - primitive (start, start) := by
    funext start
    dsimp [primitive]
    symm
    exact intervalIntegral.integral_interval_sub_left
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
        (0 : ℝ) finish)
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
        (0 : ℝ) start)
  rw [hrepr]
  exact (hprimitive.comp (continuous_id.prodMk continuous_const)).sub
    (hprimitive.comp (continuous_id.prodMk continuous_id))

/-- Two-parameter version whose lower endpoint is the second component of
the parameter. -/
theorem continuous_parametric_integral_from_snd_to_const
    {f : (ℝ × ℝ) × ℝ → ℝ} (hf : Continuous f) (finish : ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      ∫ r in p.2..finish, f (p, r)) := by
  let primitive : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    ∫ r in (0 : ℝ)..p.2, f (p.1, r)
  have hprimitive : Continuous primitive := by
    dsimp [primitive]
    have hf' : Continuous
        (Function.uncurry (fun p : ℝ × ℝ => fun r : ℝ => f (p, r))) := by
      simpa [Function.uncurry] using hf
    simpa only using
      (intervalIntegral.continuous_parametric_primitive_of_continuous
        (μ := volume) hf')
  have hrepr :
      (fun p : ℝ × ℝ => ∫ r in p.2..finish, f (p, r)) =
        fun p =>
          primitive (p, finish) - primitive (p, p.2) := by
    funext p
    dsimp [primitive]
    symm
    exact intervalIntegral.integral_interval_sub_left
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
        (0 : ℝ) finish)
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
        (0 : ℝ) p.2)
  rw [hrepr]
  exact (hprimitive.comp (continuous_id.prodMk continuous_const)).sub
    (hprimitive.comp (continuous_id.prodMk continuous_snd))

/-- The age-zero killing exponent is jointly continuous in its starting and
finishing times. -/
theorem continuous_backwardAgeKilling_zero
    (multiplier hazard : ℝ → ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard) :
    Continuous (fun p : ℝ × ℝ =>
      backwardAgeKilling multiplier hazard 0 p.1 p.2) := by
  let f : ℝ × ℝ → ℝ := fun p =>
    multiplier p.2 * hazard (p.2 - p.1)
  have hf : Continuous f := by
    dsimp [f]
    exact (hmultiplier.comp continuous_snd).mul
      (hhazard.comp (continuous_snd.sub continuous_fst))
  let primitive : ℝ × ℝ → ℝ := fun p =>
    ∫ r in (0 : ℝ)..p.2, f (p.1, r)
  have hprimitive : Continuous primitive := by
    dsimp [primitive]
    have hf' : Continuous
        (Function.uncurry (fun start : ℝ => fun r : ℝ => f (start, r))) := by
      simpa [Function.uncurry] using hf
    simpa only using
      (intervalIntegral.continuous_parametric_primitive_of_continuous
        (μ := volume) hf')
  have hrepr :
      (fun p : ℝ × ℝ =>
        backwardAgeKilling multiplier hazard 0 p.1 p.2) =
        fun p => primitive p - primitive (p.1, p.1) := by
    funext p
    unfold backwardAgeKilling
    dsimp [primitive, f]
    simp only [zero_add]
    have hcontp : Continuous (fun r : ℝ =>
        multiplier r * hazard (r - p.1)) := by
      exact hmultiplier.mul (hhazard.comp (continuous_id.sub continuous_const))
    exact (intervalIntegral.integral_interval_sub_left
      (hcontp.intervalIntegrable (0 : ℝ) p.2)
      (hcontp.intervalIntegrable (0 : ℝ) p.1)).symm
  rw [hrepr]
  exact hprimitive.sub
    (hprimitive.comp (continuous_fst.prodMk continuous_fst))

/-- Joint continuity of the killing exponent in initial age, starting time,
and finishing time. -/
theorem continuous_backwardAgeKilling
    (multiplier hazard : ℝ → ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard) :
    Continuous (fun p : (ℝ × ℝ) × ℝ =>
      backwardAgeKilling multiplier hazard p.1.1 p.1.2 p.2) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    multiplier p.2 * hazard (p.1.1 + p.2 - p.1.2)
  have hf : Continuous f := by
    dsimp [f]
    exact (hmultiplier.comp continuous_snd).mul
      (hhazard.comp
        ((continuous_fst.comp continuous_fst).add continuous_snd |>.sub
          (continuous_snd.comp continuous_fst)))
  let primitive : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    ∫ r in (0 : ℝ)..p.2, f (p.1, r)
  have hprimitive : Continuous primitive := by
    dsimp [primitive]
    have hf' : Continuous
        (Function.uncurry (fun p : ℝ × ℝ => fun r : ℝ => f (p, r))) := by
      simpa [Function.uncurry] using hf
    simpa only using
      (intervalIntegral.continuous_parametric_primitive_of_continuous
        (μ := volume) hf')
  have hrepr :
      (fun p : (ℝ × ℝ) × ℝ =>
        backwardAgeKilling multiplier hazard p.1.1 p.1.2 p.2) =
        fun p => primitive p - primitive (p.1, p.1.2) := by
    funext p
    unfold backwardAgeKilling
    dsimp [primitive, f]
    have hcontp : Continuous (fun r : ℝ =>
        multiplier r * hazard (p.1.1 + r - p.1.2)) := by
      exact hmultiplier.mul
        (hhazard.comp
          ((continuous_const.add continuous_id).sub continuous_const))
    exact (intervalIntegral.integral_interval_sub_left
      (hcontp.intervalIntegrable (0 : ℝ) p.2)
      (hcontp.intervalIntegrable (0 : ℝ) p.1.2)).symm
  rw [hrepr]
  exact hprimitive.sub
    (hprimitive.comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_fst)))

/-- Joint continuity of the supplied-boundary backward characteristic
observable. -/
theorem continuous_backwardAgeObservable
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal) (hboundary : Continuous boundary)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (horizon : ℝ) :
    Continuous (Function.uncurry
      (backwardAgeObservable terminal boundary multiplier hazard horizon)) := by
  have hkilling := continuous_backwardAgeKilling multiplier hazard
    hmultiplier hhazard
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    multiplier p.2 * hazard (p.1.1 + p.2 - p.1.2) * boundary p.2 *
      Real.exp
        (-backwardAgeKilling multiplier hazard p.1.1 p.1.2 p.2)
  have hf : Continuous f := by
    dsimp [f]
    exact ((((hmultiplier.comp continuous_snd).mul
      (hhazard.comp
        ((continuous_fst.comp continuous_fst).add continuous_snd |>.sub
          (continuous_snd.comp continuous_fst)))).mul
      (hboundary.comp continuous_snd)).mul
      (Real.continuous_exp.comp hkilling.neg))
  unfold backwardAgeObservable
  exact ((hterminal.comp
    ((continuous_fst.add continuous_const).sub continuous_snd)).mul
      (Real.continuous_exp.comp
        ((hkilling.comp
          (continuous_id.prodMk continuous_const)).neg))).add
    (continuous_parametric_integral_from_snd_to_const hf horizon)

/-- The age-zero Volterra update is continuous in its time argument whenever
all supplied traces are continuous. -/
theorem continuous_backwardBoundaryUpdate
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal) (hboundary : Continuous boundary)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (horizon : ℝ) :
    Continuous
      (backwardBoundaryUpdate terminal multiplier hazard horizon boundary) := by
  have hkilling := continuous_backwardAgeKilling_zero multiplier hazard
    hmultiplier hhazard
  let f : ℝ × ℝ → ℝ := fun p =>
    multiplier p.2 * hazard (p.2 - p.1) * boundary p.2 *
      Real.exp (-backwardAgeKilling multiplier hazard 0 p.1 p.2)
  have hf : Continuous f := by
    dsimp [f]
    exact (((hmultiplier.comp continuous_snd).mul
      (hhazard.comp (continuous_snd.sub continuous_fst))).mul
      (hboundary.comp continuous_snd)).mul
      (Real.continuous_exp.comp (hkilling.neg))
  unfold backwardBoundaryUpdate backwardAgeObservable
  simp only [zero_add]
  exact ((hterminal.comp (continuous_const.sub continuous_id)).mul
    (Real.continuous_exp.comp
      ((hkilling.comp (continuous_id.prodMk continuous_const)).neg))).add
    (continuous_parametric_integral_from_self_to_const hf horizon)

/-! ## Bounded characteristic extension outside a physical time slab -/

/-- Extend a backward observable outside `[0,T]` by following its age
characteristic to the projected time.  Along every characteristic this is
just composition with `projIcc`, so it is constant before time zero and
after time `T`. -/
noncomputable def backwardAgeObservableOnSlab {T : ℝ} (hT : 0 ≤ T)
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (age time : ℝ) : ℝ :=
  let projected := (Set.projIcc 0 T hT time : ℝ)
  backwardAgeObservable terminal boundary multiplier hazard T
    (scalarAgeFlow age (projected - time)) projected

@[simp] theorem backwardAgeObservableOnSlab_apply_of_mem {T : ℝ}
    (hT : 0 ≤ T) (terminal boundary multiplier hazard : ℝ → ℝ)
    (age : ℝ) {time : ℝ} (htime : time ∈ Set.Icc (0 : ℝ) T) :
    backwardAgeObservableOnSlab hT terminal boundary multiplier hazard
        age time =
      backwardAgeObservable terminal boundary multiplier hazard T age time := by
  simp [backwardAgeObservableOnSlab, Set.projIcc_of_mem hT htime,
    scalarAgeFlow]

/-- Joint continuity of the characteristic extension. -/
theorem continuous_backwardAgeObservableOnSlab {T : ℝ} (hT : 0 ≤ T)
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal) (hboundary : Continuous boundary)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard) :
    Continuous (Function.uncurry
      (backwardAgeObservableOnSlab hT terminal boundary multiplier hazard)) := by
  have hprojected : Continuous (fun p : ℝ × ℝ =>
      (Set.projIcc 0 T hT p.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
  have hargs : Continuous (fun p : ℝ × ℝ =>
      (scalarAgeFlow p.1
          ((Set.projIcc 0 T hT p.2 : ℝ) - p.2),
        (Set.projIcc 0 T hT p.2 : ℝ))) := by
    unfold scalarAgeFlow
    exact ((continuous_fst.add (hprojected.sub continuous_snd)).prodMk
      hprojected)
  exact (continuous_backwardAgeObservable terminal boundary multiplier hazard
    hterminal hboundary hmultiplier hhazard T).comp hargs

/-- Along one age characteristic, the slab extension is the original
backward ray evaluated at the projected physical time. -/
theorem backwardAgeObservableOnSlab_on_ray {T : ℝ} (hT : 0 ≤ T)
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (x start s : ℝ) :
    backwardAgeObservableOnSlab hT terminal boundary multiplier hazard
        (scalarAgeFlow x (s - start)) s =
      backwardAgeObservable terminal boundary multiplier hazard T
        (scalarAgeFlow x
          ((Set.projIcc 0 T hT s : ℝ) - start))
        (Set.projIcc 0 T hT s : ℝ) := by
  unfold backwardAgeObservableOnSlab
  apply congrArg (fun age =>
    backwardAgeObservable terminal boundary multiplier hazard T age
      (Set.projIcc 0 T hT s : ℝ))
  unfold scalarAgeFlow
  ring

/-- Every characteristic trace of the slab extension is continuous on the
whole real line. -/
theorem continuous_backwardAgeObservableOnSlab_on_ray {T : ℝ} (hT : 0 ≤ T)
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal) (hboundary : Continuous boundary)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (x start : ℝ) :
    Continuous (fun s =>
      backwardAgeObservableOnSlab hT terminal boundary multiplier hazard
        (scalarAgeFlow x (s - start)) s) := by
  exact (continuous_backwardAgeObservableOnSlab hT terminal boundary
    multiplier hazard hterminal hboundary hmultiplier hhazard).comp
      ((continuous_const.add
        (continuous_id.sub continuous_const)).prodMk continuous_id)

/-- Nonnegativity of a killing exponent over an increasing time interval. -/
theorem backwardAgeKilling_nonneg
    (multiplier hazard : ℝ → ℝ)
    (hmultiplier : ∀ t, 0 ≤ multiplier t)
    (hhazard : ∀ age, 0 ≤ hazard age)
    {age start finish : ℝ} (hstart : start ≤ finish) :
    0 ≤ backwardAgeKilling multiplier hazard age start finish := by
  unfold backwardAgeKilling
  apply intervalIntegral.integral_nonneg hstart
  intro r _hr
  exact mul_nonneg (hmultiplier r) (hhazard (age + r - start))

/-- Uniform bound for the characteristic slab extension. -/
theorem norm_backwardAgeObservableOnSlab_le {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (boundary : FiniteHorizonMeanPath T)
    (C H R₀ : ℝ)
    (hmultiplier : ∀ t, multiplier t ∈ Set.Icc (0 : ℝ) C)
    (hhazard : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hterminal : ∀ age, ‖terminal age‖ ≤ R₀)
    (age time : ℝ) :
    ‖backwardAgeObservableOnSlab hT terminal (extendMeanPath hT boundary)
        multiplier hazard age time‖ ≤
      R₀ + C * H * ‖boundary‖ * T := by
  let projected : ℝ := Set.projIcc 0 T hT time
  let adjusted : ℝ := scalarAgeFlow age (projected - time)
  have hp : projected ∈ Set.Icc (0 : ℝ) T :=
    (Set.projIcc 0 T hT time).property
  have hC : 0 ≤ C := (hmultiplier 0).1.trans (hmultiplier 0).2
  have hH : 0 ≤ H := (hhazard 0).1.trans (hhazard 0).2
  have hk0 (finish : ℝ) (hfinish : finish ∈ Set.Icc projected T) :
      0 ≤ backwardAgeKilling multiplier hazard adjusted projected finish :=
    backwardAgeKilling_nonneg multiplier hazard
      (fun t => (hmultiplier t).1) (fun a => (hhazard a).1) hfinish.1
  let f : ℝ → ℝ := fun r =>
    multiplier r * hazard (adjusted + r - projected) *
      extendMeanPath hT boundary r *
        Real.exp
          (-backwardAgeKilling multiplier hazard adjusted projected r)
  have hpoint : ∀ r ∈ Set.uIoc projected T,
      ‖f r‖ ≤ C * H * ‖boundary‖ := by
    intro r hr
    rw [Set.uIoc_of_le hp.2] at hr
    have hrIcc : r ∈ Set.Icc projected T := ⟨hr.1.le, hr.2⟩
    have hexp :
        Real.exp
          (-backwardAgeKilling multiplier hazard adjusted projected r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hk0 r hrIcc))
    have hboundaryNorm : ‖extendMeanPath hT boundary r‖ ≤ ‖boundary‖ := by
      unfold extendMeanPath
      exact ContinuousMap.norm_coe_le_norm boundary _
    have hboundaryAbs :
        |extendMeanPath hT boundary r| ≤ ‖boundary‖ := by
      simpa [Real.norm_eq_abs] using hboundaryNorm
    dsimp [f]
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (hmultiplier r).1,
      abs_of_nonneg (hhazard (adjusted + r - projected)).1,
      abs_of_pos (Real.exp_pos _)]
    calc
      multiplier r * hazard (adjusted + r - projected) *
          |extendMeanPath hT boundary r| *
          Real.exp
            (-backwardAgeKilling multiplier hazard adjusted projected r) ≤
        C * H * ‖boundary‖ * 1 := by
          gcongr
          · exact (hhazard (adjusted + r - projected)).1
          · exact (hmultiplier r).2
          · exact (hhazard (adjusted + r - projected)).2
      _ = C * H * ‖boundary‖ := by ring
  have hintegral :=
    intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  unfold backwardAgeObservableOnSlab
  change ‖terminal (adjusted + T - projected) *
        Real.exp
          (-backwardAgeKilling multiplier hazard adjusted projected T) +
      ∫ r in projected..T, f r‖ ≤ _
  calc
    ‖terminal (adjusted + T - projected) *
          Real.exp
            (-backwardAgeKilling multiplier hazard adjusted projected T) +
        ∫ r in projected..T, f r‖ ≤
      ‖terminal (adjusted + T - projected) *
          Real.exp
            (-backwardAgeKilling multiplier hazard adjusted projected T)‖ +
        ‖∫ r in projected..T, f r‖ := norm_add_le _ _
    _ ≤ R₀ * 1 + (C * H * ‖boundary‖) * |T - projected| := by
      apply add_le_add
      · have hterminalAbs :
            |terminal (adjusted + T - projected)| ≤ R₀ := by
          simpa [Real.norm_eq_abs] using
            hterminal (adjusted + T - projected)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul hterminalAbs (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (hk0 T ⟨hp.2, le_rfl⟩)))
          (Real.exp_pos _).le (by
            exact (le_trans (abs_nonneg _) hterminalAbs))
      · exact hintegral
    _ ≤ R₀ + C * H * ‖boundary‖ * T := by
      rw [mul_one, abs_of_nonneg (sub_nonneg.mpr hp.2)]
      have hfactor : 0 ≤ C * H * ‖boundary‖ := by positivity
      calc
        R₀ + C * H * ‖boundary‖ * (T - projected) ≤
            R₀ + C * H * ‖boundary‖ * T := by
          gcongr
          exact sub_le_self T hp.1
        _ = R₀ + C * H * ‖boundary‖ * T := rfl

/-- The age-zero Volterra operator on continuous paths over `[0,T]`. -/
noncomputable def backwardBoundaryMap {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard) :
    FiniteHorizonMeanPath T → FiniteHorizonMeanPath T := fun boundary =>
  ⟨fun t =>
      backwardBoundaryUpdate terminal multiplier hazard T
        (extendMeanPath hT boundary) t.1,
    (continuous_backwardBoundaryUpdate terminal (extendMeanPath hT boundary)
      multiplier hazard hterminal (continuous_extendMeanPath hT boundary)
      hmultiplier hhazard T).comp continuous_subtype_val⟩

@[simp] theorem backwardBoundaryMap_apply {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (boundary : FiniteHorizonMeanPath T) (t : Set.Icc (0 : ℝ) T) :
    backwardBoundaryMap hT terminal multiplier hazard hterminal hmultiplier
        hhazard boundary t =
      backwardBoundaryUpdate terminal multiplier hazard T
        (extendMeanPath hT boundary) t.1 := rfl

/-- Sup-norm contraction coefficient of the boundary Volterra operator on
`[0,T]` under the displayed multiplier and hazard bounds. -/
noncomputable def backwardBoundaryContractionCoefficient
    (T C H : ℝ) : ℝ := T * C * H

/-- The boundary Volterra operator is Lipschitz in the supplied boundary
trace.  Positivity of the rate makes the survival factor at most one. -/
theorem abs_backwardBoundaryUpdate_sub_le_dist {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (boundary₁ boundary₂ : FiniteHorizonMeanPath T)
    {C H : ℝ}
    (hmultiplierBound : ∀ r ∈ Set.Icc (0 : ℝ) T,
      multiplier r ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ a ∈ Set.Icc (0 : ℝ) T,
      hazard a ∈ Set.Icc (0 : ℝ) H)
    (t : Set.Icc (0 : ℝ) T) :
    |backwardBoundaryUpdate terminal multiplier hazard T
          (extendMeanPath hT boundary₁) t.1 -
        backwardBoundaryUpdate terminal multiplier hazard T
          (extendMeanPath hT boundary₂) t.1| ≤
      backwardBoundaryContractionCoefficient T C H *
        dist boundary₁ boundary₂ := by
  let k : ℝ → ℝ := fun r =>
    backwardAgeKilling multiplier hazard 0 t.1 r
  let f₁ : ℝ → ℝ := fun r =>
    multiplier r * hazard (r - t.1) *
      extendMeanPath hT boundary₁ r * Real.exp (-k r)
  let f₂ : ℝ → ℝ := fun r =>
    multiplier r * hazard (r - t.1) *
      extendMeanPath hT boundary₂ r * Real.exp (-k r)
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
  unfold backwardBoundaryUpdate backwardAgeObservable
  simp only [zero_add]
  change |(_ + ∫ r in t.1..T, f₁ r) -
      (_ + ∫ r in t.1..T, f₂ r)| ≤ _
  rw [show ∀ A B C : ℝ, (A + B) - (A + C) = B - C by
    intro A B C
    ring]
  rw [← intervalIntegral.integral_sub
    (hf₁.intervalIntegrable t.1 T) (hf₂.intervalIntegrable t.1 T)]
  rw [← Real.norm_eq_abs]
  have hC : 0 ≤ C :=
    (hmultiplierBound 0 ⟨le_rfl, hT⟩).1.trans
      (hmultiplierBound 0 ⟨le_rfl, hT⟩).2
  have hH : 0 ≤ H :=
    (hhazardBound 0 ⟨le_rfl, hT⟩).1.trans
      (hhazardBound 0 ⟨le_rfl, hT⟩).2
  have hpoint : ∀ r ∈ Set.uIoc t.1 T,
      ‖f₁ r - f₂ r‖ ≤ C * H * dist boundary₁ boundary₂ := by
    intro r hr
    rw [Set.uIoc_of_le t.property.2] at hr
    have hrIcc : r ∈ Set.Icc (0 : ℝ) T :=
      ⟨t.property.1.trans hr.1.le, hr.2⟩
    have hageIcc : r - t.1 ∈ Set.Icc (0 : ℝ) T :=
      ⟨sub_nonneg.mpr hr.1.le, by linarith [hr.2, t.property.1]⟩
    have hk0 : 0 ≤ k r := by
      dsimp [k, backwardAgeKilling]
      simp only [zero_add]
      apply intervalIntegral.integral_nonneg hr.1.le
      intro u hu
      have huIcc : u ∈ Set.Icc (0 : ℝ) T :=
        ⟨t.property.1.trans hu.1, hu.2.trans hr.2⟩
      have huAgeIcc : u - t.1 ∈ Set.Icc (0 : ℝ) T :=
        ⟨sub_nonneg.mpr hu.1, by linarith [hu.2, hr.2, t.property.1]⟩
      exact mul_nonneg (hmultiplierBound u huIcc).1
        (hhazardBound (u - t.1) huAgeIcc).1
    have hexp : Real.exp (-k r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
    have hmulAbs : |multiplier r| ≤ C := by
      rw [abs_of_nonneg (hmultiplierBound r hrIcc).1]
      exact (hmultiplierBound r hrIcc).2
    have hhazAbs : |hazard (r - t.1)| ≤ H := by
      rw [abs_of_nonneg (hhazardBound (r - t.1) hageIcc).1]
      exact (hhazardBound (r - t.1) hageIcc).2
    have hboundary :
        |extendMeanPath hT boundary₁ r -
          extendMeanPath hT boundary₂ r| ≤ dist boundary₁ boundary₂ :=
      abs_extendMeanPath_sub_le_dist hT boundary₁ boundary₂ r
    rw [Real.norm_eq_abs]
    dsimp [f₁, f₂]
    rw [show multiplier r * hazard (r - t.1) *
          extendMeanPath hT boundary₁ r * Real.exp (-k r) -
        multiplier r * hazard (r - t.1) *
          extendMeanPath hT boundary₂ r * Real.exp (-k r) =
        multiplier r * hazard (r - t.1) *
          (extendMeanPath hT boundary₁ r -
            extendMeanPath hT boundary₂ r) * Real.exp (-k r) by ring]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |multiplier r| * |hazard (r - t.1)| *
          |extendMeanPath hT boundary₁ r -
            extendMeanPath hT boundary₂ r| * Real.exp (-k r) ≤
          C * H * dist boundary₁ boundary₂ * 1 := by
        gcongr
      _ = C * H * dist boundary₁ boundary₂ := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  calc
    ‖∫ (r : ℝ) in t.1..T, f₁ r - f₂ r‖ ≤
        (C * H * dist boundary₁ boundary₂) * |T - t.1| := hnorm
    _ ≤ backwardBoundaryContractionCoefficient T C H *
          dist boundary₁ boundary₂ := by
      unfold backwardBoundaryContractionCoefficient
      rw [abs_of_nonneg (sub_nonneg.mpr t.property.2)]
      have hfactor :
          0 ≤ C * H * dist boundary₁ boundary₂ := by positivity
      calc
        C * H * dist boundary₁ boundary₂ * (T - t.1) ≤
            C * H * dist boundary₁ boundary₂ * T :=
          mul_le_mul_of_nonneg_left (by linarith [t.property.1]) hfactor
        _ = T * C * H * dist boundary₁ boundary₂ := by ring

/-- On a short enough slab, the boundary Volterra operator is a strict
contraction of the complete space of continuous traces. -/
theorem backwardBoundaryMap_contracting {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (C H : ℝ)
    (hmultiplierBound : ∀ r ∈ Set.Icc (0 : ℝ) T,
      multiplier r ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ a ∈ Set.Icc (0 : ℝ) T,
      hazard a ∈ Set.Icc (0 : ℝ) H)
    (hcontract : backwardBoundaryContractionCoefficient T C H < 1) :
    ContractingWith
      (⟨backwardBoundaryContractionCoefficient T C H, by
        unfold backwardBoundaryContractionCoefficient
        have hC : 0 ≤ C :=
          (hmultiplierBound 0 ⟨le_rfl, hT⟩).1.trans
            (hmultiplierBound 0 ⟨le_rfl, hT⟩).2
        have hH : 0 ≤ H :=
          (hhazardBound 0 ⟨le_rfl, hT⟩).1.trans
            (hhazardBound 0 ⟨le_rfl, hT⟩).2
        positivity⟩ : NNReal)
      (backwardBoundaryMap hT terminal multiplier hazard hterminal
        hmultiplier hhazard) := by
  constructor
  · exact_mod_cast hcontract
  · apply LipschitzWith.of_dist_le_mul
    intro boundary₁ boundary₂
    have hC : 0 ≤ C :=
      (hmultiplierBound 0 ⟨le_rfl, hT⟩).1.trans
        (hmultiplierBound 0 ⟨le_rfl, hT⟩).2
    have hH : 0 ≤ H :=
      (hhazardBound 0 ⟨le_rfl, hT⟩).1.trans
        (hhazardBound 0 ⟨le_rfl, hT⟩).2
    rw [ContinuousMap.dist_le
      (mul_nonneg (by
        unfold backwardBoundaryContractionCoefficient
        positivity) dist_nonneg)]
    intro t
    rw [Real.dist_eq]
    exact abs_backwardBoundaryUpdate_sub_le_dist hT terminal multiplier
      hazard hmultiplier hhazard boundary₁ boundary₂ hmultiplierBound
      hhazardBound t

/-- Existence and uniqueness of the continuous reset-boundary trace on a
short horizon. -/
theorem exists_unique_backwardBoundaryMap_fixedPoint {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (C H : ℝ)
    (hmultiplierBound : ∀ r ∈ Set.Icc (0 : ℝ) T,
      multiplier r ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ a ∈ Set.Icc (0 : ℝ) T,
      hazard a ∈ Set.Icc (0 : ℝ) H)
    (hcontract : backwardBoundaryContractionCoefficient T C H < 1) :
    ∃! boundary : FiniteHorizonMeanPath T,
      Function.IsFixedPt
        (backwardBoundaryMap hT terminal multiplier hazard hterminal
          hmultiplier hhazard) boundary := by
  have hc := backwardBoundaryMap_contracting hT terminal multiplier hazard
    hterminal hmultiplier hhazard C H hmultiplierBound hhazardBound hcontract
  let F := backwardBoundaryMap hT terminal multiplier hazard hterminal
    hmultiplier hhazard
  refine ⟨ContractingWith.fixedPoint F hc, hc.fixedPoint_isFixedPt, ?_⟩
  intro boundary hboundary
  exact hc.fixedPoint_unique hboundary

/-- Equivalent pointwise form of the short-horizon fixed-point theorem. -/
theorem exists_unique_backwardBoundaryEquation_on_Icc {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminal : Continuous terminal)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (C H : ℝ)
    (hmultiplierBound : ∀ r ∈ Set.Icc (0 : ℝ) T,
      multiplier r ∈ Set.Icc (0 : ℝ) C)
    (hhazardBound : ∀ a ∈ Set.Icc (0 : ℝ) T,
      hazard a ∈ Set.Icc (0 : ℝ) H)
    (hcontract : backwardBoundaryContractionCoefficient T C H < 1) :
    ∃! boundary : FiniteHorizonMeanPath T,
      ∀ t : Set.Icc (0 : ℝ) T,
        boundary t =
          backwardAgeObservable terminal (extendMeanPath hT boundary)
            multiplier hazard T 0 t.1 := by
  obtain ⟨boundary, hfixed, hunique⟩ :=
    exists_unique_backwardBoundaryMap_fixedPoint hT terminal multiplier hazard
      hterminal hmultiplier hhazard C H hmultiplierBound hhazardBound hcontract
  refine ⟨boundary, ?_, ?_⟩
  · intro t
    have heval := congrArg
      (fun b : FiniteHorizonMeanPath T => b t) hfixed
    exact heval.symm
  · intro other hother
    apply hunique
    ext t
    exact (hother t).symm

/-- A fixed point of the scalar boundary update is exactly the
self-consistency condition used in the backward generator theorem. -/
theorem backwardBoundaryUpdate_fixed_iff
    (terminal boundary multiplier hazard : ℝ → ℝ) (horizon : ℝ) :
    backwardBoundaryUpdate terminal multiplier hazard horizon boundary =
        boundary ↔
      ∀ time,
        boundary time =
          backwardAgeObservable terminal boundary multiplier hazard horizon
            0 time := by
  unfold backwardBoundaryUpdate
  constructor
  · intro h time
    exact (congrFun h time).symm
  · intro h
    funext time
    exact (h time).symm

/-- On an age characteristic, the killing integrand has a fixed spatial
argument. -/
theorem backwardAgeKilling_on_ray
    (multiplier hazard : ℝ → ℝ) (x start s finish : ℝ) :
    backwardAgeKilling multiplier hazard
        (scalarAgeFlow x (s - start)) s finish =
      ∫ r in s..finish,
        multiplier r * hazard (x + r - start) := by
  unfold backwardAgeKilling scalarAgeFlow
  congr 1
  funext r
  congr 2
  ring

/-- The terminal point reached from one characteristic is independent of
the intermediate physical time. -/
theorem backward_terminal_argument_on_ray
    (x start s horizon : ℝ) :
    scalarAgeFlow x (s - start) + horizon - s =
      x + horizon - start := by
  unfold scalarAgeFlow
  ring

/-- Ray form of the backward observable. -/
theorem backwardAgeObservable_on_ray
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (horizon x start s : ℝ) :
    backwardAgeObservable terminal boundary multiplier hazard horizon
        (scalarAgeFlow x (s - start)) s =
      terminal (x + horizon - start) *
        Real.exp (-(∫ r in s..horizon,
          multiplier r * hazard (x + r - start))) +
      ∫ r in s..horizon,
        multiplier r * hazard (x + r - start) * boundary r *
          Real.exp (-(∫ u in s..r,
            multiplier u * hazard (x + u - start))) := by
  unfold backwardAgeObservable
  rw [backward_terminal_argument_on_ray]
  rw [backwardAgeKilling_on_ray]
  apply congrArg₂ (· + ·) rfl
  apply intervalIntegral.integral_congr
  intro r _hr
  simp only
  have harg :
      scalarAgeFlow x (s - start) + r - s =
        x + r - start := by
    unfold scalarAgeFlow
    ring
  rw [harg]
  rw [backwardAgeKilling_on_ray]

/-- Primitive of the fixed ray intensity. -/
noncomputable def backwardRayPrimitive
    (multiplier hazard : ℝ → ℝ) (x start s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, multiplier r * hazard (x + r - start)

/-- Integrating a continuous ray intensity between two times is the
difference of its anchored primitives. -/
theorem backwardRay_integral_eq_primitive_sub
    (multiplier hazard : ℝ → ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (x start s finish : ℝ) :
    (∫ r in s..finish, multiplier r * hazard (x + r - start)) =
      backwardRayPrimitive multiplier hazard x start finish -
        backwardRayPrimitive multiplier hazard x start s := by
  let q : ℝ → ℝ := fun r =>
    multiplier r * hazard (x + r - start)
  have hq : Continuous q := by
    dsimp [q]
    fun_prop
  have hleft : IntervalIntegrable q volume 0 s :=
    hq.intervalIntegrable _ _
  have hright : IntervalIntegrable q volume s finish :=
    hq.intervalIntegrable _ _
  have hadd :=
    intervalIntegral.integral_add_adjacent_intervals hleft hright
  dsimp [q] at hadd
  unfold backwardRayPrimitive
  linarith

/-- Integrating-factor representation of the backward observable along a
ray. -/
theorem backwardAgeObservable_on_ray_integratingFactor
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (horizon x start s : ℝ) :
    backwardAgeObservable terminal boundary multiplier hazard horizon
        (scalarAgeFlow x (s - start)) s =
      Real.exp (backwardRayPrimitive multiplier hazard x start s) *
        (terminal (x + horizon - start) *
            Real.exp (-backwardRayPrimitive multiplier hazard x start horizon) +
          ∫ r in s..horizon,
            multiplier r * hazard (x + r - start) * boundary r *
              Real.exp
                (-backwardRayPrimitive multiplier hazard x start r)) := by
  rw [backwardAgeObservable_on_ray]
  have hkill (finish : ℝ) :
      (∫ r in s..finish,
        multiplier r * hazard (x + r - start)) =
      backwardRayPrimitive multiplier hazard x start finish -
        backwardRayPrimitive multiplier hazard x start s :=
    backwardRay_integral_eq_primitive_sub multiplier hazard
      hmultiplier hhazard x start s finish
  rw [hkill horizon]
  have hexp (finish : ℝ) :
      Real.exp
          (-(backwardRayPrimitive multiplier hazard x start finish -
            backwardRayPrimitive multiplier hazard x start s)) =
        Real.exp (backwardRayPrimitive multiplier hazard x start s) *
          Real.exp
            (-backwardRayPrimitive multiplier hazard x start finish) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp horizon]
  have hintegrand :
      (fun r =>
        multiplier r * hazard (x + r - start) * boundary r *
          Real.exp (-(∫ u in s..r,
            multiplier u * hazard (x + u - start)))) =
      fun r =>
        Real.exp (backwardRayPrimitive multiplier hazard x start s) *
          (multiplier r * hazard (x + r - start) * boundary r *
            Real.exp
              (-backwardRayPrimitive multiplier hazard x start r)) := by
    funext r
    rw [hkill r, hexp r]
    ring
  rw [hintegrand, intervalIntegral.integral_const_mul]
  ring

/-- The supplied-boundary backward formula satisfies the transport equation
along every age characteristic. -/
theorem backwardAgeObservable_on_ray_hasDerivAt
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (hboundary : Continuous boundary)
    (horizon x start s : ℝ) :
    HasDerivAt
      (fun u =>
        backwardAgeObservable terminal boundary multiplier hazard horizon
          (scalarAgeFlow x (u - start)) u)
      (multiplier s * hazard (x + s - start) *
        (backwardAgeObservable terminal boundary multiplier hazard horizon
          (scalarAgeFlow x (s - start)) s - boundary s)) s := by
  let q : ℝ → ℝ := fun r =>
    multiplier r * hazard (x + r - start)
  let Q : ℝ → ℝ := fun r =>
    backwardRayPrimitive multiplier hazard x start r
  let constant : ℝ :=
    terminal (x + horizon - start) *
      Real.exp (-backwardRayPrimitive multiplier hazard x start horizon)
  let g : ℝ → ℝ := fun r =>
    q r * boundary r * Real.exp (-Q r)
  let F : ℝ → ℝ := fun u =>
    constant + ∫ r in u..horizon, g r
  have hq : Continuous q := by
    dsimp [q]
    fun_prop
  have hQ (u : ℝ) : HasDerivAt Q (q u) u := by
    dsimp [Q, q, backwardRayPrimitive]
    exact intervalIntegral.integral_hasDerivAt_right
      (hq.intervalIntegrable _ _)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter
      hq.continuousAt
  have hQcont : Continuous Q :=
    continuous_iff_continuousAt.mpr fun u => (hQ u).continuousAt
  have hg : Continuous g := by
    dsimp [g]
    exact (hq.mul hboundary).mul (Real.continuous_exp.comp hQcont.neg)
  have hF : HasDerivAt F (-g s) s := by
    dsimp [F]
    convert (hasDerivAt_const s constant).add
      (intervalIntegral.integral_hasDerivAt_left
        (hg.intervalIntegrable _ _)
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter
        hg.continuousAt)
      using 1
    simp
  have hexpQ : HasDerivAt (fun u => Real.exp (Q u))
      (q s * Real.exp (Q s)) s := by
    convert (hQ s).exp using 1
    ring
  have hproduct : HasDerivAt (fun u => Real.exp (Q u) * F u)
      (q s * (Real.exp (Q s) * F s - boundary s)) s := by
    convert hexpQ.mul hF using 1
    dsimp [g]
    have hexpcancel :
        Real.exp (Q s) * Real.exp (-Q s) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [show Real.exp (Q s) *
          -(q s * boundary s * Real.exp (-Q s)) =
        -(q s * boundary s) *
          (Real.exp (Q s) * Real.exp (-Q s)) by ring]
    rw [hexpcancel]
    ring
  have hfun :
      (fun u =>
        backwardAgeObservable terminal boundary multiplier hazard horizon
          (scalarAgeFlow x (u - start)) u) =
      fun u => Real.exp (Q u) * F u := by
    funext u
    simpa [Q, F, constant, q, g] using
      backwardAgeObservable_on_ray_integratingFactor
        terminal boundary multiplier hazard hmultiplier hhazard
        horizon x start u
  rw [hfun]
  convert hproduct using 1
  · dsimp [q]
    congr 2
    exact congrFun hfun s

/-- If the supplied boundary trace is self-consistent at age zero, the
backward characteristic formula solves the full backward generator equation
along every ray. -/
theorem backwardAgeObservable_on_ray_generator
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (hboundary : Continuous boundary)
    (horizon : ℝ)
    (hboundaryEq : ∀ t,
      boundary t =
        backwardAgeObservable terminal boundary multiplier hazard horizon
          0 t)
    (x start s : ℝ) :
    HasDerivAt
      (fun u =>
        backwardAgeObservable terminal boundary multiplier hazard horizon
          (scalarAgeFlow x (u - start)) u)
      (-scalarAgeTimeJumpGenerator multiplier hazard
        (backwardAgeObservable terminal boundary multiplier hazard horizon)
        (scalarAgeFlow x (s - start), s)) s := by
  have hderiv := backwardAgeObservable_on_ray_hasDerivAt
    terminal boundary multiplier hazard hmultiplier hhazard hboundary
    horizon x start s
  convert hderiv using 1
  unfold scalarAgeTimeJumpGenerator
  rw [← hboundaryEq s]
  have harg :
      scalarAgeFlow x (s - start) = x + s - start := by
    unfold scalarAgeFlow
    ring
  rw [harg]
  ring

/-- Pointwise version of the generator theorem.  Only self-consistency at the
physical time where the derivative is evaluated is needed. -/
theorem backwardAgeObservable_on_ray_generator_at
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (hboundary : Continuous boundary)
    (horizon : ℝ) {s : ℝ}
    (hboundaryEq :
      boundary s =
        backwardAgeObservable terminal boundary multiplier hazard horizon
          0 s)
    (x start : ℝ) :
    HasDerivAt
      (fun u =>
        backwardAgeObservable terminal boundary multiplier hazard horizon
          (scalarAgeFlow x (u - start)) u)
      (-scalarAgeTimeJumpGenerator multiplier hazard
        (backwardAgeObservable terminal boundary multiplier hazard horizon)
        (scalarAgeFlow x (s - start), s)) s := by
  have hderiv := backwardAgeObservable_on_ray_hasDerivAt
    terminal boundary multiplier hazard hmultiplier hhazard hboundary
    horizon x start s
  convert hderiv using 1
  unfold scalarAgeTimeJumpGenerator
  rw [← hboundaryEq]
  have harg :
      scalarAgeFlow x (s - start) = x + s - start := by
    unfold scalarAgeFlow
    ring
  rw [harg]
  ring

/-- At an interior physical time, the characteristic derivative of the slab
extension is the same as that of the original backward observable. -/
theorem backwardAgeObservableOnSlab_on_ray_hasDerivAt {T : ℝ} (hT : 0 ≤ T)
    (terminal boundary multiplier hazard : ℝ → ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (hboundary : Continuous boundary)
    (x start : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt
      (fun u =>
        backwardAgeObservableOnSlab hT terminal boundary multiplier hazard
          (scalarAgeFlow x (u - start)) u)
      (multiplier s * hazard (x + s - start) *
        (backwardAgeObservableOnSlab hT terminal boundary multiplier hazard
          (scalarAgeFlow x (s - start)) s - boundary s)) s := by
  have horiginal := backwardAgeObservable_on_ray_hasDerivAt
    terminal boundary multiplier hazard hmultiplier hhazard hboundary
    T x start s
  have heq :
      (fun u =>
        backwardAgeObservableOnSlab hT terminal boundary multiplier hazard
          (scalarAgeFlow x (u - start)) u) =ᶠ[nhds s]
      (fun u =>
        backwardAgeObservable terminal boundary multiplier hazard T
          (scalarAgeFlow x (u - start)) u) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
    exact backwardAgeObservableOnSlab_apply_of_mem hT terminal boundary
      multiplier hazard _ hu
  have hderiv := horiginal.congr_of_eventuallyEq heq
  convert hderiv using 1
  rw [backwardAgeObservableOnSlab_apply_of_mem hT terminal boundary
    multiplier hazard _ ⟨hs.1.le, hs.2.le⟩]

/-! ## Backward duality for the constructed scalar renewal process -/

/-- A self-consistent continuous boundary trace turns the backward
characteristic formula into an exact terminal-to-initial expectation
identity for the constructed scalar renewal PDMP. -/
theorem integral_terminal_eq_initial_backwardObservable {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminalContinuous : Continuous terminal)
    (hmultiplierContinuous : Continuous multiplier)
    (hhazardContinuous : Continuous hazard)
    (boundary : FiniteHorizonMeanPath T)
    (C H R₀ : ℝ)
    (hmultiplier : ∀ t, multiplier t ∈ Set.Icc (0 : ℝ) C)
    (hhazard : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hterminalBound : ∀ age, ‖terminal age‖ ≤ R₀)
    (hboundaryEq : ∀ t : Set.Icc (0 : ℝ) T,
      boundary t =
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          multiplier hazard T 0 t.1)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    (∫ path,
        terminal (scalarAgeRealTime path T)
      ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H
        ((hmultiplier 0).1.trans (hmultiplier 0).2)
        ((hhazard 0).1.trans (hhazard 0).2)
        (fun t => hmultiplier t) (fun age => hhazard age)
        hmultiplierContinuous.measurable hhazardContinuous.measurable Γ) =
      ∫ path,
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          multiplier hazard T (path 0).1 0
      ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H
        ((hmultiplier 0).1.trans (hmultiplier 0).2)
        ((hhazard 0).1.trans (hhazard 0).2)
        (fun t => hmultiplier t) (fun age => hhazard age)
        hmultiplierContinuous.measurable hhazardContinuous.measurable Γ := by
  let boundaryExt : ℝ → ℝ := extendMeanPath hT boundary
  let test : ℝ → ℝ → ℝ :=
    backwardAgeObservableOnSlab hT terminal boundaryExt multiplier hazard
  let R : ℝ := R₀ + C * H * ‖boundary‖ * T
  let drift : ℝ → ℝ → ℝ := fun age time =>
    -scalarAgeTimeJumpGenerator multiplier hazard test (age, time)
  have hC : 0 ≤ C := (hmultiplier 0).1.trans (hmultiplier 0).2
  have hH : 0 ≤ H := (hhazard 0).1.trans (hhazard 0).2
  have hboundaryExtContinuous : Continuous boundaryExt :=
    continuous_extendMeanPath hT boundary
  have htestContinuous : Continuous (Function.uncurry test) := by
    exact continuous_backwardAgeObservableOnSlab hT terminal boundaryExt
      multiplier hazard hterminalContinuous hboundaryExtContinuous
      hmultiplierContinuous hhazardContinuous
  have htestBound : ∀ age time, ‖test age time‖ ≤ R := by
    intro age time
    exact norm_backwardAgeObservableOnSlab_le hT terminal multiplier hazard
      boundary C H R₀ hmultiplier hhazard hterminalBound age time
  have hboundaryAt (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) :
      test 0 s = boundaryExt s := by
    calc
      test 0 s =
          backwardAgeObservable terminal boundaryExt multiplier hazard
            T 0 s :=
        backwardAgeObservableOnSlab_apply_of_mem hT terminal boundaryExt
          multiplier hazard 0 hs
      _ = boundary ⟨s, hs⟩ := (hboundaryEq ⟨s, hs⟩).symm
      _ = boundaryExt s := by
        symm
        exact extendMeanPath_apply_of_mem hT boundary hs
  have hpathContinuous : ∀ age start,
      Continuous (fun s => test (scalarAgeFlow age (s - start)) s) := by
    intro age start
    exact continuous_backwardAgeObservableOnSlab_on_ray hT terminal
      boundaryExt multiplier hazard hterminalContinuous
      hboundaryExtContinuous hmultiplierContinuous hhazardContinuous age start
  have hderiv : ∀ age start s, s ∈ Set.Ioo (0 : ℝ) T →
      HasDerivAt
        (fun u => test (scalarAgeFlow age (u - start)) u)
        (drift (scalarAgeFlow age (s - start)) s) s := by
    intro age start s hs
    have hbase :=
      backwardAgeObservableOnSlab_on_ray_hasDerivAt hT terminal boundaryExt
        multiplier hazard hmultiplierContinuous hhazardContinuous
        hboundaryExtContinuous age start hs
    convert hbase using 1
    dsimp [drift, scalarAgeTimeJumpGenerator]
    rw [hboundaryAt s ⟨hs.1.le, hs.2.le⟩]
    unfold scalarAgeFlow
    dsimp [test]
    ring_nf
  have hdriftContinuous : ∀ age start,
      Continuous (fun s => drift (scalarAgeFlow age (s - start)) s) := by
    intro age start
    have htestZero : Continuous (fun s => test 0 s) :=
      htestContinuous.comp (continuous_const.prodMk continuous_id)
    have htestRay :
        Continuous (fun s => test (scalarAgeFlow age (s - start)) s) :=
      hpathContinuous age start
    dsimp [drift, scalarAgeTimeJumpGenerator]
    exact (((hmultiplierContinuous.mul
      (hhazardContinuous.comp
        (continuous_const.add
          (continuous_id.sub continuous_const)))).mul
      (htestZero.sub htestRay))).neg
  have hdriftMeasurable : Measurable (Function.uncurry drift) := by
    change Measurable (fun state : ℝ × ℝ =>
      -scalarAgeTimeJumpGenerator multiplier hazard test state)
    exact (measurable_scalarAgeTimeJumpGenerator multiplier hazard test
      hmultiplierContinuous.measurable hhazardContinuous.measurable
      htestContinuous.measurable).neg
  have hdriftBound : ∀ age time,
      ‖drift age time‖ ≤ 2 * C * H * R := by
    intro age time
    dsimp [drift]
    rw [abs_neg]
    simpa [Real.norm_eq_abs] using
      (scalarAgeTimeJumpGenerator_bound multiplier hazard test C H R
      hC hH (fun t => hmultiplier t) (fun a => hhazard a)
      htestBound (age, time))
  have hbackward : ∀ age t, t ∈ Set.Icc (0 : ℝ) T →
      drift age t +
        scalarAgeTimeJumpGenerator multiplier hazard test (age, t) = 0 := by
    intro age t _ht
    simp [drift]
  have hduality := integral_scalarAgeTimeRealTime_backward_eq
    multiplier hazard test drift C H R (2 * C * H * R) T
    hC hH hT (fun t => hmultiplier t) (fun a => hhazard a)
    hmultiplierContinuous.measurable hhazardContinuous.measurable
    htestContinuous.measurable hdriftMeasurable hpathContinuous hderiv
    hdriftContinuous htestBound hdriftBound hbackward Γ
  have hterminalAt (age : ℝ) : test age T = terminal age := by
    dsimp [test]
    rw [backwardAgeObservableOnSlab_apply_of_mem hT terminal boundaryExt
      multiplier hazard age ⟨hT, le_rfl⟩]
    exact backwardAgeObservable_terminal terminal boundaryExt multiplier
      hazard T age
  have hinitialAt (age : ℝ) :
      test age 0 =
        backwardAgeObservable terminal boundaryExt multiplier hazard
          T age 0 := by
    dsimp [test]
    exact backwardAgeObservableOnSlab_apply_of_mem hT terminal boundaryExt
      multiplier hazard age ⟨le_rfl, hT⟩
  simpa only [hterminalAt, hinitialAt, boundaryExt] using hduality

/-- Marginal-law form of backward duality: the terminal observable under
the constructed real-time marginal is represented by the backward
propagator integrated against the supplied initial age law. -/
theorem integral_terminal_marginal_eq_initial_backwardObservable
    {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminalContinuous : Continuous terminal)
    (hmultiplierContinuous : Continuous multiplier)
    (hhazardContinuous : Continuous hazard)
    (boundary : FiniteHorizonMeanPath T)
    (C H R₀ : ℝ)
    (hmultiplier : ∀ t, multiplier t ∈ Set.Icc (0 : ℝ) C)
    (hhazard : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hterminalBound : ∀ age, ‖terminal age‖ ≤ R₀)
    (hboundaryEq : ∀ t : Set.Icc (0 : ℝ) T,
      boundary t =
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          multiplier hazard T 0 t.1)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    (∫ age, terminal age
      ∂scalarAgeRealTimeMarginal
        (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H
          ((hmultiplier 0).1.trans (hmultiplier 0).2)
          ((hhazard 0).1.trans (hhazard 0).2)
          (fun t => hmultiplier t) (fun age => hhazard age)
          hmultiplierContinuous.measurable hhazardContinuous.measurable Γ) T) =
      ∫ age,
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          multiplier hazard T age 0
      ∂Γ := by
  have hpath := integral_terminal_eq_initial_backwardObservable hT terminal
    multiplier hazard hterminalContinuous hmultiplierContinuous
    hhazardContinuous boundary C H R₀ hmultiplier hhazard hterminalBound
    hboundaryEq Γ
  have hC : 0 ≤ C := (hmultiplier 0).1.trans (hmultiplier 0).2
  have hH : 0 ≤ H := (hhazard 0).1.trans (hhazard 0).2
  have hbackwardContinuous : Continuous (fun age =>
      backwardAgeObservable terminal (extendMeanPath hT boundary)
        multiplier hazard T age 0) := by
    exact (continuous_backwardAgeObservable terminal
      (extendMeanPath hT boundary) multiplier hazard hterminalContinuous
      (continuous_extendMeanPath hT boundary) hmultiplierContinuous
      hhazardContinuous T).comp
        (continuous_id.prodMk continuous_const)
  rw [integral_scalarAgeRealTime_eq_integral_marginal multiplier hazard C H
    hC hH (fun t => hmultiplier t) (fun age => hhazard age)
    hmultiplierContinuous.measurable hhazardContinuous.measurable Γ
    terminal hterminalContinuous.measurable T] at hpath
  rw [integral_scalarAgeSkeleton_zero_eq_initial multiplier hazard C H
    hC hH (fun t => hmultiplier t) (fun age => hhazard age)
    hmultiplierContinuous.measurable hhazardContinuous.measurable Γ
    (fun age =>
      backwardAgeObservable terminal (extendMeanPath hT boundary)
        multiplier hazard T age 0)
    hbackwardContinuous.measurable] at hpath
  exact hpath

/-- Fully constructed short-horizon backward propagator and its exact PDMP
duality identity.  No boundary trace is supplied as a hypothesis. -/
theorem exists_backwardBoundary_and_integral_duality {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminalContinuous : Continuous terminal)
    (hmultiplierContinuous : Continuous multiplier)
    (hhazardContinuous : Continuous hazard)
    (C H R₀ : ℝ)
    (hmultiplier : ∀ t, multiplier t ∈ Set.Icc (0 : ℝ) C)
    (hhazard : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hterminalBound : ∀ age, ‖terminal age‖ ≤ R₀)
    (hcontract : backwardBoundaryContractionCoefficient T C H < 1)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    ∃ boundary : FiniteHorizonMeanPath T,
      (∀ t : Set.Icc (0 : ℝ) T,
        boundary t =
          backwardAgeObservable terminal (extendMeanPath hT boundary)
            multiplier hazard T 0 t.1) ∧
      (∫ path,
          terminal (scalarAgeRealTime path T)
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H
          ((hmultiplier 0).1.trans (hmultiplier 0).2)
          ((hhazard 0).1.trans (hhazard 0).2)
          (fun t => hmultiplier t) (fun age => hhazard age)
          hmultiplierContinuous.measurable hhazardContinuous.measurable Γ) =
        ∫ path,
          backwardAgeObservable terminal (extendMeanPath hT boundary)
            multiplier hazard T (path 0).1 0
        ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H
          ((hmultiplier 0).1.trans (hmultiplier 0).2)
          ((hhazard 0).1.trans (hhazard 0).2)
          (fun t => hmultiplier t) (fun age => hhazard age)
          hmultiplierContinuous.measurable hhazardContinuous.measurable Γ := by
  obtain ⟨boundary, hboundaryEq, _hunique⟩ :=
    exists_unique_backwardBoundaryEquation_on_Icc hT terminal multiplier
      hazard hterminalContinuous hmultiplierContinuous hhazardContinuous
      C H
      (fun r hr => hmultiplier r)
      (fun age hage => hhazard age)
      hcontract
  refine ⟨boundary, hboundaryEq, ?_⟩
  exact integral_terminal_eq_initial_backwardObservable hT terminal multiplier
    hazard hterminalContinuous hmultiplierContinuous hhazardContinuous
    boundary C H R₀ hmultiplier hhazard hterminalBound hboundaryEq Γ

/-- Constructed short-horizon propagator in the one-time marginal
form needed for PDMP--PDE identification. -/
theorem exists_backwardBoundary_and_marginal_duality {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (hterminalContinuous : Continuous terminal)
    (hmultiplierContinuous : Continuous multiplier)
    (hhazardContinuous : Continuous hazard)
    (C H R₀ : ℝ)
    (hmultiplier : ∀ t, multiplier t ∈ Set.Icc (0 : ℝ) C)
    (hhazard : ∀ age, hazard age ∈ Set.Icc (0 : ℝ) H)
    (hterminalBound : ∀ age, ‖terminal age‖ ≤ R₀)
    (hcontract : backwardBoundaryContractionCoefficient T C H < 1)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    ∃ boundary : FiniteHorizonMeanPath T,
      (∀ t : Set.Icc (0 : ℝ) T,
        boundary t =
          backwardAgeObservable terminal (extendMeanPath hT boundary)
            multiplier hazard T 0 t.1) ∧
      (∫ age, terminal age
        ∂scalarAgeRealTimeMarginal
          (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H
            ((hmultiplier 0).1.trans (hmultiplier 0).2)
            ((hhazard 0).1.trans (hhazard 0).2)
            (fun t => hmultiplier t) (fun age => hhazard age)
            hmultiplierContinuous.measurable hhazardContinuous.measurable Γ) T) =
        ∫ age,
          backwardAgeObservable terminal (extendMeanPath hT boundary)
            multiplier hazard T age 0
        ∂Γ := by
  obtain ⟨boundary, hboundaryEq, _hunique⟩ :=
    exists_unique_backwardBoundaryEquation_on_Icc hT terminal multiplier
      hazard hterminalContinuous hmultiplierContinuous hhazardContinuous
      C H
      (fun r _hr => hmultiplier r)
      (fun age _hage => hhazard age)
      hcontract
  refine ⟨boundary, hboundaryEq, ?_⟩
  exact integral_terminal_marginal_eq_initial_backwardObservable hT terminal
    multiplier hazard hterminalContinuous hmultiplierContinuous
    hhazardContinuous boundary C H R₀ hmultiplier hhazard hterminalBound
    hboundaryEq Γ

end

end Renewal.AgePDE
