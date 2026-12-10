import Renewal.AgePDEBackward
import Renewal.AgePDEWeak
import Renewal.AgePDEMeasureSolution
import Renewal.AgePDEProcessSolution

/-!
# Forward--backward Volterra reciprocity for renewal densities

The probabilistic backward propagator in `Renewal.AgePDEBackward` identifies
terminal moments of the constructed PDMP.  The analytic characteristic
density is governed by the adjoint forward Volterra equation.  This file
develops the deterministic reciprocity identity that connects the two.
-/

open MeasureTheory Set

namespace Renewal.AgePDE

noncomputable section

/-- Continuous forward and backward Volterra equations with the same
triangular kernel are adjoint under time integration. -/
theorem continuous_forward_backward_volterra_reciprocity
    (source forward terminal backward : ℝ → ℝ)
    (kernel : ℝ → ℝ → ℝ)
    (hsource : Continuous source) (hforward : Continuous forward)
    (hterminal : Continuous terminal) (hbackward : Continuous backward)
    (hkernel : Continuous (Function.uncurry kernel))
    {T : ℝ} (hT : 0 ≤ T)
    (hforwardEq : ∀ s ∈ Set.Icc (0 : ℝ) T,
      forward s =
        source s + ∫ r in (0 : ℝ)..s, kernel r s * forward r)
    (hbackwardEq : ∀ r ∈ Set.Icc (0 : ℝ) T,
      backward r =
        terminal r + ∫ s in r..T, kernel r s * backward s) :
    (∫ r in (0 : ℝ)..T, forward r * terminal r) =
      ∫ s in (0 : ℝ)..T, source s * backward s := by
  let triangle : ℝ → ℝ → ℝ := fun r s =>
    forward r * kernel r s * backward s
  have htriangle : Continuous (Function.uncurry triangle) := by
    dsimp [triangle]
    exact ((hforward.comp continuous_fst).mul hkernel).mul
      (hbackward.comp continuous_snd)
  have hswap :
      (∫ r in (0 : ℝ)..T, ∫ s in r..T, triangle r s) =
        ∫ s in (0 : ℝ)..T, ∫ r in (0 : ℝ)..s, triangle r s :=
    continuous_triangle_integral_swap triangle htriangle T hT
  let common : ℝ :=
    (∫ s in (0 : ℝ)..T, forward s * backward s) -
      ∫ r in (0 : ℝ)..T, ∫ s in r..T, triangle r s
  have hforwardTerminal : Continuous (fun r => forward r * terminal r) :=
    hforward.mul hterminal
  have hforwardBackward : Continuous (fun r => forward r * backward r) :=
    hforward.mul hbackward
  have hleftInner : Continuous (fun r =>
      forward r * ∫ s in r..T, kernel r s * backward s) := by
    have hintegrand : Continuous (fun p : ℝ × ℝ =>
        kernel p.1 p.2 * backward p.2) :=
      hkernel.mul (hbackward.comp continuous_snd)
    exact hforward.mul
      (continuous_parametric_integral_from_self_to_const hintegrand T)
  have hleft : (∫ r in (0 : ℝ)..T, forward r * terminal r) = common := by
    calc
      (∫ r in (0 : ℝ)..T, forward r * terminal r) =
          ∫ r in (0 : ℝ)..T,
            forward r *
              (backward r -
                ∫ s in r..T, kernel r s * backward s) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [Set.uIcc_of_le hT] at hr
        change forward r * terminal r =
          forward r *
            (backward r -
              ∫ s in r..T, kernel r s * backward s)
        rw [hbackwardEq r hr]
        ring
      _ = (∫ r in (0 : ℝ)..T, forward r * backward r) -
          ∫ r in (0 : ℝ)..T,
            forward r * ∫ s in r..T, kernel r s * backward s := by
        rw [← intervalIntegral.integral_sub
          (hforwardBackward.intervalIntegrable 0 T)
          (hleftInner.intervalIntegrable 0 T)]
        apply intervalIntegral.integral_congr
        intro r _hr
        ring
      _ = common := by
        unfold common
        congr 1
        apply intervalIntegral.integral_congr
        intro r _hr
        dsimp [triangle]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s _hs
        ring
  have hsourceBackward : Continuous (fun s => source s * backward s) :=
    hsource.mul hbackward
  have hrightInner : Continuous (fun s =>
      (∫ r in (0 : ℝ)..s, kernel r s * forward r) * backward s) := by
    have hintegrand : Continuous (fun p : ℝ × ℝ =>
        kernel p.2 p.1 * forward p.2) :=
      (hkernel.comp continuous_swap).mul (hforward.comp continuous_snd)
    have hprimitive : Continuous (fun s =>
        ∫ r in (0 : ℝ)..s, kernel r s * forward r) := by
      simpa only using
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (μ := volume) hintegrand continuous_id)
    exact hprimitive.mul hbackward
  have hright :
      (∫ s in (0 : ℝ)..T, source s * backward s) = common := by
    calc
      (∫ s in (0 : ℝ)..T, source s * backward s) =
          ∫ s in (0 : ℝ)..T,
            (forward s -
              ∫ r in (0 : ℝ)..s, kernel r s * forward r) *
                backward s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hT] at hs
        change source s * backward s =
          (forward s -
            ∫ r in (0 : ℝ)..s, kernel r s * forward r) *
              backward s
        rw [hforwardEq s hs]
        ring
      _ = (∫ s in (0 : ℝ)..T, forward s * backward s) -
          ∫ s in (0 : ℝ)..T,
            (∫ r in (0 : ℝ)..s, kernel r s * forward r) *
              backward s := by
        rw [← intervalIntegral.integral_sub
          (hforwardBackward.intervalIntegrable 0 T)
          (hrightInner.intervalIntegrable 0 T)]
        apply intervalIntegral.integral_congr
        intro s _hs
        ring
      _ = common := by
        unfold common
        rw [hswap]
        congr 1
        apply intervalIntegral.integral_congr
        intro s _hs
        dsimp [triangle]
        rw [← intervalIntegral.integral_mul_const]
        apply intervalIntegral.integral_congr
        intro r _hr
        ring
  exact hleft.trans hright.symm

/-- The forward/backward Volterra reciprocity only needs continuity on the
physical time interval.  This form is crucial for integrable restart data:
their old-particle source is continuous on nonnegative times but need not
have a useful extension to all negative times. -/
theorem continuousOn_forward_backward_volterra_reciprocity
    (source forward terminal backward : ℝ → ℝ)
    (kernel : ℝ → ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    (hsource : ContinuousOn source (Set.Icc (0 : ℝ) T))
    (hforward : ContinuousOn forward (Set.Icc (0 : ℝ) T))
    (hterminal : ContinuousOn terminal (Set.Icc (0 : ℝ) T))
    (hbackward : ContinuousOn backward (Set.Icc (0 : ℝ) T))
    (hkernel : ContinuousOn (Function.uncurry kernel)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T))
    (hforwardEq : ∀ s ∈ Set.Icc (0 : ℝ) T,
      forward s =
        source s + ∫ r in (0 : ℝ)..s, kernel r s * forward r)
    (hbackwardEq : ∀ r ∈ Set.Icc (0 : ℝ) T,
      backward r =
        terminal r + ∫ s in r..T, kernel r s * backward s) :
    (∫ r in (0 : ℝ)..T, forward r * terminal r) =
      ∫ s in (0 : ℝ)..T, source s * backward s := by
  let p : ℝ → Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT
  let source' : ℝ → ℝ := fun t => source (p t).1
  let forward' : ℝ → ℝ := fun t => forward (p t).1
  let terminal' : ℝ → ℝ := fun t => terminal (p t).1
  let backward' : ℝ → ℝ := fun t => backward (p t).1
  let kernel' : ℝ → ℝ → ℝ := fun r s => kernel (p r).1 (p s).1
  have hp : Continuous p := continuous_projIcc
  have hpval : Continuous (fun t => (p t).1) :=
    continuous_subtype_val.comp hp
  have hpMem : ∀ t, (p t).1 ∈ Set.Icc (0 : ℝ) T :=
    fun t => (p t).2
  have hsource' : Continuous source' := by
    exact hsource.comp_continuous hpval hpMem
  have hforward' : Continuous forward' := by
    exact hforward.comp_continuous hpval hpMem
  have hterminal' : Continuous terminal' := by
    exact hterminal.comp_continuous hpval hpMem
  have hbackward' : Continuous backward' := by
    exact hbackward.comp_continuous hpval hpMem
  have hkernel' : Continuous (Function.uncurry kernel') := by
    exact hkernel.comp_continuous
      ((hpval.comp continuous_fst).prodMk (hpval.comp continuous_snd))
      (fun z => ⟨hpMem z.1, hpMem z.2⟩)
  have hforwardEq' : ∀ s ∈ Set.Icc (0 : ℝ) T,
      forward' s =
        source' s + ∫ r in (0 : ℝ)..s, kernel' r s * forward' r := by
    intro s hs
    simp only [source', forward', kernel', p, Set.projIcc_of_mem hT hs]
    rw [hforwardEq s hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hs.1] at hr
    simp [Set.projIcc_of_mem hT ⟨hr.1, hr.2.trans hs.2⟩]
  have hbackwardEq' : ∀ r ∈ Set.Icc (0 : ℝ) T,
      backward' r =
        terminal' r + ∫ s in r..T, kernel' r s * backward' s := by
    intro r hr
    simp only [terminal', backward', kernel', p, Set.projIcc_of_mem hT hr]
    rw [hbackwardEq r hr]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.2] at hs
    simp [Set.projIcc_of_mem hT ⟨hr.1.trans hs.1, hs.2⟩]
  have hrec := continuous_forward_backward_volterra_reciprocity
    source' forward' terminal' backward' kernel' hsource' hforward'
      hterminal' hbackward' hkernel' hT hforwardEq' hbackwardEq'
  convert hrec using 1 <;>
    apply intervalIntegral.integral_congr <;>
    intro s hs <;>
    rw [Set.uIcc_of_le hT] at hs <;>
    simp [source', forward', terminal', backward', p,
      Set.projIcc_of_mem hT hs]

/-! ## Renewal-kernel specialization -/

/-- Triangular renewal kernel from a reset at `birth` to a later observation
time. -/
noncomputable def renewalVolterraKernel {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (birth time : ℝ) : ℝ :=
  meanPathFeedback hT M rho m time * hazard (time - birth) *
    newbornSurvivalFromBirth hT hazard M rho m birth time

/-- Forward source generated by initial particles that have not reset. -/
noncomputable def renewalForwardSource {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (time : ℝ) : ℝ :=
  meanPathFeedback hT M rho m time *
    oldMeanContribution hT initial hazard M rho m time

/-- Terminal reward of a particle born at a specified time and surviving to
the terminal horizon. -/
noncomputable def renewalTerminalSource {T : ℝ} (hT : 0 ≤ T)
    (terminal hazard : ℝ → ℝ) (M : FiniteHorizonMeanPath T)
    (rho : ℝ) (m : ℕ) (birth : ℝ) : ℝ :=
  terminal (T - birth) *
    newbornSurvivalFromBirth hT hazard M rho m birth T

theorem continuous_renewalVolterraKernel_uncurry {T : ℝ} (hT : 0 ≤ T)
    (hazard : ℝ → ℝ) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) :
    Continuous (Function.uncurry
      (renewalVolterraKernel hT hazard M rho m)) := by
  unfold renewalVolterraKernel
  exact (((continuous_meanPathFeedback hT M rho m).comp continuous_snd).mul
    (hhazard.comp (continuous_snd.sub continuous_fst))).mul
    (continuous_newbornSurvivalFromBirth_uncurry hT hazard hhazard M rho m)

theorem continuous_renewalForwardSource {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) :
    Continuous (renewalForwardSource hT initial hazard M rho m) := by
  unfold renewalForwardSource
  exact (continuous_meanPathFeedback hT M rho m).mul
    (continuous_oldMeanContribution hT initial hazard hinitial
      hinitialCompact hhazard M rho m)

theorem continuous_renewalTerminalSource {T : ℝ} (hT : 0 ≤ T)
    (terminal hazard : ℝ → ℝ)
    (hterminal : Continuous terminal) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ) :
    Continuous (renewalTerminalSource hT terminal hazard M rho m) := by
  unfold renewalTerminalSource
  exact (hterminal.comp (continuous_const.sub continuous_id)).mul
    ((continuous_newbornSurvivalFromBirth_uncurry hT hazard hhazard M rho m).comp
      (continuous_id.prodMk continuous_const))

/-- The nonlinear mean-path fixed point, after multiplication by its feedback,
is exactly the forward Volterra equation for the renewal flux. -/
theorem meanPathFlux_forward_volterra_equation {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    (s : Set.Icc (0 : ℝ) T) :
    meanPathFlux hT M rho m s.1 =
      renewalForwardSource hT initial hazard M rho m s.1 +
        ∫ birth in (0 : ℝ)..s.1,
          renewalVolterraKernel hT hazard M rho m birth s.1 *
            meanPathFlux hT M rho m birth := by
  have heval := congrArg
    (fun N : FiniteHorizonMeanPath T => N s) hfixed
  change meanCharacteristicUpdate hT initial hazard M rho m s.1 =
    M s at heval
  have hext : extendMeanPath hT M s.1 = M s :=
    extendMeanPath_apply_of_mem hT M s.property
  unfold meanPathFlux renewalForwardSource renewalVolterraKernel
  rw [hext]
  rw [← heval]
  unfold meanCharacteristicUpdate
  rw [newbornMeanContribution_eq_birthIntegral hT hazard M rho m s.1]
  rw [mul_add]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro birth _hbirth
  unfold meanPathFlux
  ring

/-- Integrable-data version of the forward renewal-flux Volterra equation.
The pointwise mean equation is the only fixed-point information used. -/
theorem meanPathFlux_forward_volterra_equation_of_integrable
    {T : ℝ} (hT : 0 ≤ T)
    (initial hazard : ℝ → ℝ)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    (s : Set.Icc (0 : ℝ) T) :
    meanPathFlux hT M rho m s.1 =
      renewalForwardSource hT initial hazard M rho m s.1 +
        ∫ birth in (0 : ℝ)..s.1,
          renewalVolterraKernel hT hazard M rho m birth s.1 *
            meanPathFlux hT M rho m birth := by
  have heval := hfixed s
  have hext : extendMeanPath hT M s.1 = M s :=
    extendMeanPath_apply_of_mem hT M s.property
  unfold meanPathFlux renewalForwardSource renewalVolterraKernel
  rw [hext, ← heval]
  unfold meanCharacteristicUpdate
  rw [newbornMeanContribution_eq_birthIntegral hT hazard M rho m s.1]
  rw [mul_add]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro birth _hbirth
  unfold meanPathFlux
  ring

/-- A fixed point of the backward boundary equation is the adjoint Volterra
equation for the same renewal kernel. -/
theorem backwardBoundary_renewal_volterra_equation {T : ℝ} (hT : 0 ≤ T)
    (terminal hazard : ℝ → ℝ)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (boundary : FiniteHorizonMeanPath T)
    (hboundaryEq : ∀ t : Set.Icc (0 : ℝ) T,
      boundary t =
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T 0 t.1)
    (r : Set.Icc (0 : ℝ) T) :
    boundary r =
      renewalTerminalSource hT terminal hazard M rho m r.1 +
        ∫ s in r.1..T,
          renewalVolterraKernel hT hazard M rho m r.1 s *
            extendMeanPath hT boundary s := by
  rw [hboundaryEq r]
  unfold backwardAgeObservable renewalTerminalSource renewalVolterraKernel
  simp only [zero_add]
  have hkilling (finish : ℝ) :
      backwardAgeKilling (meanPathFeedback hT M rho m) hazard 0 r.1 finish =
        ∫ time in r.1..finish,
          meanPathFeedback hT M rho m time * hazard (time - r.1) := by
    unfold backwardAgeKilling
    apply intervalIntegral.integral_congr
    intro time _htime
    ring_nf
  have hsurvival (finish : ℝ) :
      Real.exp
          (-backwardAgeKilling (meanPathFeedback hT M rho m) hazard
            0 r.1 finish) =
        newbornSurvivalFromBirth hT hazard M rho m r.1 finish := by
    rw [hkilling finish]
    rfl
  rw [hsurvival T]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  change meanPathFeedback hT M rho m s * hazard (s - r.1) *
      extendMeanPath hT boundary s *
        Real.exp
          (-backwardAgeKilling (meanPathFeedback hT M rho m) hazard
            0 r.1 s) =
    meanPathFeedback hT M rho m s * hazard (s - r.1) *
      newbornSurvivalFromBirth hT hazard M rho m r.1 s *
        extendMeanPath hT boundary s
  rw [hsurvival s]
  ring

/-- Renewal-specific forward/backward reciprocity between the reset flux and
the initial-particle hazard source. -/
theorem renewal_flux_backward_reciprocity {T : ℝ} (hT : 0 ≤ T)
    (initial terminal hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hterminal : Continuous terminal) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    (boundary : FiniteHorizonMeanPath T)
    (hboundaryEq : ∀ t : Set.Icc (0 : ℝ) T,
      boundary t =
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T 0 t.1) :
    (∫ birth in (0 : ℝ)..T,
        meanPathFlux hT M rho m birth *
          renewalTerminalSource hT terminal hazard M rho m birth) =
      ∫ time in (0 : ℝ)..T,
        renewalForwardSource hT initial hazard M rho m time *
          extendMeanPath hT boundary time := by
  apply continuous_forward_backward_volterra_reciprocity
    (renewalForwardSource hT initial hazard M rho m)
    (meanPathFlux hT M rho m)
    (renewalTerminalSource hT terminal hazard M rho m)
    (extendMeanPath hT boundary)
    (renewalVolterraKernel hT hazard M rho m)
    (continuous_renewalForwardSource hT initial hazard hinitial
      hinitialCompact hhazard M rho m)
    (continuous_meanPathFlux hT M rho m)
    (continuous_renewalTerminalSource hT terminal hazard hterminal hhazard
      M rho m)
    (continuous_extendMeanPath hT boundary)
    (continuous_renewalVolterraKernel_uncurry hT hazard hhazard M rho m)
    hT
  · intro s hs
    exact meanPathFlux_forward_volterra_equation hT initial hazard hinitial
      hinitialCompact hhazard M rho m hfixed ⟨s, hs⟩
  · intro r hr
    rw [extendMeanPath_apply_of_mem hT boundary hr]
    exact backwardBoundary_renewal_volterra_equation hT terminal hazard
      M rho m boundary hboundaryEq ⟨r, hr⟩

/-- Forward/backward renewal reciprocity for merely integrable initial
density data. -/
theorem renewal_flux_backward_reciprocity_of_integrable
    {T : ℝ} (hT : 0 ≤ T)
    (initial terminal hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hterminal : Continuous terminal) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    (boundary : FiniteHorizonMeanPath T)
    (hboundaryEq : ∀ t : Set.Icc (0 : ℝ) T,
      boundary t =
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T 0 t.1) :
    (∫ birth in (0 : ℝ)..T,
        meanPathFlux hT M rho m birth *
          renewalTerminalSource hT terminal hazard M rho m birth) =
      ∫ time in (0 : ℝ)..T,
        renewalForwardSource hT initial hazard M rho m time *
          extendMeanPath hT boundary time := by
  apply continuousOn_forward_backward_volterra_reciprocity
    (renewalForwardSource hT initial hazard M rho m)
    (meanPathFlux hT M rho m)
    (renewalTerminalSource hT terminal hazard M rho m)
    (extendMeanPath hT boundary)
    (renewalVolterraKernel hT hazard M rho m)
    hT
  · unfold renewalForwardSource
    exact (continuous_meanPathFeedback hT M rho m).continuousOn.mul
      ((continuousOn_oldMeanContribution_of_integrable hT initial hazard
        hinitial hinitialNegative hhazard M B rho H m hrho hM
        hhazardBound).mono Set.Icc_subset_Ici_self)
  · exact (continuous_meanPathFlux hT M rho m).continuousOn
  · exact (continuous_renewalTerminalSource hT terminal hazard hterminal
      hhazard M rho m).continuousOn
  · exact (continuous_extendMeanPath hT boundary).continuousOn
  · exact
      (continuous_renewalVolterraKernel_uncurry hT hazard hhazard M rho m).continuousOn
  · intro s hs
    exact meanPathFlux_forward_volterra_equation_of_integrable hT initial
      hazard M rho m hfixed ⟨s, hs⟩
  · intro r hr
    rw [extendMeanPath_apply_of_mem hT boundary hr]
    exact backwardBoundary_renewal_volterra_equation hT terminal hazard
      M rho m boundary hboundaryEq ⟨r, hr⟩

/-- The terminal reward of all reset-born particles equals the backward
boundary paired with the forward hazard source from initial particles. -/
theorem newbornTestContribution_eq_backward_oldSource {T : ℝ} (hT : 0 ≤ T)
    (initial terminal hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hterminal : Continuous terminal) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    (boundary : FiniteHorizonMeanPath T)
    (hboundaryEq : ∀ t : Set.Icc (0 : ℝ) T,
      boundary t =
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T 0 t.1) :
    newbornTestContribution hT hazard M rho m terminal T =
      ∫ time in (0 : ℝ)..T,
        renewalForwardSource hT initial hazard M rho m time *
          extendMeanPath hT boundary time := by
  rw [newbornTestContribution_eq_birthIntegral hT hazard M rho m terminal T]
  calc
    (∫ birth in (0 : ℝ)..T,
        terminal (T - birth) * meanPathFlux hT M rho m birth *
          newbornSurvivalFromBirth hT hazard M rho m birth T) =
      ∫ birth in (0 : ℝ)..T,
        meanPathFlux hT M rho m birth *
          renewalTerminalSource hT terminal hazard M rho m birth := by
        apply intervalIntegral.integral_congr
        intro birth _hbirth
        unfold renewalTerminalSource
        ring
    _ = ∫ time in (0 : ℝ)..T,
          renewalForwardSource hT initial hazard M rho m time *
            extendMeanPath hT boundary time :=
      renewal_flux_backward_reciprocity hT initial terminal hazard
        hinitial hinitialCompact hterminal hhazard M rho m hfixed boundary
        hboundaryEq

/-- Integrable-data version of the reset-born terminal reward identity. -/
theorem newbornTestContribution_eq_backward_oldSource_of_integrable
    {T : ℝ} (hT : 0 ≤ T)
    (initial terminal hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hterminal : Continuous terminal) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    (boundary : FiniteHorizonMeanPath T)
    (hboundaryEq : ∀ t : Set.Icc (0 : ℝ) T,
      boundary t =
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T 0 t.1) :
    newbornTestContribution hT hazard M rho m terminal T =
      ∫ time in (0 : ℝ)..T,
        renewalForwardSource hT initial hazard M rho m time *
          extendMeanPath hT boundary time := by
  rw [newbornTestContribution_eq_birthIntegral hT hazard M rho m terminal T]
  calc
    (∫ birth in (0 : ℝ)..T,
        terminal (T - birth) * meanPathFlux hT M rho m birth *
          newbornSurvivalFromBirth hT hazard M rho m birth T) =
      ∫ birth in (0 : ℝ)..T,
        meanPathFlux hT M rho m birth *
          renewalTerminalSource hT terminal hazard M rho m birth := by
        apply intervalIntegral.integral_congr
        intro birth _hbirth
        unfold renewalTerminalSource
        ring
    _ = ∫ time in (0 : ℝ)..T,
          renewalForwardSource hT initial hazard M rho m time *
            extendMeanPath hT boundary time :=
      renewal_flux_backward_reciprocity_of_integrable hT initial terminal
        hazard hinitial hinitialNegative hterminal hhazard M B rho H m hrho
        hM hhazardBound hfixed boundary hboundaryEq

/-- Pairing the initial density with the backward observable splits into the
old-particle terminal reward and the forward old-source paired with the
backward reset boundary. -/
theorem integral_initial_backwardObservable_eq_old_add_source {T : ℝ}
    (hT : 0 ≤ T)
    (initial terminal hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hterminal : Continuous terminal) (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (boundary : FiniteHorizonMeanPath T) :
    (∫ x : ℝ,
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T x 0 * initial x) =
      oldTestContribution hT initial hazard M rho m terminal T +
        ∫ time in (0 : ℝ)..T,
          renewalForwardSource hT initial hazard M rho m time *
            extendMeanPath hT boundary time := by
  let oldPart : ℝ → ℝ := fun x =>
    terminal (x + T) * Real.exp (-oldMeanPathKilling hT hazard M rho m x T) *
      initial x
  let resetIntegrand : ℝ → ℝ → ℝ := fun x time =>
    meanPathFeedback hT M rho m time * hazard (x + time) *
      extendMeanPath hT boundary time *
        Real.exp (-oldMeanPathKilling hT hazard M rho m x time) * initial x
  let resetPart : ℝ → ℝ := fun x =>
    ∫ time in (0 : ℝ)..T, resetIntegrand x time
  have hkilling : Continuous (fun p : ℝ × ℝ =>
      oldMeanPathKilling hT hazard M rho m p.1 p.2) := by
    simpa [oldMeanPathKilling] using
      (continuous_oldKillingKernel hT hazard hhazard M rho m)
  have holdContinuous : Continuous oldPart := by
    dsimp [oldPart]
    exact ((hterminal.comp (continuous_id.add continuous_const)).mul
      (Real.continuous_exp.comp
        ((hkilling.comp (continuous_id.prodMk continuous_const)).neg))).mul
      hinitial
  have hresetIntegrandContinuous :
      Continuous (Function.uncurry resetIntegrand) := by
    dsimp [resetIntegrand]
    have hrate :=
      ((continuous_meanPathFeedback hT M rho m).comp continuous_snd).mul
        (hhazard.comp (continuous_fst.add continuous_snd))
    exact (((hrate.mul
      ((continuous_extendMeanPath hT boundary).comp continuous_snd)).mul
      (Real.continuous_exp.comp hkilling.neg)).mul
      (hinitial.comp continuous_fst))
  have hresetContinuous : Continuous resetPart := by
    dsimp [resetPart]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · exact hresetIntegrandContinuous
    · exact continuous_const
  have hzeroInitial {x : ℝ} (hx : x ∉ tsupport initial) : initial x = 0 := by
    by_contra hne
    exact hx (subset_closure (Function.mem_support.mpr hne))
  have holdSupport : HasCompactSupport oldPart := by
    apply hinitialCompact.mono
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro hzero
    exact hx (by simp [oldPart, hzero])
  have hresetSupport : HasCompactSupport resetPart := by
    apply hinitialCompact.mono
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro hzero
    exact hx (by
      dsimp [resetPart, resetIntegrand]
      simp [hzero])
  have holdIntegrable : Integrable oldPart :=
    holdContinuous.integrable_of_hasCompactSupport holdSupport
  have hresetIntegrable : Integrable resetPart :=
    hresetContinuous.integrable_of_hasCompactSupport hresetSupport
  have hswap :
      (∫ x : ℝ, resetPart x) =
        ∫ time in (0 : ℝ)..T, ∫ x : ℝ, resetIntegrand x time := by
    exact integral_interval_integral_swap_of_uniform_compact_support
      resetIntegrand hresetIntegrandContinuous (tsupport initial)
      hinitialCompact (fun x hx time => by
        simp [resetIntegrand, hzeroInitial hx]) T hT
  have hbackwardKilling (x finish : ℝ) :
      backwardAgeKilling (meanPathFeedback hT M rho m) hazard x 0 finish =
        oldMeanPathKilling hT hazard M rho m x finish := by
    unfold backwardAgeKilling oldMeanPathKilling
    apply intervalIntegral.integral_congr
    intro time _htime
    ring_nf
  calc
    (∫ x : ℝ,
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T x 0 * initial x) =
      ∫ x : ℝ, oldPart x + resetPart x := by
        apply integral_congr_ae
        filter_upwards with x
        unfold backwardAgeObservable
        simp only [sub_zero]
        dsimp [oldPart, resetPart, resetIntegrand]
        simp_rw [hbackwardKilling]
        rw [intervalIntegral.integral_mul_const]
        ring
    _ = (∫ x : ℝ, oldPart x) + ∫ x : ℝ, resetPart x := by
      exact integral_add holdIntegrable hresetIntegrable
    _ = oldTestContribution hT initial hazard M rho m terminal T +
        ∫ time in (0 : ℝ)..T, ∫ x : ℝ, resetIntegrand x time := by
      rw [hswap]
      congr 1
      unfold oldTestContribution
      apply integral_congr_ae
      filter_upwards with x
      dsimp [oldPart]
      unfold oldMeanPathKilling
      ring
    _ = oldTestContribution hT initial hazard M rho m terminal T +
        ∫ time in (0 : ℝ)..T,
          renewalForwardSource hT initial hazard M rho m time *
            extendMeanPath hT boundary time := by
      congr 1
      apply intervalIntegral.integral_congr
      intro time _htime
      unfold renewalForwardSource oldMeanContribution
      dsimp [resetIntegrand]
      rw [← integral_const_mul]
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      unfold oldMeanPathKilling
      ring

/-- Integrable-data version of the initial/backward-observable splitting.
All space--time interchanges are justified by an explicit integrable
multiple of `|initial|`. -/
theorem integral_initial_backwardObservable_eq_old_add_source_of_integrable
    {T : ℝ} (hT : 0 ≤ T)
    (initial terminal hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hterminal : Continuous terminal)
    (hterminalCompact : HasCompactSupport terminal)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (boundary : FiniteHorizonMeanPath T) :
    (∫ x : ℝ,
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T x 0 * initial x) =
      oldTestContribution hT initial hazard M rho m terminal T +
        ∫ time in (0 : ℝ)..T,
          renewalForwardSource hT initial hazard M rho m time *
            extendMeanPath hT boundary time := by
  let oldPart : ℝ → ℝ := fun x =>
    terminal (x + T) * Real.exp (-oldMeanPathKilling hT hazard M rho m x T) *
      initial x
  let resetIntegrand : ℝ → ℝ → ℝ := fun x time =>
    meanPathFeedback hT M rho m time * hazard (x + time) *
      extendMeanPath hT boundary time *
        Real.exp (-oldMeanPathKilling hT hazard M rho m x time) * initial x
  let resetPart : ℝ → ℝ := fun x =>
    ∫ time in (0 : ℝ)..T, resetIntegrand x time
  obtain ⟨R, hterminalBound⟩ :=
    hterminal.bounded_above_of_compact_support hterminalCompact
  let K : ℝ := dist boundary 0
  let C : ℝ := (B / rho) ^ (m - 1)
  have hB : 0 ≤ B :=
    (hM (Set.projIcc 0 T hT 0)).1.trans
      (hM (Set.projIcc 0 T hT 0)).2
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hH : 0 ≤ H :=
    (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).1.trans
      (hhazardBound 0 (Set.mem_Ici.mpr le_rfl)).2
  have hK : 0 ≤ K := dist_nonneg
  have hR : 0 ≤ R := (norm_nonneg (terminal 0)).trans (hterminalBound 0)
  have hboundaryBound (time : ℝ) :
      |extendMeanPath hT boundary time| ≤ K := by
    have h := abs_extendMeanPath_sub_le_dist hT boundary 0 time
    simpa [K, extendMeanPath] using h
  have holdMeas : AEStronglyMeasurable oldPart := by
    dsimp [oldPart]
    exact (((hterminal.measurable.comp
      (measurable_id.add measurable_const)).aestronglyMeasurable.mul
      (Real.continuous_exp.measurable.comp
        ((continuous_oldKillingKernel hT hazard hhazard M rho m).measurable.comp
          (measurable_id.prodMk measurable_const)).neg).aestronglyMeasurable).mul
      hinitial.aestronglyMeasurable)
  have holdBound : ∀ x, ‖oldPart x‖ ≤ R * |initial x| := by
    intro x
    by_cases hx : x < 0
    · simp [oldPart, hinitialNegative x hx]
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hk0 : 0 ≤ oldMeanPathKilling hT hazard M rho m x T :=
        oldMeanPathKilling_nonneg hT m hrho hM
          (fun a ha => (hhazardBound a ha).1) hx0 hT
      have hexp : Real.exp (-oldMeanPathKilling hT hazard M rho m x T) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
      dsimp [oldPart]
      simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        |terminal (x + T)| *
              Real.exp (-oldMeanPathKilling hT hazard M rho m x T) *
              |initial x| ≤
            R * 1 * |initial x| := by
          gcongr
          simpa [Real.norm_eq_abs] using hterminalBound (x + T)
        _ = R * |initial x| := by ring
  have holdIntegrable : Integrable oldPart := by
    exact (hinitial.abs.const_mul R).mono holdMeas
      (ae_of_all _ fun x => by
        simpa [Real.norm_eq_abs, abs_of_nonneg hR] using holdBound x)
  have hresetMeas :
      AEStronglyMeasurable (Function.uncurry resetIntegrand) := by
    dsimp [resetIntegrand]
    have hk := (continuous_oldKillingKernel hT hazard hhazard M rho m).measurable
    exact (((((continuous_meanPathFeedback hT M rho m).measurable.comp
      measurable_snd).aestronglyMeasurable.mul
      (hhazard.measurable.comp
        (measurable_fst.add measurable_snd)).aestronglyMeasurable).mul
      ((continuous_extendMeanPath hT boundary).measurable.comp
        measurable_snd).aestronglyMeasurable).mul
      (Real.continuous_exp.measurable.comp hk.neg).aestronglyMeasurable).mul
      hinitial.aestronglyMeasurable.comp_fst
  let g : ℝ → ℝ := fun x => C * H * K * |initial x|
  have hg : Integrable g := hinitial.abs.const_mul (C * H * K)
  have hresetBound :
      ∀ x time, time ∈ Set.Ioc (0 : ℝ) T →
        ‖resetIntegrand x time‖ ≤ ‖g x‖ := by
    intro x time htime
    by_cases hx : x < 0
    · simp [resetIntegrand, g, hinitialNegative x hx]
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      have hage : 0 ≤ x + time := add_nonneg hx0 htime.1.le
      have hfeedback :=
        meanPathFeedback_le hT m hrho hM time
      have hk0 : 0 ≤ oldMeanPathKilling hT hazard M rho m x time :=
        oldMeanPathKilling_nonneg hT m hrho hM
          (fun a ha => (hhazardBound a ha).1) hx0 htime.1.le
      have hexp : Real.exp (-oldMeanPathKilling hT hazard M rho m x time) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0)
      have hhaz := hhazardBound (x + time) (Set.mem_Ici.mpr hage)
      have hfeedback0 := meanPathFeedback_nonneg hT m hrho hM time
      dsimp [resetIntegrand, g]
      simp only [abs_mul,
        abs_of_nonneg hfeedback0, abs_of_nonneg hhaz.1,
        abs_of_pos (Real.exp_pos _)]
      rw [abs_of_nonneg hC, abs_of_nonneg hH, abs_of_nonneg hK, abs_abs]
      calc
        meanPathFeedback hT M rho m time * hazard (x + time) *
              |extendMeanPath hT boundary time| *
              Real.exp (-oldMeanPathKilling hT hazard M rho m x time) *
              |initial x| ≤
            C * hazard (x + time) *
              |extendMeanPath hT boundary time| *
              Real.exp (-oldMeanPathKilling hT hazard M rho m x time) *
              |initial x| := by
          gcongr
          exact hhaz.1
        _ ≤ C * H * |extendMeanPath hT boundary time| *
              Real.exp (-oldMeanPathKilling hT hazard M rho m x time) *
              |initial x| := by
          gcongr
          exact hhaz.2
        _ ≤ C * H * K *
              Real.exp (-oldMeanPathKilling hT hazard M rho m x time) *
              |initial x| := by
          gcongr
          exact hboundaryBound time
        _ ≤ C * H * K * 1 * |initial x| := by
          gcongr
        _ = C * H * K * |initial x| := by ring
  have hresetIntegrable : Integrable resetPart := by
    exact integrable_intervalIntegral_of_dominated resetIntegrand hresetMeas
      g hg T hT hresetBound
  have hswap :
      (∫ x : ℝ, resetPart x) =
        ∫ time in (0 : ℝ)..T, ∫ x : ℝ, resetIntegrand x time := by
    exact integral_interval_integral_swap_of_dominated resetIntegrand hresetMeas
      g hg T hT hresetBound
  have hbackwardKilling (x finish : ℝ) :
      backwardAgeKilling (meanPathFeedback hT M rho m) hazard x 0 finish =
        oldMeanPathKilling hT hazard M rho m x finish := by
    unfold backwardAgeKilling oldMeanPathKilling
    apply intervalIntegral.integral_congr
    intro time _htime
    ring_nf
  calc
    (∫ x : ℝ,
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T x 0 * initial x) =
      ∫ x : ℝ, oldPart x + resetPart x := by
        apply integral_congr_ae
        filter_upwards with x
        unfold backwardAgeObservable
        simp only [sub_zero]
        dsimp [oldPart, resetPart, resetIntegrand]
        simp_rw [hbackwardKilling]
        rw [intervalIntegral.integral_mul_const]
        ring
    _ = (∫ x : ℝ, oldPart x) + ∫ x : ℝ, resetPart x := by
      exact integral_add holdIntegrable hresetIntegrable
    _ = oldTestContribution hT initial hazard M rho m terminal T +
        ∫ time in (0 : ℝ)..T, ∫ x : ℝ, resetIntegrand x time := by
      rw [hswap]
      congr 1
      unfold oldTestContribution
      apply integral_congr_ae
      filter_upwards with x
      dsimp [oldPart]
      change terminal (x + T) *
          Real.exp (-(∫ s in (0 : ℝ)..T,
            meanPathFeedback hT M rho m s * hazard (x + s))) * initial x =
        terminal (x + T) * initial x *
          Real.exp (-(∫ s in (0 : ℝ)..T,
            meanPathFeedback hT M rho m s * hazard (x + s)))
      ring
    _ = oldTestContribution hT initial hazard M rho m terminal T +
        ∫ time in (0 : ℝ)..T,
          renewalForwardSource hT initial hazard M rho m time *
            extendMeanPath hT boundary time := by
      congr 1
      apply intervalIntegral.integral_congr
      intro time _htime
      unfold renewalForwardSource oldMeanContribution
      dsimp [resetIntegrand]
      rw [← integral_const_mul, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      unfold oldMeanPathKilling
      ring

/-- Exact backward representation of compactly supported terminal moments
for an integrable (not necessarily compactly supported or continuous)
initial density. -/
theorem densityFromMeanPath_backward_duality_of_integrable
    {T : ℝ} (hT : 0 ≤ T)
    (initial terminal hazard : ℝ → ℝ)
    (hinitial : Integrable initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hterminal : Continuous terminal)
    (hterminalCompact : HasCompactSupport terminal)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (B rho H : ℝ) (m : ℕ)
    (hrho : 0 < rho) (hM : IsBoundedNonnegativeMeanPath M B)
    (hhazardBound : ∀ age ∈ Set.Ici (0 : ℝ),
      0 ≤ hazard age ∧ hazard age ≤ H)
    (hfixed : IsMeanCharacteristicEquation hT initial hazard rho m M)
    (boundary : FiniteHorizonMeanPath T)
    (hboundaryEq : ∀ t : Set.Icc (0 : ℝ) T,
      boundary t =
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T 0 t.1) :
    (∫ age in Set.Ici (0 : ℝ),
        terminal age *
          densityFromMeanPath hT initial hazard M rho m age T) =
      ∫ x : ℝ, initial x *
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T x 0 := by
  rw [integral_test_densityFromMeanPath_eq_characteristicTestMoment_of_integrable
    hT initial hazard terminal hinitial hinitialNegative hhazard hterminal
    hterminalCompact M B rho H m hrho hM hhazardBound hT]
  unfold characteristicTestMoment
  rw [newbornTestContribution_eq_backward_oldSource_of_integrable hT initial
    terminal hazard hinitial hinitialNegative hterminal hhazard M B rho H m
    hrho hM hhazardBound hfixed boundary hboundaryEq]
  have hinitialBackward :=
    integral_initial_backwardObservable_eq_old_add_source_of_integrable hT
      initial terminal hazard hinitial hinitialNegative hterminal
      hterminalCompact hhazard M B rho H m hrho hM hhazardBound boundary
  rw [← hinitialBackward]
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- Exact backward representation of every compactly supported terminal
moment of the characteristic density. -/
theorem densityFromMeanPath_backward_duality {T : ℝ} (hT : 0 ≤ T)
    (initial terminal hazard : ℝ → ℝ)
    (hinitial : Continuous initial) (hinitialCompact : HasCompactSupport initial)
    (hinitialNegative : ∀ x, x < 0 → initial x = 0)
    (hterminal : Continuous terminal)
    (hterminalCompact : HasCompactSupport terminal)
    (hhazard : Continuous hazard)
    (M : FiniteHorizonMeanPath T) (rho : ℝ) (m : ℕ)
    (hfixed : IsMeanCharacteristicFixedPoint hT initial hazard hinitial
      hinitialCompact hhazard rho m M)
    (boundary : FiniteHorizonMeanPath T)
    (hboundaryEq : ∀ t : Set.Icc (0 : ℝ) T,
      boundary t =
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T 0 t.1) :
    (∫ age in Set.Ici (0 : ℝ),
        terminal age *
          densityFromMeanPath hT initial hazard M rho m age T) =
      ∫ x : ℝ, initial x *
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          (meanPathFeedback hT M rho m) hazard T x 0 := by
  rw [integral_test_densityFromMeanPath_eq_characteristicTestMoment hT
    initial hazard terminal hinitial hinitialCompact hinitialNegative
    hhazard hterminal hterminalCompact M rho m hT]
  unfold characteristicTestMoment
  rw [newbornTestContribution_eq_backward_oldSource hT initial terminal hazard
    hinitial hinitialCompact hterminal hhazard M rho m hfixed boundary
    hboundaryEq]
  have hinitialBackward :=
    integral_initial_backwardObservable_eq_old_add_source hT initial terminal
      hazard hinitial hinitialCompact hterminal hhazard M rho m boundary
  rw [← hinitialBackward]
  apply integral_congr_ae
  filter_upwards with x
  ring

/-! ## Short-horizon PDMP--PDE marginal identification -/

/-- On a slab where the backward Volterra map is contractive, the explicitly
constructed scalar renewal PDMP has exactly the characteristic-density
marginal.  Equality is proved by the compactly supported continuous test
family, using the two backward-duality identities above. -/
theorem scalarAgeRealTimeMarginal_eq_densityFromMeanPath_of_short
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
      hinitialCompact hhazard rho m M)
    (hcontract :
      backwardBoundaryContractionCoefficient T
        ((B / rho) ^ (m - 1)) H < 1) :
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
    exists_unique_backwardBoundaryEquation_on_Icc hT (terminal : ℝ → ℝ)
      (meanPathFeedback hT M rho m) hazard terminal.continuous
      (continuous_meanPathFeedback hT M rho m) hhazard C H
      (fun t _ht => ⟨meanPathFeedback_nonneg hT m hrho hM t,
        meanPathFeedback_le hT m hrho hM t⟩)
      (fun age _hage => hhazardBound age) hcontract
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
  have hbackwardContinuous : Continuous (fun age =>
      backwardAgeObservable (terminal : ℝ → ℝ)
        (extendMeanPath hT boundary) (meanPathFeedback hT M rho m)
        hazard T age 0) := by
    exact (continuous_backwardAgeObservable (terminal : ℝ → ℝ)
      (extendMeanPath hT boundary) (meanPathFeedback hT M rho m) hazard
      terminal.continuous (continuous_extendMeanPath hT boundary)
      (continuous_meanPathFeedback hT M rho m) hhazard T).comp
        (continuous_id.prodMk continuous_const)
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
      hinitial.measurable.aemeasurable (by
        exact ae_of_all _ fun age => hinitialNonneg age) _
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

/-! ## Physical half-line hazard specialization -/

@[simp] theorem clampedAgeHazard_eq_of_nonneg
    (hazard : ℝ → ℝ) {age : ℝ} (hage : 0 ≤ age) :
    clampedAgeHazard hazard age = hazard age := by
  simp [clampedAgeHazard, max_eq_left hage]

theorem backwardAgeKilling_clamped_eq
    (multiplier hazard : ℝ → ℝ)
    {age start finish : ℝ} (hage : 0 ≤ age) (hstart : start ≤ finish) :
    backwardAgeKilling multiplier (clampedAgeHazard hazard)
        age start finish =
      backwardAgeKilling multiplier hazard age start finish := by
  unfold backwardAgeKilling
  apply intervalIntegral.integral_congr
  intro time htime
  rw [Set.uIcc_of_le hstart] at htime
  change multiplier time * clampedAgeHazard hazard (age + time - start) =
    multiplier time * hazard (age + time - start)
  have hageTime : 0 ≤ age + time - start := by
    linarith [htime.1]
  rw [clampedAgeHazard_eq_of_nonneg hazard hageTime]

theorem backwardAgeObservable_clamped_eq
    (terminal boundary multiplier hazard : ℝ → ℝ)
    {T age time : ℝ} (hage : 0 ≤ age) (htime : time ≤ T) :
    backwardAgeObservable terminal boundary multiplier
        (clampedAgeHazard hazard) T age time =
      backwardAgeObservable terminal boundary multiplier hazard T age time := by
  unfold backwardAgeObservable
  rw [backwardAgeKilling_clamped_eq multiplier hazard hage htime]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le htime] at hr
  have hageR : 0 ≤ age + r - time := by
    linarith [hr.1]
  change multiplier r * clampedAgeHazard hazard (age + r - time) *
      boundary r *
        Real.exp
          (-backwardAgeKilling multiplier (clampedAgeHazard hazard)
            age time r) =
    multiplier r * hazard (age + r - time) * boundary r *
      Real.exp (-backwardAgeKilling multiplier hazard age time r)
  rw [clampedAgeHazard_eq_of_nonneg hazard hageR]
  rw [backwardAgeKilling_clamped_eq multiplier hazard hage hr.1]

/-- The backward boundary equation is unchanged by clamping the hazard,
because every reset characteristic has nonnegative age. -/
theorem backwardBoundaryEquation_clamped_iff {T : ℝ} (hT : 0 ≤ T)
    (terminal multiplier hazard : ℝ → ℝ)
    (boundary : FiniteHorizonMeanPath T) :
    (∀ t : Set.Icc (0 : ℝ) T,
      boundary t =
        backwardAgeObservable terminal (extendMeanPath hT boundary)
          multiplier (clampedAgeHazard hazard) T 0 t.1) ↔
      ∀ t : Set.Icc (0 : ℝ) T,
        boundary t =
          backwardAgeObservable terminal (extendMeanPath hT boundary)
            multiplier hazard T 0 t.1 := by
  constructor <;> intro h t
  · rw [← backwardAgeObservable_clamped_eq terminal
      (extendMeanPath hT boundary) multiplier hazard (age := 0)
      (time := t.1) (T := T) le_rfl t.property.2]
    exact h t
  · rw [backwardAgeObservable_clamped_eq terminal
      (extendMeanPath hT boundary) multiplier hazard (age := 0)
      (time := t.1) (T := T) le_rfl t.property.2]
    exact h t

/-- Physical-hazard form of the short-horizon identification theorem.  The
PDMP uses the globally measurable clamped extension, while the analytic
density retains the manuscript's hazard on nonnegative ages. -/
theorem scalarAgeRealTimeMarginal_clamped_eq_densityFromMeanPath_of_short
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
      hinitialCompact hhazard rho m M)
    (hcontract :
      backwardBoundaryContractionCoefficient T
        ((B / rho) ^ (m - 1)) H < 1) :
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
    exists_unique_backwardBoundaryEquation_on_Icc hT (terminal : ℝ → ℝ)
      (meanPathFeedback hT M rho m) (clampedAgeHazard hazard)
      terminal.continuous (continuous_meanPathFeedback hT M rho m)
      (continuous_clampedAgeHazard hazard hhazard) C H
      (fun t _ht => ⟨meanPathFeedback_nonneg hT m hrho hM t,
        meanPathFeedback_le hT m hrho hM t⟩)
      (fun age _hage => hclampedBounds age) hcontract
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

/-- The concrete PDMP attached to a nonlinear mild solution has the analytic
density slice as its terminal marginal on every backward-contracting slab. -/
theorem finiteHorizonMildSolutionRealTimeMarginal_eq_ageDensitySliceMeasure_of_short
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
      hinitial hinitialCompact hhazard B rho m density)
    (hcontract :
      backwardBoundaryContractionCoefficient T
        ((B / rho) ^ (m - 1)) H < 1) :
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
    scalarAgeRealTimeMarginal_clamped_eq_densityFromMeanPath_of_short hT
      initial hazard hinitial hinitialCompact hinitialNonneg hinitialNegative
      hinitialMass hhazard M B rho H m hrho hM hhazardBound hfixed hcontract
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
