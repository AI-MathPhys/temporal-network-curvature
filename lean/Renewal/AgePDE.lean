import Renewal.Foundations

/-!
# Characteristic construction for the nonlinear age equation

This module formalizes the two characteristic branches in the manuscript's
age-structured equation.  It proves their exact killing ODEs, the initial and
renewal-boundary traces, nonnegativity, and matching at the characteristic
interface.  The scalar multiplier and boundary flux are explicit inputs here;
solving their nonlinear consistency equation is a later step.
-/

open MeasureTheory intervalIntegral Set

namespace Renewal.AgePDE

/-- Integrated killing along a characteristic born with initial age `x`. -/
noncomputable def oldKilling
    (multiplier hazard : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, multiplier s * hazard (x + s)

/-- The part of the density transported from the initial density. -/
noncomputable def oldCharacteristic
    (initial multiplier hazard : ℝ → ℝ) (x t : ℝ) : ℝ :=
  initial x * Real.exp (-oldKilling multiplier hazard x t)

/-- Integrated killing along a characteristic born at physical time `birth`. -/
noncomputable def newbornKilling
    (multiplier hazard : ℝ → ℝ) (birth age : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..age, multiplier (birth + s) * hazard s

/-- The part of the density injected through the renewal boundary. -/
noncomputable def newbornCharacteristic
    (flux multiplier hazard : ℝ → ℝ) (birth age : ℝ) : ℝ :=
  flux birth * Real.exp (-newbornKilling multiplier hazard birth age)

/-- Integrated killing for a general controlled reset rate depending jointly
on physical time and age. -/
noncomputable def controlledNewbornKilling
    (rate : ℝ → ℝ → ℝ) (birth age : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..age, rate (birth + s) s

/-- Density injected by resets after time zero for a general controlled rate.
At observation time `t`, mass of age `a` was born at `t-a`. -/
noncomputable def controlledResetBornDensity
    (flux : ℝ → ℝ) (rate : ℝ → ℝ → ℝ) (t a : ℝ) : ℝ :=
  flux (t - a) * Real.exp (-controlledNewbornKilling rate (t - a) a)

theorem controlledResetBornDensity_formula
    (flux : ℝ → ℝ) (rate : ℝ → ℝ → ℝ) (t a : ℝ) :
    controlledResetBornDensity flux rate t a =
      flux (t - a) * Real.exp
        (-(∫ s in (0 : ℝ)..a, rate (t - a + s) s)) := by
  rfl

/-- A positive reset-flux window and a bounded controlled rate give the
uniform recent-age density floor used in the profile-relaxation argument. -/
theorem controlledResetBornDensity_recent_age_floor
    (flux : ℝ → ℝ) (rate : ℝ → ℝ → ℝ)
    (t a ε fluxMin rateMax : ℝ)
    (ha : 0 ≤ a) (haε : a ≤ ε)
    (hfluxMin : 0 ≤ fluxMin)
    (hflux : fluxMin ≤ flux (t - a))
    (hrateMax : 0 ≤ rateMax)
    (hrateIntegrable : IntervalIntegrable
      (fun s ↦ rate (t - a + s) s) volume 0 a)
    (hrate : ∀ s ∈ Set.Icc (0 : ℝ) a,
      rate (t - a + s) s ≤ rateMax) :
    fluxMin * Real.exp (-rateMax * ε) ≤
      controlledResetBornDensity flux rate t a := by
  have hkillingLe :
      controlledNewbornKilling rate (t - a) a ≤ rateMax * a := by
    unfold controlledNewbornKilling
    have hmono := intervalIntegral.integral_mono_on ha hrateIntegrable
      (_root_.intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ ↦ rateMax) volume 0 a) hrate
    simpa [mul_comm] using hmono
  have hkillingEps :
      controlledNewbornKilling rate (t - a) a ≤ rateMax * ε :=
    hkillingLe.trans (mul_le_mul_of_nonneg_left haε hrateMax)
  have hexp :
      Real.exp (-rateMax * ε) ≤
        Real.exp (-controlledNewbornKilling rate (t - a) a) :=
    Real.exp_le_exp.mpr (by linarith)
  unfold controlledResetBornDensity
  exact (mul_le_mul_of_nonneg_left hexp hfluxMin).trans
    (mul_le_mul_of_nonneg_right hflux
      (Real.exp_pos (-controlledNewbornKilling rate (t - a) a)).le)

/-- If a full controlled density contains its reset-born component, it obeys
the same recent-age floor. -/
theorem controlledDensity_recent_age_floor
    (density flux : ℝ → ℝ) (rate : ℝ → ℝ → ℝ)
    (t a ε fluxMin rateMax : ℝ)
    (ha : 0 ≤ a) (haε : a ≤ ε)
    (hfluxMin : 0 ≤ fluxMin)
    (hflux : fluxMin ≤ flux (t - a))
    (hrateMax : 0 ≤ rateMax)
    (hrateIntegrable : IntervalIntegrable
      (fun s ↦ rate (t - a + s) s) volume 0 a)
    (hrate : ∀ s ∈ Set.Icc (0 : ℝ) a,
      rate (t - a + s) s ≤ rateMax)
    (hcontains : controlledResetBornDensity flux rate t a ≤ density a) :
    fluxMin * Real.exp (-rateMax * ε) ≤ density a :=
  (controlledResetBornDensity_recent_age_floor flux rate t a ε fluxMin rateMax
    ha haε hfluxMin hflux hrateMax hrateIntegrable hrate).trans hcontains

/-- The manuscript's explicit characteristic formula, with the initial branch
used on and above `a = t` and the renewal-boundary branch below it. -/
noncomputable def characteristicDensity
    (initial flux multiplier hazard : ℝ → ℝ) (a t : ℝ) : ℝ :=
  if t ≤ a then
    oldCharacteristic initial multiplier hazard (a - t) t
  else
    newbornCharacteristic flux multiplier hazard (t - a) a

@[simp] theorem oldKilling_zero
    (multiplier hazard : ℝ → ℝ) (x : ℝ) :
    oldKilling multiplier hazard x 0 = 0 := by
  simp [oldKilling]

@[simp] theorem newbornKilling_zero
    (multiplier hazard : ℝ → ℝ) (birth : ℝ) :
    newbornKilling multiplier hazard birth 0 = 0 := by
  simp [newbornKilling]

@[simp] theorem oldCharacteristic_zero
    (initial multiplier hazard : ℝ → ℝ) (x : ℝ) :
    oldCharacteristic initial multiplier hazard x 0 = initial x := by
  simp [oldCharacteristic]

@[simp] theorem newbornCharacteristic_zero
    (flux multiplier hazard : ℝ → ℝ) (birth : ℝ) :
    newbornCharacteristic flux multiplier hazard birth 0 = flux birth := by
  simp [newbornCharacteristic]

/-- Exact transport/killing ODE on an initial-data characteristic. -/
theorem oldCharacteristic_hasDerivAt
    (initial multiplier hazard : ℝ → ℝ) (x t : ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard) :
    HasDerivAt (oldCharacteristic initial multiplier hazard x)
      (-multiplier t * hazard (x + t) *
        oldCharacteristic initial multiplier hazard x t) t := by
  let killingRate : ℝ → ℝ := fun s => multiplier s * hazard (x + s)
  have hrate : Continuous killingRate :=
    hmultiplier.mul (hhazard.comp (continuous_const.add continuous_id))
  have hIntegral : HasDerivAt
      (fun u => ∫ s in (0 : ℝ)..u, killingRate s) (killingRate t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hrate.intervalIntegrable 0 t)
      hrate.aestronglyMeasurable.stronglyMeasurableAtFilter
      hrate.continuousAt
  have hExp : HasDerivAt
      (fun u => Real.exp (-(∫ s in (0 : ℝ)..u, killingRate s)))
      (Real.exp (-(∫ s in (0 : ℝ)..t, killingRate s)) * (-killingRate t)) t :=
    hIntegral.neg.exp
  have h := hExp.const_mul (initial x)
  convert h using 1
  all_goals simp only [oldCharacteristic, oldKilling, killingRate]
  all_goals ring

/-- Exact transport/killing ODE on a reset-born characteristic. -/
theorem newbornCharacteristic_hasDerivAt
    (flux multiplier hazard : ℝ → ℝ) (birth age : ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard) :
    HasDerivAt (newbornCharacteristic flux multiplier hazard birth)
      (-multiplier (birth + age) * hazard age *
        newbornCharacteristic flux multiplier hazard birth age) age := by
  let killingRate : ℝ → ℝ := fun s => multiplier (birth + s) * hazard s
  have hrate : Continuous killingRate :=
    (hmultiplier.comp (continuous_const.add continuous_id)).mul hhazard
  have hIntegral : HasDerivAt
      (fun u => ∫ s in (0 : ℝ)..u, killingRate s) (killingRate age) age :=
    intervalIntegral.integral_hasDerivAt_right
      (hrate.intervalIntegrable 0 age)
      hrate.aestronglyMeasurable.stronglyMeasurableAtFilter
      hrate.continuousAt
  have hExp : HasDerivAt
      (fun u => Real.exp (-(∫ s in (0 : ℝ)..u, killingRate s)))
      (Real.exp (-(∫ s in (0 : ℝ)..age, killingRate s)) * (-killingRate age)) age :=
    hIntegral.neg.exp
  have h := hExp.const_mul (flux birth)
  convert h using 1
  all_goals simp only [newbornCharacteristic, newbornKilling, killingRate]
  all_goals ring

/-- The characteristic construction has the prescribed initial trace on all
nonnegative ages. -/
theorem characteristicDensity_initial
    (initial flux multiplier hazard : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    characteristicDensity initial flux multiplier hazard a 0 = initial a := by
  simp [characteristicDensity, ha]

/-- At every positive time, the characteristic construction has exactly the
prescribed renewal-boundary value. -/
theorem characteristicDensity_boundary
    (initial flux multiplier hazard : ℝ → ℝ) (t : ℝ) (ht : 0 < t) :
    characteristicDensity initial flux multiplier hazard 0 t = flux t := by
  simp [characteristicDensity, not_le.mpr ht]

/-- The old and reset-born formulas agree at `a = t` when the usual corner
compatibility condition `p₀(0) = r(0)` holds. -/
theorem characteristic_branches_match
    (initial flux multiplier hazard : ℝ → ℝ) (t : ℝ)
    (hcorner : initial 0 = flux 0) :
    oldCharacteristic initial multiplier hazard 0 t =
      newbornCharacteristic flux multiplier hazard 0 t := by
  unfold oldCharacteristic newbornCharacteristic oldKilling newbornKilling
  rw [hcorner]
  simp only [zero_add]

/-- On a characteristic emanating from a nonnegative initial age, the
assembled density is exactly the old-data branch. -/
theorem characteristicDensity_old_ray
    (initial flux multiplier hazard : ℝ → ℝ) (x t : ℝ) (hx : 0 ≤ x) :
    characteristicDensity initial flux multiplier hazard (x + t) t =
      oldCharacteristic initial multiplier hazard x t := by
  unfold characteristicDensity
  rw [if_pos (by linarith : t ≤ x + t)]
  congr 1
  ring

/-- On a characteristic born from the renewal boundary at a positive time,
the assembled density is exactly the newborn branch. -/
theorem characteristicDensity_newborn_ray
    (initial flux multiplier hazard : ℝ → ℝ) (birth age : ℝ)
    (hbirth : 0 < birth) :
    characteristicDensity initial flux multiplier hazard age (birth + age) =
      newbornCharacteristic flux multiplier hazard birth age := by
  unfold characteristicDensity
  rw [if_neg (by linarith : ¬ birth + age ≤ age)]
  congr 1
  ring

/-- The assembled characteristic density satisfies the transport--killing
equation along every ray emanating from the initial half-line. -/
theorem characteristicDensity_old_ray_hasDerivAt
    (initial flux multiplier hazard : ℝ → ℝ) (x t : ℝ) (hx : 0 ≤ x)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard) :
    HasDerivAt
      (fun s => characteristicDensity initial flux multiplier hazard (x + s) s)
      (-multiplier t * hazard (x + t) *
        characteristicDensity initial flux multiplier hazard (x + t) t) t := by
  have hfun : (fun s => characteristicDensity initial flux multiplier hazard (x + s) s) =
      oldCharacteristic initial multiplier hazard x := by
    funext s
    exact characteristicDensity_old_ray initial flux multiplier hazard x s hx
  rw [hfun, characteristicDensity_old_ray initial flux multiplier hazard x t hx]
  exact oldCharacteristic_hasDerivAt initial multiplier hazard x t hmultiplier hhazard

/-- The assembled characteristic density satisfies the transport--killing
equation along every ray emanating from a positive renewal-boundary time. -/
theorem characteristicDensity_newborn_ray_hasDerivAt
    (initial flux multiplier hazard : ℝ → ℝ) (birth age : ℝ)
    (hbirth : 0 < birth)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard) :
    HasDerivAt
      (fun s => characteristicDensity initial flux multiplier hazard s (birth + s))
      (-multiplier (birth + age) * hazard age *
        characteristicDensity initial flux multiplier hazard age (birth + age)) age := by
  have hfun :
      (fun s => characteristicDensity initial flux multiplier hazard s (birth + s)) =
        newbornCharacteristic flux multiplier hazard birth := by
    funext s
    exact characteristicDensity_newborn_ray initial flux multiplier hazard birth s hbirth
  rw [hfun, characteristicDensity_newborn_ray initial flux multiplier hazard birth age hbirth]
  exact newbornCharacteristic_hasDerivAt flux multiplier hazard birth age
    hmultiplier hhazard

/-- Characteristic (mild) transport semantics for an age density with
prescribed multiplier and boundary flux. -/
def SatisfiesCharacteristicTransport
    (density : ℝ → ℝ → ℝ) (multiplier hazard : ℝ → ℝ) : Prop :=
  (∀ x t, 0 ≤ x → HasDerivAt (fun s => density (x + s) s)
    (-multiplier t * hazard (x + t) * density (x + t) t) t) ∧
  (∀ birth age, 0 < birth → HasDerivAt (fun s => density s (birth + s))
    (-multiplier (birth + age) * hazard age * density age (birth + age)) age)

/-- The explicit characteristic formula is a mild transport solution for
every continuous supplied multiplier and hazard. -/
theorem characteristicDensity_satisfiesCharacteristicTransport
    (initial flux multiplier hazard : ℝ → ℝ)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard) :
    SatisfiesCharacteristicTransport
      (characteristicDensity initial flux multiplier hazard) multiplier hazard := by
  constructor
  · intro x t hx
    exact characteristicDensity_old_ray_hasDerivAt initial flux multiplier hazard
      x t hx hmultiplier hhazard
  · intro birth age hbirth
    exact characteristicDensity_newborn_ray_hasDerivAt initial flux multiplier hazard
      birth age hbirth hmultiplier hhazard

/-- Uniqueness on a characteristic issued from the initial line.  The proof
uses the exact integrating factor and therefore needs no global Lipschitz or
boundedness assumption. -/
theorem characteristicTransport_old_ray_unique
    (density : ℝ → ℝ → ℝ) (initial multiplier hazard : ℝ → ℝ)
    (htransport : SatisfiesCharacteristicTransport density multiplier hazard)
    (hinitial : ∀ a, 0 ≤ a → density a 0 = initial a)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    density (x + t) t = oldCharacteristic initial multiplier hazard x t := by
  let rate : ℝ → ℝ := fun s => multiplier s * hazard (x + s)
  let A : ℝ → ℝ := fun s => oldKilling multiplier hazard x s
  let f : ℝ → ℝ := fun s => density (x + s) s
  let z : ℝ → ℝ := fun s => f s * Real.exp (A s)
  have hrate : Continuous rate :=
    hmultiplier.mul (hhazard.comp (continuous_const.add continuous_id))
  have hA : ∀ s, HasDerivAt A (rate s) s := by
    intro s
    exact intervalIntegral.integral_hasDerivAt_right
      (hrate.intervalIntegrable 0 s)
      hrate.aestronglyMeasurable.stronglyMeasurableAtFilter hrate.continuousAt
  have hf : ∀ s, HasDerivAt f (-rate s * f s) s := by
    intro s
    dsimp [f, rate]
    convert htransport.1 x s hx using 1
    all_goals ring
  have hz : ∀ s, HasDerivAt z 0 s := by
    intro s
    have hprod := (hf s).mul (hA s).exp
    dsimp [z] at hprod ⊢
    convert hprod using 1
    all_goals ring
  have hzcont : ContinuousOn z (Set.Icc (0 : ℝ) t) :=
    fun s _ => (hz s).continuousAt.continuousWithinAt
  have hzright : ∀ s ∈ Set.Ico (0 : ℝ) t,
      HasDerivWithinAt z 0 (Set.Ici s) s :=
    fun s _ => (hz s).hasDerivWithinAt
  have hconst := constant_of_has_deriv_right_zero hzcont hzright t
    (Set.right_mem_Icc.mpr ht)
  change f t * Real.exp (A t) = f 0 * Real.exp (A 0) at hconst
  unfold oldCharacteristic
  calc
    density (x + t) t =
        (density (x + t) t * Real.exp (A t)) * Real.exp (-A t) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ = (density (x + 0) 0 * Real.exp (A 0)) * Real.exp (-A t) := by
      simpa [f] using congrArg (fun y => y * Real.exp (-A t)) hconst
    _ = initial x * Real.exp (-oldKilling multiplier hazard x t) := by
      simp [A, hinitial x hx]

/-- Uniqueness on a characteristic issued from the renewal boundary. -/
theorem characteristicTransport_newborn_ray_unique
    (density : ℝ → ℝ → ℝ) (flux multiplier hazard : ℝ → ℝ)
    (htransport : SatisfiesCharacteristicTransport density multiplier hazard)
    (hboundary : ∀ birth, 0 < birth → density 0 birth = flux birth)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (birth age : ℝ) (hbirth : 0 < birth) (hage : 0 ≤ age) :
    density age (birth + age) =
      newbornCharacteristic flux multiplier hazard birth age := by
  let rate : ℝ → ℝ := fun s => multiplier (birth + s) * hazard s
  let A : ℝ → ℝ := fun s => newbornKilling multiplier hazard birth s
  let f : ℝ → ℝ := fun s => density s (birth + s)
  let z : ℝ → ℝ := fun s => f s * Real.exp (A s)
  have hrate : Continuous rate :=
    (hmultiplier.comp (continuous_const.add continuous_id)).mul hhazard
  have hA : ∀ s, HasDerivAt A (rate s) s := by
    intro s
    exact intervalIntegral.integral_hasDerivAt_right
      (hrate.intervalIntegrable 0 s)
      hrate.aestronglyMeasurable.stronglyMeasurableAtFilter hrate.continuousAt
  have hf : ∀ s, HasDerivAt f (-rate s * f s) s := by
    intro s
    dsimp [f, rate]
    convert htransport.2 birth s hbirth using 1
    all_goals ring
  have hz : ∀ s, HasDerivAt z 0 s := by
    intro s
    have hprod := (hf s).mul (hA s).exp
    dsimp [z] at hprod ⊢
    convert hprod using 1
    all_goals ring
  have hzcont : ContinuousOn z (Set.Icc (0 : ℝ) age) :=
    fun s _ => (hz s).continuousAt.continuousWithinAt
  have hzright : ∀ s ∈ Set.Ico (0 : ℝ) age,
      HasDerivWithinAt z 0 (Set.Ici s) s :=
    fun s _ => (hz s).hasDerivWithinAt
  have hconst := constant_of_has_deriv_right_zero hzcont hzright age
    (Set.right_mem_Icc.mpr hage)
  change f age * Real.exp (A age) = f 0 * Real.exp (A 0) at hconst
  unfold newbornCharacteristic
  calc
    density age (birth + age) =
        (density age (birth + age) * Real.exp (A age)) * Real.exp (-A age) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ = (density 0 (birth + 0) * Real.exp (A 0)) * Real.exp (-A age) := by
      simpa [f] using congrArg (fun y => y * Real.exp (-A age)) hconst
    _ = flux birth * Real.exp (-newbornKilling multiplier hazard birth age) := by
      simp [A, hboundary birth hbirth]

/-- Converse characteristic theorem on the physical quadrant: every
classical transport solution with the prescribed initial and renewal traces
is exactly the manuscript's explicit two-branch characteristic density. -/
theorem characteristicTransport_eq_characteristicDensity
    (density : ℝ → ℝ → ℝ) (initial flux multiplier hazard : ℝ → ℝ)
    (htransport : SatisfiesCharacteristicTransport density multiplier hazard)
    (hinitial : ∀ a, 0 ≤ a → density a 0 = initial a)
    (hboundary : ∀ birth, 0 < birth → density 0 birth = flux birth)
    (hmultiplier : Continuous multiplier) (hhazard : Continuous hazard)
    (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    density a t = characteristicDensity initial flux multiplier hazard a t := by
  by_cases hta : t ≤ a
  · rw [characteristicDensity, if_pos hta]
    have hx : 0 ≤ a - t := sub_nonneg.mpr hta
    convert characteristicTransport_old_ray_unique density initial multiplier hazard
      htransport hinitial hmultiplier hhazard (a - t) t hx ht using 1
    all_goals ring_nf
  · rw [characteristicDensity, if_neg hta]
    have hbirth : 0 < t - a := sub_pos.mpr (lt_of_not_ge hta)
    convert characteristicTransport_newborn_ray_unique density flux multiplier hazard
      htransport hboundary hmultiplier hhazard (t - a) a hbirth ha using 1
    all_goals ring_nf

/-- Nonnegative data, multiplier, and hazard give a nonnegative density on
both characteristic branches. -/
theorem characteristicDensity_nonneg
    (initial flux multiplier hazard : ℝ → ℝ)
    (hinitial : ∀ a, 0 ≤ initial a) (hflux : ∀ t, 0 ≤ flux t)
    (a t : ℝ) :
    0 ≤ characteristicDensity initial flux multiplier hazard a t := by
  unfold characteristicDensity oldCharacteristic newbornCharacteristic
  split_ifs
  · exact mul_nonneg (hinitial _) (Real.exp_pos _).le
  · exact mul_nonneg (hflux _) (Real.exp_pos _).le

/-- Bare mean hazard of a time-indexed age density. -/
noncomputable def bareMean
    (hazard : ℝ → ℝ) (density : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Set.Ici (0 : ℝ), hazard a * density a t ∂volume

/-- Static-balancing feedback multiplier in the homogeneous `m`-body model. -/
noncomputable def feedback
    (hazard : ℝ → ℝ) (density : ℝ → ℝ → ℝ)
    (rho : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (bareMean hazard density t / rho) ^ (m - 1)

/-- Renewal boundary flux induced by the nonlinear closure. -/
noncomputable def renewalFlux
    (hazard : ℝ → ℝ) (density : ℝ → ℝ → ℝ)
    (rho : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  feedback hazard density rho m t * bareMean hazard density t

theorem renewalFlux_eq_feedback_mul_bareMean
    (hazard : ℝ → ℝ) (density : ℝ → ℝ → ℝ)
    (rho : ℝ) (m : ℕ) (t : ℝ) :
    renewalFlux hazard density rho m t =
      feedback hazard density rho m t * bareMean hazard density t := rfl

/-- Nonlinear characteristic update: compute feedback and renewal flux from
the candidate density, then rebuild the density by characteristics. -/
noncomputable def nonlinearCharacteristicOperator
    (initial hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (density : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  characteristicDensity initial
    (renewalFlux hazard density rho m)
    (feedback hazard density rho m) hazard

/-- Deterministic converse for the closed nonlinear equation on its physical
quadrant.  A classical solution with unit-renewal boundary semantics is
necessarily the explicit self-consistent characteristic construction. -/
theorem nonlinearClassicalSolution_characteristic_formula
    (initial hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (density : ℝ → ℝ → ℝ)
    (htransport : SatisfiesCharacteristicTransport density
      (feedback hazard density rho m) hazard)
    (hinitial : ∀ a, 0 ≤ a → density a 0 = initial a)
    (hboundary : ∀ t, 0 < t →
      density 0 t = renewalFlux hazard density rho m t)
    (hfeedback : Continuous (feedback hazard density rho m))
    (hhazard : Continuous hazard) :
    ∀ a t, 0 ≤ a → 0 ≤ t →
      density a t = nonlinearCharacteristicOperator initial hazard rho m density a t := by
  intro a t ha ht
  exact characteristicTransport_eq_characteristicDensity density initial
    (renewalFlux hazard density rho m) (feedback hazard density rho m) hazard
    htransport hinitial hboundary hfeedback hhazard a t ha ht

/-- A mild nonlinear age solution is a fixed point of the explicit
characteristic update. -/
def IsNonlinearCharacteristicFixedPoint
    (initial hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (density : ℝ → ℝ → ℝ) : Prop :=
  nonlinearCharacteristicOperator initial hazard rho m density = density

/-- Fixed points of the nonlinear characteristic update have the prescribed
initial trace on the nonnegative age half-line. -/
theorem nonlinearCharacteristicFixedPoint_initial
    (initial hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (density : ℝ → ℝ → ℝ)
    (hfixed : IsNonlinearCharacteristicFixedPoint initial hazard rho m density)
    (a : ℝ) (ha : 0 ≤ a) :
    density a 0 = initial a := by
  rw [← hfixed]
  exact characteristicDensity_initial initial
    (renewalFlux hazard density rho m)
    (feedback hazard density rho m) hazard a ha

/-- Fixed points have exactly the self-consistent renewal boundary flux. -/
theorem nonlinearCharacteristicFixedPoint_boundary
    (initial hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (density : ℝ → ℝ → ℝ)
    (hfixed : IsNonlinearCharacteristicFixedPoint initial hazard rho m density)
    (t : ℝ) (ht : 0 < t) :
    density 0 t = renewalFlux hazard density rho m t := by
  have h := characteristicDensity_boundary initial
    (renewalFlux hazard density rho m)
    (feedback hazard density rho m) hazard t ht
  change nonlinearCharacteristicOperator initial hazard rho m density 0 t =
    renewalFlux hazard density rho m t at h
  rw [hfixed] at h
  exact h

/-- With continuous self-consistent feedback, a fixed point of the explicit
operator satisfies the nonlinear transport equation along every old and
renewal-born characteristic. -/
theorem nonlinearCharacteristicFixedPoint_transport
    (initial hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (density : ℝ → ℝ → ℝ)
    (hfixed : IsNonlinearCharacteristicFixedPoint initial hazard rho m density)
    (hfeedback : Continuous (feedback hazard density rho m))
    (hhazard : Continuous hazard) :
    SatisfiesCharacteristicTransport density
      (feedback hazard density rho m) hazard := by
  have h := characteristicDensity_satisfiesCharacteristicTransport initial
    (renewalFlux hazard density rho m)
    (feedback hazard density rho m) hazard hfeedback hhazard
  change SatisfiesCharacteristicTransport
    (nonlinearCharacteristicOperator initial hazard rho m density)
    (feedback hazard density rho m) hazard at h
  rw [hfixed] at h
  exact h

/-- Complete characteristic semantics obtained from the nonlinear fixed-point
identity: transport, initial trace, and renewal boundary. -/
theorem nonlinearCharacteristicFixedPoint_semantics
    (initial hazard : ℝ → ℝ) (rho : ℝ) (m : ℕ)
    (density : ℝ → ℝ → ℝ)
    (hfixed : IsNonlinearCharacteristicFixedPoint initial hazard rho m density)
    (hfeedback : Continuous (feedback hazard density rho m))
    (hhazard : Continuous hazard) :
    SatisfiesCharacteristicTransport density
        (feedback hazard density rho m) hazard ∧
      (∀ a, 0 ≤ a → density a 0 = initial a) ∧
      (∀ t, 0 < t → density 0 t = renewalFlux hazard density rho m t) := by
  exact ⟨nonlinearCharacteristicFixedPoint_transport initial hazard rho m density
      hfixed hfeedback hhazard,
    nonlinearCharacteristicFixedPoint_initial initial hazard rho m density hfixed,
    nonlinearCharacteristicFixedPoint_boundary initial hazard rho m density hfixed⟩

section WeakForwardEquation

/-- Total mass of an age density on the nonnegative half-line. -/
noncomputable def totalMass (density : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Set.Ioi (0 : ℝ), density a t ∂volume

/-- Weak forward equation for the time-dependent age generator
`f' + c h (f(0)-f)`.  This predicate exposes the exact analytic identity a
constructed mild solution must satisfy. -/
def SatisfiesWeakForwardEquation
    (density : ℝ → ℝ → ℝ) (multiplier hazard : ℝ → ℝ) : Prop :=
  ∀ (test testDeriv : ℝ → ℝ),
    (∀ a, HasDerivAt test (testDeriv a) a) →
    ∀ t, HasDerivAt
      (fun s => ∫ a in Set.Ioi (0 : ℝ), test a * density a s ∂volume)
      (∫ a in Set.Ioi (0 : ℝ),
        (testDeriv a + multiplier t * hazard a * (test 0 - test a)) *
          density a t ∂volume) t

/-- Testing the weak age equation with the constant function `1` gives zero
time derivative of total mass. -/
theorem totalMass_hasDerivAt_zero
    (density : ℝ → ℝ → ℝ) (multiplier hazard : ℝ → ℝ)
    (hweak : SatisfiesWeakForwardEquation density multiplier hazard) (t : ℝ) :
    HasDerivAt (totalMass density) 0 t := by
  have h := hweak (fun _ => 1) (fun _ => 0)
    (fun a => hasDerivAt_const a 1) t
  convert h using 1
  · funext s
    simp [totalMass]
  · simp

/-- Every weak solution preserves its initial total mass for all nonnegative
times. -/
theorem totalMass_eq_initial
    (density : ℝ → ℝ → ℝ) (multiplier hazard : ℝ → ℝ)
    (hweak : SatisfiesWeakForwardEquation density multiplier hazard)
    (t : ℝ) (ht : 0 ≤ t) :
    totalMass density t = totalMass density 0 := by
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) t,
      HasDerivWithinAt (totalMass density) 0 (Set.Ici s) s := by
    intro s hs
    exact (totalMass_hasDerivAt_zero density multiplier hazard hweak s).hasDerivWithinAt
  have hcont : ContinuousOn (totalMass density) (Set.Icc (0 : ℝ) t) := by
    intro s hs
    exact (totalMass_hasDerivAt_zero density multiplier hazard hweak s).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont hderiv t (Set.right_mem_Icc.mpr ht)

theorem totalMass_eq_one
    (density : ℝ → ℝ → ℝ) (multiplier hazard : ℝ → ℝ)
    (hweak : SatisfiesWeakForwardEquation density multiplier hazard)
    (hinitial : totalMass density 0 = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    totalMass density t = 1 := by
  rw [totalMass_eq_initial density multiplier hazard hweak t ht, hinitial]

end WeakForwardEquation

end Renewal.AgePDE
