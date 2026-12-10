import Renewal.ExponentialClockTail
import Renewal.ExponentialCompensator
import Renewal.ExponentialMemoryless
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Counts of an exponential renewal clock

This file begins the exact bridge from the already constructed iid
exponential gap sequence to deterministic-time event counts.  The event
`exponentialRenewalCountEvent T n` says that exactly `n` arrivals have
occurred by time `T`.
-/

open MeasureTheory ProbabilityTheory Set Filter

namespace Renewal.FinitePDMP

noncomputable section

/-- Exactly `n` arrivals of the cumulative-gap clock have occurred by
physical time `T`. -/
def exponentialRenewalCountEvent (T : ℝ) (n : ℕ) :
    Set (ℕ → ℝ) :=
  {gap | candidateTime gap n ≤ T ∧ T < candidateTime gap (n + 1)}

/-- Finite-dimensional form of the exact-`n` count event, retaining only
the first `n + 1` gaps on which the event depends. -/
def finiteExponentialRenewalCountEvent (T : ℝ) (n : ℕ) :
    Set (Fin (n + 1) → ℝ) :=
  {clock |
    (∑ i : Fin n, clock i.castSucc) ≤ T ∧
      T < ∑ i : Fin (n + 1), clock i}

theorem measurableSet_finiteExponentialRenewalCountEvent
    (T : ℝ) (n : ℕ) :
    MeasurableSet (finiteExponentialRenewalCountEvent T n) := by
  exact
    (measurableSet_le
      (show Measurable
          (fun clock : Fin (n + 1) → ℝ =>
            ∑ i : Fin n, clock i.castSucc) by
        fun_prop)
      measurable_const).inter
    (measurableSet_lt measurable_const
      (show Measurable
          (fun clock : Fin (n + 1) → ℝ =>
            ∑ i : Fin (n + 1), clock i) by
        fun_prop))

/-- The infinite count event is exactly the pullback of its
`n + 1`-coordinate finite-dimensional version. -/
theorem finiteExponentialRenewalCountEvent_preimage
    (T : ℝ) (n : ℕ) :
    (fun gap : ℕ → ℝ => fun i : Fin (n + 1) => gap i) ⁻¹'
        finiteExponentialRenewalCountEvent T n =
      exponentialRenewalCountEvent T n := by
  ext gap
  simp only [finiteExponentialRenewalCountEvent,
    exponentialRenewalCountEvent, Set.mem_preimage, Set.mem_setOf_eq]
  rw [candidateTime, candidateTime]
  have hsum :
      (∑ i : Fin n, gap i.castSucc) =
        ∑ i ∈ Finset.range n, gap i := by
    simpa using
      (Fin.sum_univ_eq_sum_range gap n)
  rw [hsum]
  simp only [Fin.sum_univ_eq_sum_range]

/-- Every finite prefix of the canonical exponential gap sequence has the
corresponding finite product law. -/
theorem infinitePi_expMeasure_prefix_law
    (rate : ℝ) (hrate : 0 < rate) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure rate)).map
        (fun gap : ℕ → ℝ => fun i : Fin n => gap i) =
      Measure.pi (fun _ : Fin n => expMeasure rate) := by
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure rate)
  letI : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  letI : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hindep :=
    canonicalExponentialClock_prefix_independent rate hrate n
  have hmap := hindep.map_fun_eq_pi_map
    (fun i : Fin n => (measurable_pi_apply (i : ℕ)).aemeasurable)
  have hcoord (i : Fin n) :
      P.map (fun gap : ℕ → ℝ => gap i) = expMeasure rate := by
    simpa [P] using
      (Measure.infinitePi_map_eval
        (fun _ : ℕ => expMeasure rate) (i : ℕ))
  simpa only [P, hcoord] using hmap

/-- The probability of an exact count event can be computed entirely in
its first `n + 1` coordinates. -/
theorem infinitePi_exponentialRenewalCountEvent_eq_finite
    (rate : ℝ) (hrate : 0 < rate) (T : ℝ) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ => expMeasure rate)
        (exponentialRenewalCountEvent T n) =
      Measure.pi (fun _ : Fin (n + 1) => expMeasure rate)
        (finiteExponentialRenewalCountEvent T n) := by
  letI : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure rate)
  let prefixMap : (ℕ → ℝ) → (Fin (n + 1) → ℝ) :=
    fun gap i => gap i
  have hprefix : Measurable prefixMap := by
    apply measurable_pi_lambda
    intro i
    exact measurable_pi_apply (i : ℕ)
  have hevent : MeasurableSet
      (finiteExponentialRenewalCountEvent T n) :=
    measurableSet_finiteExponentialRenewalCountEvent T n
  have hpreimage :
      prefixMap ⁻¹' finiteExponentialRenewalCountEvent T n =
        exponentialRenewalCountEvent T n := by
    simpa [prefixMap] using
      finiteExponentialRenewalCountEvent_preimage T n
  have hmap :
      P.map prefixMap =
        Measure.pi (fun _ : Fin (n + 1) => expMeasure rate) := by
    simpa [P, prefixMap] using
      infinitePi_expMeasure_prefix_law rate hrate (n + 1)
  change P (exponentialRenewalCountEvent T n) = _
  rw [← hpreimage, ← Measure.map_apply hprefix hevent, hmap]

/-- One-step head/tail form of the finite-dimensional count event. -/
def finiteExponentialRenewalCountStepEvent (T : ℝ) (n : ℕ) :
    Set (ℝ × (Fin (n + 1) → ℝ)) :=
  {pair | pair.2 ∈
    finiteExponentialRenewalCountEvent (T - pair.1) n}

theorem measurableSet_finiteExponentialRenewalCountStepEvent
    (T : ℝ) (n : ℕ) :
    MeasurableSet (finiteExponentialRenewalCountStepEvent T n) := by
  unfold finiteExponentialRenewalCountStepEvent
    finiteExponentialRenewalCountEvent
  exact
    (measurableSet_le
      (show Measurable
          (fun pair : ℝ × (Fin (n + 1) → ℝ) =>
            ∑ i : Fin n, pair.2 i.castSucc) by
        fun_prop)
      (measurable_const.sub measurable_fst)).inter
    (measurableSet_lt
      (measurable_const.sub measurable_fst)
      (show Measurable
          (fun pair : ℝ × (Fin (n + 1) → ℝ) =>
            ∑ i : Fin (n + 1), pair.2 i) by
        fun_prop))

/-- Splitting off the first gap converts the `(n + 1)`-arrival event into
the `n`-arrival event for the remaining horizon. -/
theorem piFinSuccAbove_preimage_finiteExponentialRenewalCountStepEvent
    (T : ℝ) (n : ℕ) :
    (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 2) => ℝ) 0) ⁻¹'
        finiteExponentialRenewalCountStepEvent T n =
      finiteExponentialRenewalCountEvent T (n + 1) := by
  ext clock
  simp only [finiteExponentialRenewalCountStepEvent,
    finiteExponentialRenewalCountEvent, Set.mem_preimage, Set.mem_setOf_eq]
  change
    ((∑ i : Fin n, clock i.castSucc.succ) ≤ T - clock 0 ∧
        T - clock 0 < ∑ i : Fin (n + 1), clock i.succ) ↔
      ((∑ i : Fin (n + 1), clock i.castSucc) ≤ T ∧
        T < ∑ i : Fin (n + 2), clock i)
  have hhead :
      (∑ i : Fin (n + 1), clock i.castSucc) =
        clock 0 + ∑ i : Fin n, clock i.succ.castSucc := by
    simpa only [Fin.succ_castSucc] using
      (Fin.sum_univ_succ
        (f := fun i : Fin (n + 1) => clock i.castSucc))
  have htotal :
      (∑ i : Fin (n + 2), clock i) =
        clock 0 + ∑ i : Fin (n + 1), clock i.succ := by
    exact Fin.sum_univ_succ (f := clock)
  have htail :
      (∑ i : Fin n, clock i.castSucc.succ) =
        ∑ i : Fin n, clock i.succ.castSucc := by
    apply Finset.sum_congr rfl
    intro i _
    congr 2
  rw [hhead, htotal, htail]
  constructor <;> intro h
  · constructor <;> linarith [h.1, h.2]
  · constructor <;> linarith [h.1, h.2]

/-- Exact measure recurrence obtained by splitting the first coordinate
from the finite product of exponential gaps. -/
theorem pi_expMeasure_finiteCount_succ
    (rate T : ℝ) (hrate : 0 < rate) (n : ℕ) :
    Measure.pi (fun _ : Fin (n + 2) => expMeasure rate)
        (finiteExponentialRenewalCountEvent T (n + 1)) =
      ((expMeasure rate).prod
        (Measure.pi (fun _ : Fin (n + 1) => expMeasure rate)))
          (finiteExponentialRenewalCountStepEvent T n) := by
  letI : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  let source :=
    Measure.pi (fun _ : Fin (n + 2) => expMeasure rate)
  let e :=
    MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 2) => ℝ) 0
  have hevent :=
    measurableSet_finiteExponentialRenewalCountStepEvent T n
  have hpreserving :
      MeasurePreserving e source
        ((expMeasure rate).prod
          (Measure.pi (fun _ : Fin (n + 1) => expMeasure rate))) := by
    simpa [e, source] using
      (measurePreserving_piFinSuccAbove
        (μ := fun _ : Fin (n + 2) => expMeasure rate)
        (0 : Fin (n + 2)))
  change source (finiteExponentialRenewalCountEvent T (n + 1)) = _
  rw [← piFinSuccAbove_preimage_finiteExponentialRenewalCountStepEvent T n]
  rw [← Measure.map_apply e.measurable hevent, hpreserving.map_eq]

/-- Integral recurrence for finite-dimensional exponential renewal-count
probabilities. -/
theorem pi_expMeasure_finiteCount_succ_eq_lintegral
    (rate T : ℝ) (hrate : 0 < rate) (n : ℕ) :
    Measure.pi (fun _ : Fin (n + 2) => expMeasure rate)
        (finiteExponentialRenewalCountEvent T (n + 1)) =
      ∫⁻ x,
        Measure.pi (fun _ : Fin (n + 1) => expMeasure rate)
          (finiteExponentialRenewalCountEvent (T - x) n)
        ∂expMeasure rate := by
  letI : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  letI : IsProbabilityMeasure
      (Measure.pi (fun _ : Fin (n + 1) => expMeasure rate)) := by
    infer_instance
  rw [pi_expMeasure_finiteCount_succ rate T hrate n]
  rw [Measure.prod_apply
    (measurableSet_finiteExponentialRenewalCountStepEvent T n)]
  apply lintegral_congr
  intro x
  congr 1

/-- The one-dimensional integral that advances the Poisson count formula
from `n` arrivals to `n + 1` arrivals. -/
theorem lintegral_expMeasure_poisson_step
    (rate T : ℝ) (hrate : 0 < rate) (hT : 0 ≤ T) (n : ℕ) :
    (∫⁻ x in Icc 0 T,
      ENNReal.ofReal
        (Real.exp (-(rate * (T - x))) *
          (rate * (T - x)) ^ n / (n.factorial : ℝ))
        ∂expMeasure rate) =
      ENNReal.ofReal
        (Real.exp (-(rate * T)) *
          (rate * T) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  let C : ℝ :=
    Real.exp (-(rate * T)) * rate ^ (n + 1) /
      (n.factorial : ℝ)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  change
    (∫⁻ x in Icc 0 T,
      ENNReal.ofReal
        (Real.exp (-(rate * (T - x))) *
          (rate * (T - x)) ^ n / (n.factorial : ℝ))
        ∂(volume.withDensity (gammaPDF 1 rate))) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume
    (by
      simpa only [gammaPDF] using
        ENNReal.measurable_ofReal.comp
          (measurable_gammaPDFReal 1 rate))
    (by fun_prop) measurableSet_Icc]
  have hpoint : ∀ x ∈ Icc (0 : ℝ) T,
      (gammaPDF 1 rate *
        fun x : ℝ =>
          ENNReal.ofReal
            (Real.exp (-(rate * (T - x))) *
              (rate * (T - x)) ^ n / (n.factorial : ℝ))) x =
        ENNReal.ofReal (C * (T - x) ^ n) := by
    intro x hx
    rw [Pi.mul_apply, gammaPDF_of_nonneg hx.1]
    norm_num [Real.rpow_zero, Real.Gamma_one]
    rw [← ENNReal.ofReal_mul
      (mul_nonneg hrate.le (Real.exp_pos _).le)]
    congr 1
    dsimp [C]
    have hexp :
        Real.exp (-(rate * x)) *
            Real.exp (-(rate * (T - x))) =
          Real.exp (-(rate * T)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [show
      rate * Real.exp (-(rate * x)) *
          (Real.exp (-(rate * (T - x))) *
            (rate * (T - x)) ^ n / (n.factorial : ℝ)) =
        rate *
          (Real.exp (-(rate * x)) *
            Real.exp (-(rate * (T - x)))) *
          (rate * (T - x)) ^ n / (n.factorial : ℝ) by ring,
      hexp, mul_pow, pow_succ]
    ring
  rw [setLIntegral_congr_fun measurableSet_Icc hpoint]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [MeasureTheory.integral_const_mul]
    have hpow :
        (∫ x in Icc (0 : ℝ) T, (T - x) ^ n) =
          T ^ (n + 1) / (n + 1 : ℝ) := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT]
      calc
        (∫ x in (0 : ℝ)..T, (T - x) ^ n) =
            ∫ x in T - T..T - 0, x ^ n := by
              exact intervalIntegral.integral_comp_sub_left
                (fun x : ℝ => x ^ n) T
        _ = T ^ (n + 1) / (n + 1 : ℝ) := by
          rw [sub_self, sub_zero, integral_pow]
          simp
    rw [hpow]
    apply congrArg ENNReal.ofReal
    dsimp [C]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · exact
      ((Continuous.continuousOn
        (by fun_prop :
          Continuous (fun x : ℝ => C * (T - x) ^ n))).integrableOn_Icc)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg hC (pow_nonneg (sub_nonneg.mpr hx.2) n)

/-- Closed Poisson mass associated with an exponential renewal clock.  It
is defined as zero at negative horizons, matching the fact that all
exponential gaps are nonnegative. -/
def exponentialPoissonCountMass (rate T : ℝ) (n : ℕ) : ENNReal :=
  if 0 ≤ T then
    ENNReal.ofReal
      (Real.exp (-(rate * T)) *
        (rate * T) ^ n / (n.factorial : ℝ))
  else 0

/-- Exact Poisson mass formula for every finite exponential-gap prefix. -/
theorem pi_expMeasure_finiteCount_eq_poissonMass
    (rate T : ℝ) (hrate : 0 < rate) (n : ℕ) :
    Measure.pi (fun _ : Fin (n + 1) => expMeasure rate)
        (finiteExponentialRenewalCountEvent T n) =
      exponentialPoissonCountMass rate T n := by
  induction n generalizing T with
  | zero =>
      by_cases hT : 0 ≤ T
      · let P : Measure (Fin 1 → ℝ) :=
          Measure.pi (fun _ : Fin 1 => expMeasure rate)
        letI : IsProbabilityMeasure (expMeasure rate) :=
          isProbabilityMeasure_expMeasure hrate
        have hevent :
            finiteExponentialRenewalCountEvent T 0 =
              (fun clock : Fin 1 → ℝ => clock 0) ⁻¹' Ioi T := by
          ext clock
          simp [finiteExponentialRenewalCountEvent, hT]
        have hmap :
            P.map (fun clock : Fin 1 → ℝ => clock 0) =
              expMeasure rate := by
          simpa [P] using
            (measurePreserving_eval
              (μ := fun _ : Fin 1 => expMeasure rate) 0).map_eq
        change P (finiteExponentialRenewalCountEvent T 0) = _
        rw [hevent]
        rw [show P ((fun clock : Fin 1 → ℝ => clock 0) ⁻¹' Ioi T) =
            (P.map (fun clock : Fin 1 → ℝ => clock 0)) (Ioi T) by
          rw [Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi]]
        rw [hmap,
          Renewal.ExponentialMemoryless.expMeasure_Ioi rate T hrate hT]
        simp [exponentialPoissonCountMass, hT]
      · have hevent :
            finiteExponentialRenewalCountEvent T 0 = ∅ := by
          ext clock
          simp [finiteExponentialRenewalCountEvent,
            show ¬(0 : ℝ) ≤ T from hT]
        rw [hevent]
        simp [exponentialPoissonCountMass, hT]
  | succ n ih =>
      rw [pi_expMeasure_finiteCount_succ_eq_lintegral rate T hrate n]
      simp_rw [ih]
      by_cases hT : 0 ≤ T
      · have hrewrite :
            (∫⁻ x,
                exponentialPoissonCountMass rate (T - x) n
                ∂expMeasure rate) =
              ∫⁻ x in Icc 0 T,
                ENNReal.ofReal
                  (Real.exp (-(rate * (T - x))) *
                    (rate * (T - x)) ^ n /
                      (n.factorial : ℝ))
                ∂expMeasure rate := by
          rw [← lintegral_indicator measurableSet_Icc]
          apply lintegral_congr_ae
          filter_upwards [ae_expMeasure_pos rate hrate] with x hx
          by_cases hxT : x ≤ T
          · simp [exponentialPoissonCountMass, hx.le, hxT,
              sub_nonneg.mpr hxT]
          · have hneg : ¬0 ≤ T - x := by linarith
            simp [exponentialPoissonCountMass, hxT, hneg]
        rw [hrewrite,
          lintegral_expMeasure_poisson_step rate T hrate hT n]
        simp [exponentialPoissonCountMass, hT]
      · have hzero :
            (∫⁻ x,
                exponentialPoissonCountMass rate (T - x) n
                ∂expMeasure rate) = 0 := by
          apply lintegral_eq_zero_of_ae_eq_zero
          filter_upwards [ae_expMeasure_pos rate hrate] with x hx
          have hneg : ¬0 ≤ T - x := by
            have hTneg : T < 0 := lt_of_not_ge hT
            linarith
          simp [exponentialPoissonCountMass, hneg]
        rw [hzero]
        simp [exponentialPoissonCountMass, hT]

/-- Exact Poisson mass formula for the count events of the canonical
infinite iid exponential gap sequence. -/
theorem infinitePi_exponentialRenewalCountEvent_eq_poissonMass
    (rate T : ℝ) (hrate : 0 < rate) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ => expMeasure rate)
        (exponentialRenewalCountEvent T n) =
      exponentialPoissonCountMass rate T n := by
  rw [infinitePi_exponentialRenewalCountEvent_eq_finite rate hrate T n,
    pi_expMeasure_finiteCount_eq_poissonMass rate T hrate n]

/-- At a nonnegative horizon, each exact renewal-count event has the
corresponding singleton mass of the Poisson law with parameter
`rate * T`. -/
theorem infinitePi_exponentialRenewalCountEvent_eq_poissonMeasure_singleton
    (rate T : ℝ) (hrate : 0 < rate) (hT : 0 ≤ T) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ => expMeasure rate)
        (exponentialRenewalCountEvent T n) =
      poissonMeasure ⟨rate * T, mul_nonneg hrate.le hT⟩ ({n} : Set ℕ) := by
  rw [infinitePi_exponentialRenewalCountEvent_eq_poissonMass
    rate T hrate n]
  rw [poissonMeasure_singleton]
  simp only [exponentialPoissonCountMass, if_pos hT]
  change
    ENNReal.ofReal
        (Real.exp (-(rate * T)) *
          (rate * T) ^ n / (n.factorial : ℝ)) =
      ENNReal.ofReal
        (Real.exp (-(rate * T)) *
          (rate * T) ^ n / (n.factorial : ℝ))
  rfl

/-- Real-valued form of the full exponential-renewal Poisson mass
formula. -/
theorem exponentialRenewalCountEvent_real
    (rate T : ℝ) (hrate : 0 < rate) (hT : 0 ≤ T) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure rate)).real
        (exponentialRenewalCountEvent T n) =
      Real.exp (-(rate * T)) *
        (rate * T) ^ n / (n.factorial : ℝ) := by
  rw [measureReal_def,
    infinitePi_exponentialRenewalCountEvent_eq_poissonMass
      rate T hrate n]
  simp only [exponentialPoissonCountMass, if_pos hT]
  rw [ENNReal.toReal_ofReal]
  positivity

theorem measurableSet_exponentialRenewalCountEvent (T : ℝ) (n : ℕ) :
    MeasurableSet (exponentialRenewalCountEvent T n) := by
  exact
    (measurableSet_le
      ((measurable_pi_apply n).comp measurable_candidateTime_path)
      measurable_const).inter
    (measurableSet_lt measurable_const
      ((measurable_pi_apply (n + 1)).comp measurable_candidateTime_path))

/-- Strictly increasing cumulative times make distinct count events
disjoint. -/
theorem exponentialRenewalCountEvent_disjoint
    (gap : ℕ → ℝ) (hstrict : StrictMono (candidateTime gap))
    (T : ℝ) {n m : ℕ} (hnm : n ≠ m) :
    ¬(gap ∈ exponentialRenewalCountEvent T n ∧
      gap ∈ exponentialRenewalCountEvent T m) := by
  intro hboth
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have hstep : n + 1 ≤ m := Nat.succ_le_iff.mpr hlt
    have htime :
        candidateTime gap (n + 1) ≤ candidateTime gap m :=
      hstrict.monotone hstep
    exact (not_lt_of_ge (le_trans htime hboth.2.1)) hboth.1.2
  · have hstep : m + 1 ≤ n := Nat.succ_le_iff.mpr hgt
    have htime :
        candidateTime gap (m + 1) ≤ candidateTime gap n :=
      hstrict.monotone hstep
    exact (not_lt_of_ge (le_trans htime hboth.1.1)) hboth.2.2

/-- A strictly increasing, divergent cumulative clock has a unique event
count at every nonnegative physical time. -/
theorem exists_unique_exponentialRenewalCountEvent_of_strictMono_tendsto
    (gap : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hstrict : StrictMono (candidateTime gap))
    (hdiverge : Tendsto (candidateTime gap) atTop atTop) :
    ∃! n, gap ∈ exponentialRenewalCountEvent T n := by
  have heventually : ∀ᶠ n : ℕ in atTop, T < candidateTime gap n :=
    hdiverge.eventually (Ioi_mem_atTop T)
  have hexists : ∃ n : ℕ, T < candidateTime gap n :=
    heventually.exists
  let N := Nat.find hexists
  have hN : T < candidateTime gap N := Nat.find_spec hexists
  have hNpos : 0 < N := by
    by_contra hnot
    have hzero : N = 0 := Nat.eq_zero_of_not_pos hnot
    rw [hzero] at hN
    simp [candidateTime] at hN
    exact (not_lt_of_ge hT) hN
  have hprev : candidateTime gap (N - 1) ≤ T := by
    apply le_of_not_gt
    intro hbad
    have hminimal : N ≤ N - 1 := Nat.find_min' hexists hbad
    omega
  have hsucc : N - 1 + 1 = N := by omega
  refine ⟨N - 1, ?_, ?_⟩
  · exact ⟨hprev, by rw [hsucc]; exact hN⟩
  · intro m hm
    by_contra hne
    exact exponentialRenewalCountEvent_disjoint gap hstrict T
      (n := N - 1) (m := m) (fun h => hne h.symm)
      ⟨⟨hprev, by rw [hsucc]; exact hN⟩, hm⟩

/-- Local finiteness of every bounded candidate-index set forces the
cumulative clock to diverge. -/
theorem candidateTime_tendsto_atTop_of_localFinite
    (gap : ℕ → ℝ)
    (hfinite : ∀ T : ℝ, (candidateIndicesUpTo gap T).Finite) :
    Tendsto (candidateTime gap) atTop atTop := by
  refine tendsto_atTop.2 fun T => ?_
  have hs := hfinite T
  rw [eventually_atTop]
  by_cases he : hs.toFinset.Nonempty
  · refine ⟨(hs.toFinset.max' he).succ, fun n hn => ?_⟩
    have hnnot : n ∉ candidateIndicesUpTo gap T := by
      intro hmem
      exact Nat.not_succ_le_self _
        (hn.trans (hs.toFinset.le_max' n (hs.mem_toFinset.2 hmem)))
    simp only [candidateIndicesUpTo, Set.mem_setOf_eq, not_le] at hnnot
    exact hnnot.le
  · refine ⟨0, fun n _ => ?_⟩
    have hnnot : n ∉ candidateIndicesUpTo gap T := by
      intro hmem
      exact he ⟨n, hs.mem_toFinset.2 hmem⟩
    simp only [candidateIndicesUpTo, Set.mem_setOf_eq, not_le] at hnnot
    exact hnnot.le

/-- Under the canonical iid exponential gap law, every nonnegative horizon
belongs almost surely to one and only one count event. -/
theorem ae_exists_unique_exponentialRenewalCountEvent
    (rate T : ℝ) (hrate : 0 < rate) (hT : 0 ≤ T) :
    ∀ᵐ gap ∂Measure.infinitePi (fun _ : ℕ => expMeasure rate),
      ∃! n, gap ∈ exponentialRenewalCountEvent T n := by
  filter_upwards [ae_exponential_candidate_clock_regular rate hrate] with
      gap hregular
  exact exists_unique_exponentialRenewalCountEvent_of_strictMono_tendsto
    gap T hT hregular.1
      (candidateTime_tendsto_atTop_of_localFinite gap hregular.2)

/-- The number of arrivals before `T`, defined on every gap sequence by
choosing the least matching renewal-count event and returning zero if no
matching event exists. Canonical exponential clocks almost surely have a
unique matching event, so the fallback branch is null under their law. -/
noncomputable def exponentialRenewalCountAt
    (T : ℝ) (gap : ℕ → ℝ) : ℕ := by
  classical
  exact
    if h : ∃ n, gap ∈ exponentialRenewalCountEvent T n then
      Nat.find h
    else
      0

theorem exponentialRenewalCountAt_eq_zero_iff
    (T : ℝ) (gap : ℕ → ℝ) :
    exponentialRenewalCountAt T gap = 0 ↔
      gap ∈ exponentialRenewalCountEvent T 0 ∨
        ¬ ∃ n, gap ∈ exponentialRenewalCountEvent T n := by
  by_cases h : ∃ n, gap ∈ exponentialRenewalCountEvent T n
  · simp [exponentialRenewalCountAt, h, Nat.find_eq_zero]
  · simp [exponentialRenewalCountAt, h]

theorem exponentialRenewalCountAt_eq_succ_iff
    (T : ℝ) (gap : ℕ → ℝ) (n : ℕ) :
    exponentialRenewalCountAt T gap = n + 1 ↔
      gap ∈ exponentialRenewalCountEvent T (n + 1) ∧
        ∀ m < n + 1,
          gap ∉ exponentialRenewalCountEvent T m := by
  by_cases h : ∃ m, gap ∈ exponentialRenewalCountEvent T m
  · simp [exponentialRenewalCountAt, h, Nat.find_eq_iff]
  · have hn :
        gap ∉ exponentialRenewalCountEvent T (n + 1) := by
      intro hmem
      exact h ⟨n + 1, hmem⟩
    simp [exponentialRenewalCountAt, h, hn]

theorem measurable_exponentialRenewalCountAt (T : ℝ) :
    Measurable (exponentialRenewalCountAt T) := by
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
      have hall :
          MeasurableSet
            (⋃ n : ℕ, exponentialRenewalCountEvent T n) :=
        MeasurableSet.iUnion
          (fun n => measurableSet_exponentialRenewalCountEvent T n)
      have hfiber :
          exponentialRenewalCountAt T ⁻¹' ({0} : Set ℕ) =
            exponentialRenewalCountEvent T 0 ∪
              (⋃ n : ℕ, exponentialRenewalCountEvent T n)ᶜ := by
        ext gap
        simp only [Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion,
          exponentialRenewalCountAt_eq_zero_iff]
      rw [hfiber]
      exact
        (measurableSet_exponentialRenewalCountEvent T 0).union
          hall.compl
  | succ n =>
      have hfiber :
          exponentialRenewalCountAt T ⁻¹' ({n + 1} : Set ℕ) =
            exponentialRenewalCountEvent T (n + 1) ∩
              ⋂ m : Fin (n + 1),
                (exponentialRenewalCountEvent T m)ᶜ := by
        ext gap
        simp only [Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
          exponentialRenewalCountAt_eq_succ_iff]
        constructor
        · rintro ⟨hn, hbefore⟩
          exact ⟨hn, fun m => hbefore m m.isLt⟩
        · rintro ⟨hn, hbefore⟩
          exact ⟨hn, fun m hm => hbefore ⟨m, hm⟩⟩
      rw [hfiber]
      exact
        (measurableSet_exponentialRenewalCountEvent T (n + 1)).inter
          (MeasurableSet.iInter fun m =>
            (measurableSet_exponentialRenewalCountEvent T m).compl)

theorem exponentialRenewalCountAt_eq_of_unique
    (T : ℝ) (gap : ℕ → ℝ) (n : ℕ)
    (hunique :
      ∃! m, gap ∈ exponentialRenewalCountEvent T m) :
    exponentialRenewalCountAt T gap = n ↔
      gap ∈ exponentialRenewalCountEvent T n := by
  classical
  rcases hunique with ⟨m, hm, hm_unique⟩
  have hexists :
      ∃ k, gap ∈ exponentialRenewalCountEvent T k :=
    ⟨m, hm⟩
  have hcount :
      exponentialRenewalCountAt T gap = m := by
    rw [exponentialRenewalCountAt, dif_pos hexists]
    exact hm_unique (Nat.find hexists) (Nat.find_spec hexists)
  constructor
  · intro hn
    have : n = m := by omega
    simpa [this] using hm
  · intro hn
    have : n = m := hm_unique n hn
    simpa [this] using hcount

/-- The complete one-time count law of the canonical iid exponential renewal
clock is Poisson. -/
theorem infinitePi_map_exponentialRenewalCountAt
    (rate T : ℝ) (hrate : 0 < rate) (hT : 0 ≤ T) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure rate)).map
        (exponentialRenewalCountAt T) =
      poissonMeasure ⟨rate * T, mul_nonneg hrate.le hT⟩ := by
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure rate)
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (measurable_exponentialRenewalCountAt T)
    (measurableSet_singleton n)]
  have hunique :
      ∀ᵐ gap ∂P,
        ∃! m, gap ∈ exponentialRenewalCountEvent T m := by
    simpa [P] using
      ae_exists_unique_exponentialRenewalCountEvent rate T hrate hT
  calc
    P (exponentialRenewalCountAt T ⁻¹' {n}) =
        P (exponentialRenewalCountEvent T n) := by
      apply measure_congr
      filter_upwards [hunique] with gap hgap
      exact propext
        (exponentialRenewalCountAt_eq_of_unique T gap n hgap)
    _ = poissonMeasure ⟨rate * T, mul_nonneg hrate.le hT⟩ {n} := by
      simpa [P] using
        infinitePi_exponentialRenewalCountEvent_eq_poissonMeasure_singleton
          rate T hrate hT n

/-- Transfer form of the count theorem: every random gap sequence with the
canonical iid exponential law has a Poisson arrival count at time `T`. -/
theorem hasLaw_exponentialRenewalCountAt_of_gap_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gap : Ω → ℕ → ℝ) (rate T : ℝ)
    (hrate : 0 < rate) (hT : 0 ≤ T)
    (hgap :
      HasLaw gap
        (Measure.infinitePi (fun _ : ℕ => expMeasure rate)) P) :
    HasLaw
      (fun ω => exponentialRenewalCountAt T (gap ω))
      (poissonMeasure ⟨rate * T, mul_nonneg hrate.le hT⟩) P := by
  have hcanonical :
      HasLaw
        (exponentialRenewalCountAt T)
        (poissonMeasure ⟨rate * T, mul_nonneg hrate.le hT⟩)
        (Measure.infinitePi (fun _ : ℕ => expMeasure rate)) := by
    constructor
    · exact (measurable_exponentialRenewalCountAt T).aemeasurable
    · exact infinitePi_map_exponentialRenewalCountAt
        rate T hrate hT
  exact hcanonical.fun_comp hgap

/-- At a nonnegative horizon, zero arrivals means precisely that the first
exponential gap exceeds the horizon. -/
theorem exponentialRenewalCountEvent_zero
    (T : ℝ) (hT : 0 ≤ T) :
    exponentialRenewalCountEvent T 0 =
      (fun gap : ℕ → ℝ => gap 0) ⁻¹' Ioi T := by
  ext gap
  simp [exponentialRenewalCountEvent, candidateTime, hT]

/-- Exact no-arrival probability for the canonical iid exponential renewal
clock.  This is the `n = 0` base case of the Poisson count law. -/
theorem exponentialRenewalCountEvent_zero_real
    (rate T : ℝ) (hrate : 0 < rate) (hT : 0 ≤ T) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure rate)).real
        (exponentialRenewalCountEvent T 0) =
      Real.exp (-(rate * T)) := by
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure rate)
  letI : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  letI : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  rw [exponentialRenewalCountEvent_zero T hT]
  rw [show P.real ((fun gap : ℕ → ℝ => gap 0) ⁻¹' Ioi T) =
      (P.map (fun gap : ℕ → ℝ => gap 0)).real (Ioi T) by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi]]
  rw [show P.map (fun gap : ℕ → ℝ => gap 0) = expMeasure rate by
    simpa [P] using
      (Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure rate) 0)]
  exact ExponentialCompensator.expMeasure_real_Ioi rate T hrate hT

/-- The two-gap event corresponding to exactly one arrival by time `T`. -/
def oneArrivalPairEvent (T : ℝ) : Set (ℝ × ℝ) :=
  {pair | pair.1 ≤ T ∧ T < pair.1 + pair.2}

theorem measurableSet_oneArrivalPairEvent (T : ℝ) :
    MeasurableSet (oneArrivalPairEvent T) :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))

/-- Exact probability of one arrival, expressed on the first two
independent exponential gaps. -/
theorem expMeasure_prod_oneArrivalPairEvent_real
    (rate T : ℝ) (hrate : 0 < rate) (hT : 0 ≤ T) :
    ((expMeasure rate).prod (expMeasure rate)).real
        (oneArrivalPairEvent T) =
      Real.exp (-(rate * T)) * (rate * T) := by
  let μ := expMeasure rate
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hrate
  have hevent := measurableSet_oneArrivalPairEvent T
  have hsection (x : ℝ) :
      Prod.mk x ⁻¹' oneArrivalPairEvent T =
        if x ≤ T then Ioi (T - x) else ∅ := by
    split_ifs with hx
    · ext y
      change (x ≤ T ∧ T < x + y) ↔ T - x < y
      constructor
      · intro h
        linarith
      · intro h
        exact ⟨hx, by linarith⟩
    · ext y
      change (x ≤ T ∧ T < x + y) ↔ False
      simp [hx]
  have hlintegral :
      ∫⁻ x,
          μ (Prod.mk x ⁻¹' oneArrivalPairEvent T) ∂μ =
        ENNReal.ofReal
          (Real.exp (-(rate * T)) * (rate * T)) := by
    calc
      (∫⁻ x, μ (Prod.mk x ⁻¹' oneArrivalPairEvent T) ∂μ) =
          ∫⁻ x in Icc 0 T,
            ENNReal.ofReal
              (Real.exp (-(rate * (T - x)))) ∂μ := by
        rw [← lintegral_indicator measurableSet_Icc]
        apply lintegral_congr_ae
        filter_upwards [ae_expMeasure_pos rate hrate] with x hx
        rw [hsection]
        by_cases hxT : x ≤ T
        · rw [if_pos hxT,
            Renewal.ExponentialMemoryless.expMeasure_Ioi rate (T - x)
              hrate (sub_nonneg.mpr hxT)]
          simp [hx.le, hxT]
        · rw [if_neg hxT]
          simp [hxT]
      _ = ENNReal.ofReal
          (Real.exp (-(rate * T)) * (rate * T)) := by
        change
          (∫⁻ x in Icc 0 T,
            ENNReal.ofReal (Real.exp (-(rate * (T - x))))
              ∂(volume.withDensity (gammaPDF 1 rate))) = _
        rw [setLIntegral_withDensity_eq_setLIntegral_mul volume
          (by
            simpa only [gammaPDF] using
              ENNReal.measurable_ofReal.comp
                (measurable_gammaPDFReal 1 rate))
          (by fun_prop) measurableSet_Icc]
        · have hpoint : ∀ x ∈ Icc (0 : ℝ) T,
              (gammaPDF 1 rate *
                fun x : ℝ =>
                  ENNReal.ofReal
                    (Real.exp (-(rate * (T - x))))) x =
                ENNReal.ofReal
                  (rate * Real.exp (-(rate * T))) := by
            intro x hx
            rw [Pi.mul_apply, gammaPDF_of_nonneg hx.1]
            norm_num [Real.rpow_zero, Real.Gamma_one]
            rw [← ENNReal.ofReal_mul
              (mul_nonneg hrate.le (Real.exp_pos _).le)]
            congr 1
            rw [mul_assoc, ← Real.exp_add]
            congr 1
            ring
          rw [setLIntegral_congr_fun measurableSet_Icc hpoint,
            setLIntegral_const, Real.volume_Icc]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  change ENNReal.toReal
      (((expMeasure rate).prod (expMeasure rate))
        (oneArrivalPairEvent T)) = _
  rw [Measure.prod_apply hevent, hlintegral,
    ENNReal.toReal_ofReal]
  positivity

/-- The first two coordinates of the canonical exponential gap sequence
have the ordinary binary product law. -/
theorem infinitePi_expMeasure_firstTwo_law
    (rate : ℝ) (hrate : 0 < rate) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure rate)).map
        (fun gap : ℕ → ℝ => (gap 0, gap 1)) =
      (expMeasure rate).prod (expMeasure rate) := by
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure rate)
  letI : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  letI : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hcoords :
      iIndepFun (fun i : ℕ => fun gap : ℕ → ℝ => gap i) P := by
    simpa [P] using
      (iIndepFun_infinitePi
        (P := fun _ : ℕ => expMeasure rate)
        (X := fun _ : ℕ => (id : ℝ → ℝ))
        (fun _ => measurable_id))
  have hindep :
      IndepFun (fun gap : ℕ → ℝ => gap 0)
        (fun gap : ℕ → ℝ => gap 1) P :=
    hcoords.indepFun (by norm_num)
  have hpair :=
    hindep.map_prod_eq_prod_map_map
      (measurable_pi_apply 0).aemeasurable
      (measurable_pi_apply 1).aemeasurable
  have hzero :
      P.map (fun gap : ℕ → ℝ => gap 0) = expMeasure rate := by
    simpa [P] using
      (Measure.infinitePi_map_eval
        (fun _ : ℕ => expMeasure rate) 0)
  have hone :
      P.map (fun gap : ℕ → ℝ => gap 1) = expMeasure rate := by
    simpa [P] using
      (Measure.infinitePi_map_eval
        (fun _ : ℕ => expMeasure rate) 1)
  simpa [P, hzero, hone] using hpair

/-- Exact one-arrival probability for the canonical iid exponential
renewal clock, the `n = 1` case of the Poisson count law. -/
theorem exponentialRenewalCountEvent_one_real
    (rate T : ℝ) (hrate : 0 < rate) (hT : 0 ≤ T) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure rate)).real
        (exponentialRenewalCountEvent T 1) =
      Real.exp (-(rate * T)) * (rate * T) := by
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => expMeasure rate)
  let firstTwo := fun gap : ℕ → ℝ => (gap 0, gap 1)
  have hfirstTwo : Measurable firstTwo :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hevent := measurableSet_oneArrivalPairEvent T
  have hpreimage :
      firstTwo ⁻¹' oneArrivalPairEvent T =
        exponentialRenewalCountEvent T 1 := by
    ext gap
    simp [firstTwo, oneArrivalPairEvent, exponentialRenewalCountEvent,
      candidateTime, Finset.sum_range_succ]
  rw [← hpreimage]
  rw [show P.real (firstTwo ⁻¹' oneArrivalPairEvent T) =
      (P.map firstTwo).real (oneArrivalPairEvent T) by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply hfirstTwo hevent]]
  rw [show P.map firstTwo =
      (expMeasure rate).prod (expMeasure rate) by
    simpa [P, firstTwo] using
      infinitePi_expMeasure_firstTwo_law rate hrate]
  exact expMeasure_prod_oneArrivalPairEvent_real rate T hrate hT

end

end Renewal.FinitePDMP
