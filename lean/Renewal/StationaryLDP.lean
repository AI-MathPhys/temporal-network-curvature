import Renewal.CollectivePotential
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Finite maximum-term bounds for stationary large deviations

This module isolates the finite normalization argument used after the uniform
weight--quasipotential approximation.  No asymptotic LDP is assumed.
-/

open Filter Topology
open scoped BigOperators

namespace Renewal.StationaryLDP

/-- Canonical lattice approximation to `x ∈ [0,1]` at positive size `n+1`. -/
noncomputable def latticeIndex (n : ℕ) (x : ℝ) : ℕ :=
  ⌊x * (n + 1 : ℝ)⌋₊

/-- The canonical lattice approximation is a valid state. -/
theorem latticeIndex_le (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    latticeIndex n x ≤ n + 1 := by
  have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  have hxd : x * (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    calc
      x * (n + 1 : ℝ) ≤ 1 * (n + 1 : ℝ) :=
      mul_le_mul_of_nonneg_right hx1 hn
      _ = ((n + 1 : ℕ) : ℝ) := by norm_num
  have hfloor : ((latticeIndex n x : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
    (Nat.floor_le (mul_nonneg hx0 hn)).trans hxd
  exact_mod_cast hfloor

/-- Canonical lattice densities converge to the point they approximate. -/
theorem tendsto_latticeDensity (x : ℝ) (hx0 : 0 ≤ x) :
    Tendsto (fun n : ℕ => (latticeIndex n x : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 x) := by
  have hcast : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa [latticeIndex] using
    (tendsto_nat_floor_mul_div_atTop hx0).comp hcast

/-- Every open neighborhood of a point in `[0,1]` eventually contains its
canonical lattice approximation. -/
theorem eventually_latticeDensity_mem_open
    {O : Set ℝ} (hO : IsOpen O) {x : ℝ} (hxO : x ∈ O) (hx0 : 0 ≤ x) :
    ∀ᶠ n : ℕ in atTop,
      (latticeIndex n x : ℝ) / (n + 1 : ℝ) ∈ O :=
  (tendsto_latticeDensity x hx0).eventually (hO.mem_nhds hxO)

/-- A continuous potential evaluated at canonical lattice approximations
converges to its continuum value. -/
theorem tendsto_potential_latticeDensity
    (potential : ℝ → ℝ) (hcontinuous : Continuous potential)
    (x : ℝ) (hx0 : 0 ≤ x) :
    Tendsto (fun n : ℕ => potential
      ((latticeIndex n x : ℝ) / (n + 1 : ℝ))) atTop (𝓝 (potential x)) :=
  hcontinuous.continuousAt.tendsto.comp (tendsto_latticeDensity x hx0)

/-- The logarithm of a positive finite sum differs from the logarithm of its
largest exponential-scale summand by at most the logarithm of the number of
summands. -/
theorem finite_log_sum_bounds
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (d lower upper : ℝ)
    (hd : 0 < d)
    (hpos : ∀ i ∈ s, 0 < w i)
    (hupper : ∀ i ∈ s, Real.log (w i) / d ≤ upper)
    (hwitness : ∃ i ∈ s, lower ≤ Real.log (w i) / d) :
    lower ≤ Real.log (∑ i ∈ s, w i) / d ∧
      Real.log (∑ i ∈ s, w i) / d ≤
        upper + Real.log (s.card : ℝ) / d := by
  obtain ⟨i, hi, hiLower⟩ := hwitness
  have hsumPos : 0 < ∑ j ∈ s, w j :=
    Finset.sum_pos' (fun j hj => (hpos j hj).le) ⟨i, hi, hpos i hi⟩
  have hiSum : w i ≤ ∑ j ∈ s, w j :=
    Finset.single_le_sum (fun j hj => (hpos j hj).le) hi
  have hlogLower := Real.log_le_log (hpos i hi) hiSum
  have hlower' : lower ≤ Real.log (∑ j ∈ s, w j) / d := by
    exact hiLower.trans
      ((div_le_div_iff_of_pos_right hd).2 hlogLower)
  have htermUpper : ∀ j ∈ s, w j ≤ Real.exp (d * upper) := by
    intro j hj
    have hjlog : Real.log (w j) ≤ d * upper :=
      by simpa [mul_comm] using (div_le_iff₀ hd).1 (hupper j hj)
    calc
      w j = Real.exp (Real.log (w j)) := by
        rw [Real.exp_log (hpos j hj)]
      _ ≤ Real.exp (d * upper) := Real.exp_le_exp.mpr hjlog
  have hsumUpper : ∑ j ∈ s, w j ≤
      (s.card : ℝ) * Real.exp (d * upper) := by
    calc
      ∑ j ∈ s, w j ≤ ∑ _j ∈ s, Real.exp (d * upper) := by
        exact Finset.sum_le_sum htermUpper
      _ = (s.card : ℝ) * Real.exp (d * upper) := by simp
  have hcardPos : 0 < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  have hlogUpper := Real.log_le_log hsumPos hsumUpper
  rw [Real.log_mul hcardPos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlogUpper
  constructor
  · exact hlower'
  · calc
      Real.log (∑ j ∈ s, w j) / d ≤
          (Real.log (s.card : ℝ) + d * upper) / d :=
        (div_le_div_iff_of_pos_right hd).2 hlogUpper
      _ = upper + Real.log (s.card : ℝ) / d := by field_simp; ring

/-- Maximum-term bounds expressed through a potential with a supplied
minimizing state and a uniform logarithmic approximation error. -/
theorem finite_log_sum_potential_bounds
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w potential : ι → ℝ) (d ε : ℝ) (imin : ι)
    (hd : 0 < d) (himin : imin ∈ s)
    (hpos : ∀ i ∈ s, 0 < w i)
    (hmin : ∀ i ∈ s, potential imin ≤ potential i)
    (happrox : ∀ i ∈ s,
      |Real.log (w i) / d + potential i| ≤ ε) :
    -potential imin - ε ≤ Real.log (∑ i ∈ s, w i) / d ∧
      Real.log (∑ i ∈ s, w i) / d ≤
        -potential imin + ε + Real.log (s.card : ℝ) / d := by
  apply finite_log_sum_bounds s w d
    (-potential imin - ε) (-potential imin + ε) hd hpos
  · intro i hi
    have happ := (abs_le.mp (happrox i hi)).2
    linarith [hmin i hi]
  · refine ⟨imin, himin, ?_⟩
    have happ := (abs_le.mp (happrox imin himin)).1
    linarith

/-- Exact finite normalized-event bounds.  The leading exponent is the
event minimum minus the global minimum; the only losses are twice the uniform
weight error and logarithmic cardinality corrections. -/
theorem finite_normalized_event_potential_bounds
    {ι : Type*} [DecidableEq ι]
    (all event : Finset ι) (w potential : ι → ℝ) (d ε : ℝ)
    (globalMin eventMin : ι)
    (hd : 0 < d) (heventSub : event ⊆ all)
    (hglobalMem : globalMin ∈ all) (heventMem : eventMin ∈ event)
    (hpos : ∀ i ∈ all, 0 < w i)
    (hglobalMin : ∀ i ∈ all, potential globalMin ≤ potential i)
    (heventMin : ∀ i ∈ event, potential eventMin ≤ potential i)
    (happrox : ∀ i ∈ all,
      |Real.log (w i) / d + potential i| ≤ ε) :
    -(potential eventMin - potential globalMin) - 2 * ε -
          Real.log (all.card : ℝ) / d ≤
        Real.log ((∑ i ∈ event, w i) / ∑ i ∈ all, w i) / d ∧
      Real.log ((∑ i ∈ event, w i) / ∑ i ∈ all, w i) / d ≤
        -(potential eventMin - potential globalMin) + 2 * ε +
          Real.log (event.card : ℝ) / d := by
  have heventPos : ∀ i ∈ event, 0 < w i := by
    intro i hi
    exact hpos i (heventSub hi)
  have heventApprox : ∀ i ∈ event,
      |Real.log (w i) / d + potential i| ≤ ε := by
    intro i hi
    exact happrox i (heventSub hi)
  have hallBounds := finite_log_sum_potential_bounds all w potential d ε
    globalMin hd hglobalMem hpos hglobalMin happrox
  have heventBounds := finite_log_sum_potential_bounds event w potential d ε
    eventMin hd heventMem heventPos heventMin heventApprox
  have hallSumPos : 0 < ∑ i ∈ all, w i :=
    Finset.sum_pos' (fun i hi => (hpos i hi).le)
      ⟨globalMin, hglobalMem, hpos globalMin hglobalMem⟩
  have heventSumPos : 0 < ∑ i ∈ event, w i :=
    Finset.sum_pos' (fun i hi => (heventPos i hi).le)
      ⟨eventMin, heventMem, heventPos eventMin heventMem⟩
  rw [Real.log_div heventSumPos.ne' hallSumPos.ne', sub_div]
  constructor
  · linarith [heventBounds.1, hallBounds.2]
  · linarith [heventBounds.2, hallBounds.1]

open Renewal.CollectivePotential

/-- Lattice states whose empirical density belongs to a continuum event. -/
noncomputable def latticeEvent (d : ℕ) (A : Set ℝ) : Finset (Fin (d + 1)) :=
  by
    classical
    exact Finset.univ.filter fun k => (k : ℝ) / (d : ℝ) ∈ A

/-- Stationary probability of a continuum density event, expressed directly
through the concrete reversible weights. -/
noncomputable def collectiveEventProbability
    (d : ℕ) (mu r a : ℝ) (m : ℕ) (A : Set ℝ) : ℝ :=
  (∑ k ∈ latticeEvent d A,
      BirthDeathPotential.weight
        (collectiveBirth d mu r a m) (collectiveDeath mu) k) /
    BirthDeathPotential.normalizer
      (collectiveBirth d mu r a m) (collectiveDeath mu) d

/-- Exact finite stationary-event bounds for the collective chain.  The
minimizers are finite lattice witnesses; subsequent topology lemmas compare
them with continuum minima. -/
theorem finite_collective_event_bounds
    (d : ℕ) (hd : 0 < d) (mu r a : ℝ) (m : ℕ) (A : Set ℝ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 ≤ a)
    (globalMin eventMin : Fin (d + 1))
    (heventMem : eventMin ∈ latticeEvent d A)
    (hglobalMin : ∀ k : Fin (d + 1),
      collectiveQuasipotential r a m ((globalMin : ℝ) / (d : ℝ)) ≤
        collectiveQuasipotential r a m ((k : ℝ) / (d : ℝ)))
    (heventMin : ∀ k ∈ latticeEvent d A,
      collectiveQuasipotential r a m ((eventMin : ℝ) / (d : ℝ)) ≤
        collectiveQuasipotential r a m ((k : ℝ) / (d : ℝ))) :
    -(collectiveQuasipotential r a m ((eventMin : ℝ) / (d : ℝ)) -
        collectiveQuasipotential r a m ((globalMin : ℝ) / (d : ℝ))) -
          2 * collectiveApproximationEnvelope d a m -
          Real.log (d + 1 : ℝ) / (d : ℝ) ≤
      Real.log (collectiveEventProbability d mu r a m A) / (d : ℝ) ∧
    Real.log (collectiveEventProbability d mu r a m A) / (d : ℝ) ≤
      -(collectiveQuasipotential r a m ((eventMin : ℝ) / (d : ℝ)) -
        collectiveQuasipotential r a m ((globalMin : ℝ) / (d : ℝ))) +
          2 * collectiveApproximationEnvelope d a m +
          Real.log ((latticeEvent d A).card : ℝ) / (d : ℝ) := by
  let w : Fin (d + 1) → ℝ := fun k =>
    BirthDeathPotential.weight
      (collectiveBirth d mu r a m) (collectiveDeath mu) k
  let V : Fin (d + 1) → ℝ := fun k =>
    collectiveQuasipotential r a m ((k : ℝ) / (d : ℝ))
  have hpos : ∀ k ∈ (Finset.univ : Finset (Fin (d + 1))), 0 < w k := by
    intro k _
    exact collective_weight_pos d mu r a m k hmu hr ha
      (Nat.le_of_lt_succ k.isLt)
  have happrox : ∀ k ∈ (Finset.univ : Finset (Fin (d + 1))),
      |Real.log (w k) / (d : ℝ) + V k| ≤
        collectiveApproximationEnvelope d a m := by
    intro k _
    have h := normalized_log_weight_uniform_bound d hd mu r a m k
      hmu hr ha (Nat.le_of_lt_succ k.isLt)
    rw [scaledCollectivePotential_eq_quasipotential d k hd
      (Nat.le_of_lt_succ k.isLt) r a m] at h
    exact h
  have hbounds := finite_normalized_event_potential_bounds
    (Finset.univ : Finset (Fin (d + 1))) (latticeEvent d A)
    w V (d : ℝ) (collectiveApproximationEnvelope d a m)
    globalMin eventMin (by exact_mod_cast hd)
    (by intro k hk; simp) (Finset.mem_univ _) heventMem hpos
    (by intro k _; exact hglobalMin k) heventMin happrox
  simpa [collectiveEventProbability, w, V, BirthDeathPotential.normalizer]
    using hbounds

/-- Extended normalized logarithm, with the large-deviation convention
`log 0 = -∞`. -/
noncomputable def extendedNormalizedLog (d : ℕ) (p : ℝ) : EReal :=
  ENNReal.log (ENNReal.ofReal p) / (d : EReal)

theorem extendedNormalizedLog_of_pos
    (d : ℕ) {p : ℝ} (hp : 0 < p) :
    extendedNormalizedLog d p = (Real.log p / (d : ℝ) : ℝ) := by
  unfold extendedNormalizedLog
  rw [ENNReal.log_ofReal_of_pos hp]
  norm_cast

theorem extendedNormalizedLog_zero (d : ℕ) (hd : 0 < d) :
    extendedNormalizedLog d 0 = ⊥ := by
  rw [extendedNormalizedLog, ENNReal.ofReal_zero, ENNReal.log_zero]
  exact EReal.bot_div_of_pos_ne_top (by exact_mod_cast hd)
    (EReal.coe_ne_top _)

/-- The cardinality correction in the finite maximum-term estimate is
subexponential. -/
theorem tendsto_log_lattice_card_div :
    Tendsto (fun n : ℕ => Real.log (n + 2 : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have htwo : Tendsto (fun n : ℕ => (2 * (n + 1) : ℝ)) atTop atTop :=
    hcast.const_mul_atTop (by norm_num)
  have hupper : Tendsto
      (fun n : ℕ => Real.log (2 * (n + 1) : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.comp_tendsto htwo).tendsto_div_nhds_zero
    convert h.const_mul 2 using 1
    · funext n
      simp only [Function.comp_apply, id_eq]
      field_simp
    · ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro n
    exact div_nonneg (Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ n + 2 by omega))) (by positivity)
  · intro n
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).2
    apply Real.log_le_log (by positivity)
    linarith

/-- The total finite-size loss in the normalized event bounds vanishes. -/
theorem tendsto_collective_stationary_error (a : ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ =>
      2 * collectiveApproximationEnvelope (n + 1) a m +
        Real.log (n + 2 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
  simpa using
    (tendsto_collectiveApproximationEnvelope a m).const_mul 2 |>.add
      tendsto_log_lattice_card_div

/-- Total finite-size loss at a fixed positive system size. -/
noncomputable def collectiveStationaryError
    (d : ℕ) (a : ℝ) (m : ℕ) : ℝ :=
  2 * collectiveApproximationEnvelope d a m +
    Real.log (d + 1 : ℝ) / (d : ℝ)

theorem tendsto_collectiveStationaryError (a : ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ => collectiveStationaryError (n + 1) a m)
      atTop (𝓝 0) := by
  convert tendsto_collective_stationary_error a m using 1
  funext n
  simp only [collectiveStationaryError, Nat.cast_add, Nat.cast_one]
  congr 2
  ring

/-- Every lattice density belongs to `[0,1]`. -/
theorem lattice_density_mem_Icc (d : ℕ) (hd : 0 < d) (k : Fin (d + 1)) :
    (k : ℝ) / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · exact (div_le_one (by exact_mod_cast hd)).2
      (by exact_mod_cast Nat.le_of_lt_succ k.isLt)

/-- Finite closed-set upper comparison, including the case where the event
contains no lattice state. -/
theorem finite_collective_closed_upper
    (d : ℕ) (hd : 0 < d) (mu r a : ℝ) (m : ℕ) (C : Set ℝ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 ≤ a)
    (cmin : ℝ)
    (hCmin : IsMinOn (collectiveQuasipotential r a m)
      (C ∩ Set.Icc (0 : ℝ) 1) cmin)
    (globalWitness : Fin (d + 1)) :
    extendedNormalizedLog d (collectiveEventProbability d mu r a m C) ≤
      (-(collectiveQuasipotential r a m cmin -
          collectiveQuasipotential r a m
            ((globalWitness : ℝ) / (d : ℝ))) +
        collectiveStationaryError d a m : ℝ) := by
  classical
  by_cases hevent : (latticeEvent d C).Nonempty
  · obtain ⟨globalMin, _, hglobalMin⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Fin (d + 1)))
      (fun k => collectiveQuasipotential r a m ((k : ℝ) / (d : ℝ)))
      ⟨0, Finset.mem_univ _⟩
    obtain ⟨eventMin, heventMem, heventMin⟩ := Finset.exists_min_image
      (latticeEvent d C)
      (fun k => collectiveQuasipotential r a m ((k : ℝ) / (d : ℝ))) hevent
    have hfinite := finite_collective_event_bounds d hd mu r a m C
      hmu hr ha globalMin eventMin heventMem
      (by intro k; exact hglobalMin k (Finset.mem_univ _)) heventMin
    have heventDensity : (eventMin : ℝ) / (d : ℝ) ∈ C := by
      exact (Finset.mem_filter.mp heventMem).2
    have heventIcc := lattice_density_mem_Icc d hd eventMin
    have hcLower : collectiveQuasipotential r a m cmin ≤
        collectiveQuasipotential r a m ((eventMin : ℝ) / (d : ℝ)) :=
      hCmin ⟨heventDensity, heventIcc⟩
    have hgUpper : collectiveQuasipotential r a m
        ((globalMin : ℝ) / (d : ℝ)) ≤
        collectiveQuasipotential r a m
          ((globalWitness : ℝ) / (d : ℝ)) :=
      hglobalMin globalWitness (Finset.mem_univ _)
    have hcard : (latticeEvent d C).card ≤ d + 1 := by
      calc
        (latticeEvent d C).card ≤ (Finset.univ : Finset (Fin (d + 1))).card :=
          Finset.card_le_card (by intro k hk; simp)
        _ = d + 1 := by simp
    have hcardPos : 0 < ((latticeEvent d C).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hevent
    have hlogCard : Real.log ((latticeEvent d C).card : ℝ) / (d : ℝ) ≤
        Real.log (d + 1 : ℝ) / (d : ℝ) := by
      apply (div_le_div_iff_of_pos_right (by exact_mod_cast hd)).2
      apply Real.log_le_log hcardPos
      exact_mod_cast hcard
    have hallSumPos : 0 < BirthDeathPotential.normalizer
        (collectiveBirth d mu r a m) (collectiveDeath mu) d := by
      unfold BirthDeathPotential.normalizer
      apply Finset.sum_pos' (fun (k : Fin (d + 1)) _ =>
        (collective_weight_pos d mu r a m k hmu hr ha
          (Nat.le_of_lt_succ k.isLt)).le)
      exact ⟨0, Finset.mem_univ _, by simp [BirthDeathPotential.weight]⟩
    have heventSumPos : 0 < ∑ k ∈ latticeEvent d C,
        BirthDeathPotential.weight
          (collectiveBirth d mu r a m) (collectiveDeath mu) k := by
      apply Finset.sum_pos' (fun (k : Fin (d + 1)) hk =>
        (collective_weight_pos d mu r a m k hmu hr ha
          (Nat.le_of_lt_succ k.isLt)).le)
      obtain ⟨k, hk⟩ := hevent
      exact ⟨k, hk, collective_weight_pos d mu r a m k hmu hr ha
        (Nat.le_of_lt_succ k.isLt)⟩
    have hprobPos : 0 < collectiveEventProbability d mu r a m C := by
      exact div_pos heventSumPos hallSumPos
    rw [extendedNormalizedLog_of_pos d hprobPos]
    norm_cast
    unfold collectiveStationaryError
    linarith [hfinite.2]
  · have heventEmpty : latticeEvent d C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hevent
    have hprobZero : collectiveEventProbability d mu r a m C = 0 := by
      simp [collectiveEventProbability, heventEmpty]
    rw [hprobZero, extendedNormalizedLog_zero d hd]
    exact bot_le

/-- Finite open-set lower comparison from any lattice witness in the event. -/
theorem finite_collective_open_lower
    (d : ℕ) (hd : 0 < d) (mu r a : ℝ) (m : ℕ) (O : Set ℝ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 ≤ a)
    (xmin : ℝ)
    (hglobalMin : IsMinOn (collectiveQuasipotential r a m)
      (Set.Icc (0 : ℝ) 1) xmin)
    (witness : Fin (d + 1)) (hwitness : witness ∈ latticeEvent d O) :
    (-(collectiveQuasipotential r a m
          ((witness : ℝ) / (d : ℝ)) -
        collectiveQuasipotential r a m xmin) -
      collectiveStationaryError d a m : ℝ) ≤
        extendedNormalizedLog d (collectiveEventProbability d mu r a m O) := by
  classical
  obtain ⟨globalMin, _, hglobalFinite⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin (d + 1)))
    (fun k => collectiveQuasipotential r a m ((k : ℝ) / (d : ℝ)))
    ⟨0, Finset.mem_univ _⟩
  obtain ⟨eventMin, heventMem, heventFinite⟩ := Finset.exists_min_image
    (latticeEvent d O)
    (fun k => collectiveQuasipotential r a m ((k : ℝ) / (d : ℝ)))
    ⟨witness, hwitness⟩
  have hfinite := finite_collective_event_bounds d hd mu r a m O
    hmu hr ha globalMin eventMin heventMem
    (by intro k; exact hglobalFinite k (Finset.mem_univ _)) heventFinite
  have heUpper : collectiveQuasipotential r a m
      ((eventMin : ℝ) / (d : ℝ)) ≤
      collectiveQuasipotential r a m ((witness : ℝ) / (d : ℝ)) :=
    heventFinite witness hwitness
  have hgLower : collectiveQuasipotential r a m xmin ≤
      collectiveQuasipotential r a m ((globalMin : ℝ) / (d : ℝ)) :=
    hglobalMin (lattice_density_mem_Icc d hd globalMin)
  have hallSumPos : 0 < BirthDeathPotential.normalizer
      (collectiveBirth d mu r a m) (collectiveDeath mu) d := by
    unfold BirthDeathPotential.normalizer
    apply Finset.sum_pos' (fun (k : Fin (d + 1)) _ =>
      (collective_weight_pos d mu r a m k hmu hr ha
        (Nat.le_of_lt_succ k.isLt)).le)
    exact ⟨0, Finset.mem_univ _, by simp [BirthDeathPotential.weight]⟩
  have heventSumPos : 0 < ∑ k ∈ latticeEvent d O,
      BirthDeathPotential.weight
        (collectiveBirth d mu r a m) (collectiveDeath mu) k := by
    apply Finset.sum_pos' (fun (k : Fin (d + 1)) hk =>
      (collective_weight_pos d mu r a m k hmu hr ha
        (Nat.le_of_lt_succ k.isLt)).le)
    exact ⟨witness, hwitness, collective_weight_pos d mu r a m witness
      hmu hr ha (Nat.le_of_lt_succ witness.isLt)⟩
  have hprobPos : 0 < collectiveEventProbability d mu r a m O :=
    div_pos heventSumPos hallSumPos
  rw [extendedNormalizedLog_of_pos d hprobPos]
  norm_cast
  unfold collectiveStationaryError
  have hlogCardNonneg : 0 ≤ Real.log ((latticeEvent d O).card : ℝ) / (d : ℝ) := by
    apply div_nonneg
    · apply Real.log_nonneg
      exact_mod_cast Finset.one_le_card.mpr ⟨witness, hwitness⟩
    · exact_mod_cast hd.le
  linarith [hfinite.1]

/-- Stationary large-deviation principle for the concrete collective
birth--death chain.  The conclusions are the epsilon/eventual forms of the
closed-set limsup and open-set liminf inequalities.  `extendedNormalizedLog`
uses `log 0 = -∞`, so arbitrary closed events, including empty lattice
sections, are covered. -/
theorem collective_stationary_large_deviation_principle
    (mu r a : ℝ) (m : ℕ)
    (hmu : mu ≠ 0) (hr : 0 < r) (ha : 0 < a) :
    ∃ xmin ∈ Set.Icc (0 : ℝ) 1,
      IsMinOn (collectiveQuasipotential r a m) (Set.Icc (0 : ℝ) 1) xmin ∧
      (∀ C : Set ℝ, IsClosed C →
        (C ∩ Set.Icc (0 : ℝ) 1 = ∅ ∧
            ∀ n : ℕ, extendedNormalizedLog (n + 1)
              (collectiveEventProbability (n + 1) mu r a m C) = ⊥) ∨
        ∃ cmin ∈ C ∩ Set.Icc (0 : ℝ) 1,
          IsMinOn (collectiveQuasipotential r a m)
            (C ∩ Set.Icc (0 : ℝ) 1) cmin ∧
          ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
            extendedNormalizedLog (n + 1)
                (collectiveEventProbability (n + 1) mu r a m C) ≤
              (-(collectiveQuasipotential r a m cmin -
                  collectiveQuasipotential r a m xmin) + ε : ℝ)) ∧
      (∀ O : Set ℝ, IsOpen O → ∀ x ∈ O ∩ Set.Icc (0 : ℝ) 1,
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
          (-(collectiveQuasipotential r a m x -
              collectiveQuasipotential r a m xmin) - ε : ℝ) ≤
            extendedNormalizedLog (n + 1)
              (collectiveEventProbability (n + 1) mu r a m O)) := by
  classical
  let V : ℝ → ℝ := collectiveQuasipotential r a m
  have hV : Continuous V := continuous_collectiveQuasipotential r a m ha.ne'
  obtain ⟨xmin, hxmin, hxminMin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hV.continuousOn
  refine ⟨xmin, hxmin, hxminMin, ?_, ?_⟩
  · intro C hC
    rcases eq_or_ne (C ∩ Set.Icc (0 : ℝ) 1) ∅ with hempty | hnonempty
    · left
      refine ⟨hempty, fun n => ?_⟩
      have hlattice : latticeEvent (n + 1) C = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨k, hk⟩
        have hkC : (k : ℝ) / (n + 1 : ℝ) ∈ C :=
          by simpa [Nat.cast_add, Nat.cast_one] using
            (Finset.mem_filter.mp hk).2
        have hkIcc : (k : ℝ) / (n + 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using
            lattice_density_mem_Icc (n + 1) (by omega) k
        have : (k : ℝ) / (n + 1 : ℝ) ∈ C ∩ Set.Icc (0 : ℝ) 1 :=
          ⟨hkC, hkIcc⟩
        rw [hempty] at this
        exact this
      have hprob : collectiveEventProbability (n + 1) mu r a m C = 0 := by
        simp [collectiveEventProbability, hlattice]
      rw [hprob, extendedNormalizedLog_zero (n + 1) (by omega)]
    · right
      have hsetNonempty : (C ∩ Set.Icc (0 : ℝ) 1).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hnonempty
      have hcompact : IsCompact (C ∩ Set.Icc (0 : ℝ) 1) :=
        isCompact_Icc.inter_left hC
      obtain ⟨cmin, hcmin, hcminMin⟩ := hcompact.exists_isMinOn
        hsetNonempty hV.continuousOn
      refine ⟨cmin, hcmin, hcminMin, ?_⟩
      intro ε hε
      have hfloorV := tendsto_potential_latticeDensity V hV xmin hxmin.1
      have herr := tendsto_collectiveStationaryError a m
      have hupperTendsto : Tendsto (fun n : ℕ =>
          -(V cmin - V ((latticeIndex n xmin : ℝ) / (n + 1 : ℝ))) +
            collectiveStationaryError (n + 1) a m)
          atTop (𝓝 (-(V cmin - V xmin))) := by
        convert (tendsto_const_nhds.sub hfloorV).neg.add herr using 1
        · ring_nf
      have heventually := hupperTendsto.eventually
        (Iio_mem_nhds (lt_add_of_pos_right _ hε))
      filter_upwards [heventually] with n hn
      let witness : Fin (n + 2) :=
        ⟨latticeIndex n xmin,
          Nat.lt_succ_iff.mpr (latticeIndex_le n hxmin.1 hxmin.2)⟩
      have hfinite := finite_collective_closed_upper (n + 1) (by omega)
        mu r a m C hmu hr ha.le cmin hcminMin witness
      have hfinite' : extendedNormalizedLog (n + 1)
          (collectiveEventProbability (n + 1) mu r a m C) ≤
          (-(V cmin - V ((latticeIndex n xmin : ℝ) / (n + 1 : ℝ))) +
            collectiveStationaryError (n + 1) a m : ℝ) := by
        simpa [V, witness, Nat.cast_add, Nat.cast_one] using hfinite
      exact hfinite'.trans (EReal.coe_le_coe_iff.mpr hn.le)
  · intro O hO x hxO ε hε
    have hxmemO : x ∈ O := hxO.1
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := hxO.2
    have hmem := eventually_latticeDensity_mem_open hO hxmemO hxIcc.1
    have hfloorV := tendsto_potential_latticeDensity V hV x hxIcc.1
    have herr := tendsto_collectiveStationaryError a m
    have hlowerTendsto : Tendsto (fun n : ℕ =>
        -(V ((latticeIndex n x : ℝ) / (n + 1 : ℝ)) - V xmin) -
          collectiveStationaryError (n + 1) a m)
        atTop (𝓝 (-(V x - V xmin))) := by
      convert (hfloorV.sub tendsto_const_nhds).neg.sub herr using 1
      · ring_nf
    have heventually := hlowerTendsto.eventually
      (Ioi_mem_nhds (sub_lt_self _ hε))
    filter_upwards [hmem, heventually] with n hnMem hn
    let witness : Fin (n + 2) :=
      ⟨latticeIndex n x,
        Nat.lt_succ_iff.mpr (latticeIndex_le n hxIcc.1 hxIcc.2)⟩
    have hwitness : witness ∈ latticeEvent (n + 1) O := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [witness, Nat.cast_add, Nat.cast_one] using hnMem
    have hfinite := finite_collective_open_lower (n + 1) (by omega)
      mu r a m O hmu hr ha.le xmin hxminMin witness hwitness
    have hfinite' :
        (-(V ((latticeIndex n x : ℝ) / (n + 1 : ℝ)) - V xmin) -
          collectiveStationaryError (n + 1) a m : ℝ) ≤
          extendedNormalizedLog (n + 1)
            (collectiveEventProbability (n + 1) mu r a m O) := by
      simpa [V, witness, Nat.cast_add, Nat.cast_one] using hfinite
    exact (EReal.coe_le_coe_iff.mpr hn.le).trans hfinite'

end Renewal.StationaryLDP
