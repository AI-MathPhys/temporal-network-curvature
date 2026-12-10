import Renewal.ExponentialCompensator
import Renewal.FinitePDMP
import Mathlib.Probability.ConditionalProbability

/-!
# Memorylessness of the exponential clocks

The candidate-clock construction uses independent exponential gaps.  The
results below isolate the exact residual-clock calculation needed when a
physical observation time falls strictly between two candidate events.
-/

open MeasureTheory ProbabilityTheory Set

namespace Renewal.ExponentialMemoryless

noncomputable section

/-- Exponential upper tails factor over sums of nonnegative times. -/
theorem expMeasure_real_Ioi_add
    (rate s t : ℝ) (hrate : 0 < rate) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure rate).real (Set.Ioi (s + t)) =
      (expMeasure rate).real (Set.Ioi s) *
        (expMeasure rate).real (Set.Ioi t) := by
  rw [Renewal.ExponentialCompensator.expMeasure_real_Ioi rate (s + t)
      hrate (add_nonneg hs ht),
    Renewal.ExponentialCompensator.expMeasure_real_Ioi rate s hrate hs,
    Renewal.ExponentialCompensator.expMeasure_real_Ioi rate t hrate ht]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Exact `ENNReal`-valued upper tail of an exponential clock. -/
theorem expMeasure_Ioi
    (rate s : ℝ) (hrate : 0 < rate) (hs : 0 ≤ s) :
    expMeasure rate (Set.Ioi s) =
      ENNReal.ofReal (Real.exp (-(rate * s))) := by
  letI : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  have htailReal := Renewal.ExponentialCompensator.expMeasure_real_Ioi
    rate s hrate hs
  rw [measureReal_def] at htailReal
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    ENNReal.ofReal_ne_top |>.1
  rw [htailReal, ENNReal.toReal_ofReal]
  positivity

/-- Conditional upper-tail form of exponential memorylessness. -/
theorem expMeasure_conditional_residual_tail
    (rate s t : ℝ) (hrate : 0 < rate) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure rate).real (Set.Ioi (s + t)) /
        (expMeasure rate).real (Set.Ioi s) =
      (expMeasure rate).real (Set.Ioi t) := by
  rw [expMeasure_real_Ioi_add rate s t hrate hs ht]
  have htail : (expMeasure rate).real (Set.Ioi s) ≠ 0 := by
    rw [Renewal.ExponentialCompensator.expMeasure_real_Ioi rate s hrate hs]
    exact ne_of_gt (Real.exp_pos _)
  exact mul_div_cancel_left₀ _ htail

/-- The event that a clock has survived to `s` and has residual lifetime
larger than `t` is exactly the tail event above `s + t`. -/
theorem survived_and_residual_gt
    (s t clock : ℝ) (ht : 0 ≤ t) :
    (s < clock ∧ t < clock - s) ↔ s + t < clock := by
  constructor <;> intro h
  · linarith [h.2]
  · exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right ht) h,
      by linarith⟩

/-- Exact conditional law of the residual lifetime of a rate-`rate`
exponential clock, expressed without introducing a separate conditional
probability object. -/
theorem expMeasure_memoryless
    (rate s t : ℝ) (hrate : 0 < rate) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure rate).real
        {clock : ℝ | s < clock ∧ t < clock - s} /
        (expMeasure rate).real (Set.Ioi s) =
      (expMeasure rate).real (Set.Ioi t) := by
  have hset : {clock : ℝ | s < clock ∧ t < clock - s} =
      Set.Ioi (s + t) := by
    ext clock
    exact survived_and_residual_gt s t clock ht
  rw [hset]
  exact expMeasure_conditional_residual_tail rate s t hrate hs ht

/-- Measure-valued memorylessness: conditioning an exponential clock to have
survived to `s` and translating its residual lifetime back to zero recovers
the original exponential probability measure. -/
theorem expMeasure_cond_map_sub_eq
    (rate s : ℝ) (hrate : 0 < rate) (hs : 0 ≤ s) :
    (ProbabilityTheory.cond (expMeasure rate) (Set.Ioi s)).map
        (fun clock => clock - s) =
      expMeasure rate := by
  let mu := expMeasure rate
  have htailPos : mu (Set.Ioi s) ≠ 0 := by
    rw [show mu (Set.Ioi s) = ENNReal.ofReal (Real.exp (-(rate * s))) by
      exact expMeasure_Ioi rate s hrate hs]
    positivity
  letI : IsProbabilityMeasure mu := isProbabilityMeasure_expMeasure hrate
  letI : IsProbabilityMeasure
      (ProbabilityTheory.cond mu (Set.Ioi s)) :=
    ProbabilityTheory.cond_isProbabilityMeasure htailPos
  let nu := (ProbabilityTheory.cond mu (Set.Ioi s)).map
    (fun clock => clock - s)
  letI : IsProbabilityMeasure nu := Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_Iic
  intro x
  have htail : nu (Set.Ioi x) = mu (Set.Ioi x) := by
    rw [show nu (Set.Ioi x) =
        ProbabilityTheory.cond mu (Set.Ioi s)
          ((fun clock : ℝ => clock - s) ⁻¹' Set.Ioi x) by
      exact Measure.map_apply (by fun_prop) measurableSet_Ioi]
    rw [ProbabilityTheory.cond_apply' (measurableSet_Ioi.preimage (by fun_prop))]
    by_cases hx : 0 ≤ x
    · have hinter : Set.Ioi s ∩
          ((fun clock : ℝ => clock - s) ⁻¹' Set.Ioi x) =
          Set.Ioi (s + x) := by
        ext clock
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage]
        constructor
        · intro h
          linarith [h.2]
        · intro h
          exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right hx) h, by linarith⟩
      rw [hinter, expMeasure_Ioi rate s hrate hs,
        expMeasure_Ioi rate (s + x) hrate (add_nonneg hs hx),
        expMeasure_Ioi rate x hrate hx]
      have hfac :
          ENNReal.ofReal (Real.exp (-(rate * (s + x)))) =
            ENNReal.ofReal (Real.exp (-(rate * s))) *
              ENNReal.ofReal (Real.exp (-(rate * x))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hfac]
      exact ENNReal.inv_mul_cancel_left
        (by positivity) ENNReal.ofReal_ne_top
    · have hxneg : x < 0 := lt_of_not_ge hx
      have hinter : Set.Ioi s ∩
          ((fun clock : ℝ => clock - s) ⁻¹' Set.Ioi x) =
          Set.Ioi s := by
        ext clock
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage]
        constructor
        · exact fun h => h.1
        · intro h
          exact ⟨h, by linarith⟩
      rw [hinter]
      have hcondSelf := ProbabilityTheory.cond_apply_self htailPos
        (measure_ne_top mu (Set.Ioi s))
      change (mu (Set.Ioi s))⁻¹ * mu (Set.Ioi s) = mu (Set.Ioi x)
      rw [ENNReal.inv_mul_cancel htailPos (measure_ne_top mu (Set.Ioi s))]
      have hxic : mu (Set.Iic x) = 0 := by
        have hsubset : Set.Iic x ⊆ Set.Iic (0 : ℝ) :=
          Set.Iic_subset_Iic.mpr hxneg.le
        exact measure_mono_null hsubset (FinitePDMP.expMeasure_Iic_zero rate hrate)
      rw [← Set.compl_Iic,
        measure_compl measurableSet_Iic (measure_ne_top mu (Set.Iic x)), hxic]
      simp
  calc
    nu (Set.Iic x) = nu ((Set.Ioi x)ᶜ) := by rw [Set.compl_Ioi]
    _ = 1 - nu (Set.Ioi x) := by
      rw [measure_compl measurableSet_Ioi (measure_ne_top nu (Set.Ioi x))]
      simp
    _ = 1 - mu (Set.Ioi x) := by rw [htail]
    _ = mu ((Set.Ioi x)ᶜ) := by
      rw [measure_compl measurableSet_Ioi (measure_ne_top mu (Set.Ioi x))]
      simp
    _ = mu (Set.Iic x) := by rw [Set.compl_Ioi]

end

end Renewal.ExponentialMemoryless
