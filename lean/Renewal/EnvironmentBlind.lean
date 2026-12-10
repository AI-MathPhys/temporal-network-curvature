import Mathlib

/-!
# Environment-blind renewal clocks

If every focal interval is obtained by applying the same deterministic clock
inverse to an independent exponential threshold, the intervals are iid, have
the integrated-intensity survival law, and have zero lag covariance.
-/

open MeasureTheory Filter Set
open ProbabilityTheory

namespace Renewal.EnvironmentBlind

noncomputable section

noncomputable def cumulativeIntensity (intensity : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, intensity s

def waitingTime (clockInverse : ℝ → ℝ)
    (threshold : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  clockInverse ∘ threshold n

theorem waitingTime_iIndepFun
    [MeasurableSpace Ω] (P : Measure Ω)
    (clockInverse : ℝ → ℝ) (threshold : ℕ → Ω → ℝ)
    (hclock : Measurable clockInverse) (hindep : iIndepFun threshold P) :
    iIndepFun (waitingTime clockInverse threshold) P := by
  simpa [waitingTime] using
    hindep.comp (fun _ ↦ clockInverse) (fun _ ↦ hclock)

theorem waitingTime_identicallyDistributed
    [MeasurableSpace Ω] (P : Measure Ω)
    (clockInverse : ℝ → ℝ) (threshold : ℕ → Ω → ℝ)
    (hclock : Measurable clockInverse) (hthreshold : ∀ n, Measurable (threshold n))
    (hidentical : ∀ n, P.map (threshold n) = P.map (threshold 0)) :
    ∀ n, P.map (waitingTime clockInverse threshold n) =
      P.map (waitingTime clockInverse threshold 0) := by
  intro n
  rw [waitingTime, ← Measure.map_map hclock (hthreshold n), hidentical n,
    Measure.map_map hclock (hthreshold 0)]
  rfl

/-- Exact integrated-intensity survival law.  `hinverse` is the deterministic
clock inversion property: the waiting time exceeds `t` exactly when its
threshold exceeds the cumulative intensity at `t`. -/
theorem waitingTime_survival
    [MeasurableSpace Ω] (P : Measure Ω)
    (intensity clockInverse : ℝ → ℝ) (threshold : ℕ → Ω → ℝ)
    (hintensity : ∀ s, 0 ≤ intensity s)
    (hinverse : ∀ e t, 0 ≤ t →
      (t < clockInverse e ↔ cumulativeIntensity intensity t < e))
    (hexponential : ∀ n u, 0 ≤ u →
      P { ω | u < threshold n ω } = ENNReal.ofReal (Real.exp (-u))) :
    ∀ n t, 0 ≤ t →
      P { ω | t < waitingTime clockInverse threshold n ω } =
        ENNReal.ofReal
          (Real.exp (-cumulativeIntensity intensity t)) := by
  intro n t ht
  have hcum : 0 ≤ cumulativeIntensity intensity t := by
    unfold cumulativeIntensity
    exact intervalIntegral.integral_nonneg ht (fun s _ ↦ hintensity s)
  have hset : { ω | t < waitingTime clockInverse threshold n ω } =
      { ω | cumulativeIntensity intensity t < threshold n ω } := by
    ext ω
    exact hinverse (threshold n ω) t ht
  rw [hset, hexponential n _ hcum]

theorem waitingTime_covariance_eq_zero
    [MeasurableSpace Ω] (P : Measure Ω)
    (clockInverse : ℝ → ℝ) (threshold : ℕ → Ω → ℝ)
    (hclock : Measurable clockInverse) (hindep : iIndepFun threshold P)
    (hmem : ∀ n, MemLp (waitingTime clockInverse threshold n) 2 P) :
    ∀ n ℓ, 1 ≤ ℓ →
      covariance (waitingTime clockInverse threshold n)
        (waitingTime clockInverse threshold (n + ℓ)) P = 0 := by
  have hwait := waitingTime_iIndepFun P clockInverse threshold hclock hindep
  intro n ℓ hℓ
  have hne : n ≠ n + ℓ := by omega
  exact (hwait.indepFun hne).covariance_eq_zero (hmem n) (hmem (n + ℓ))

/-- Kernel-checked environment-blind renewal conclusion: iid intervals,
integrated-intensity survival, and zero covariance at every positive lag. -/
theorem environmentBlind_exact_renewal
    [MeasurableSpace Ω] (P : Measure Ω)
    (intensity clockInverse : ℝ → ℝ) (threshold : ℕ → Ω → ℝ)
    (hintensity : ∀ s, 0 ≤ intensity s)
    (hclock : Measurable clockInverse) (hthreshold : ∀ n, Measurable (threshold n))
    (hinverse : ∀ e t, 0 ≤ t →
      (t < clockInverse e ↔ cumulativeIntensity intensity t < e))
    (hindep : iIndepFun threshold P)
    (hidentical : ∀ n, P.map (threshold n) = P.map (threshold 0))
    (hexponential : ∀ n u, 0 ≤ u →
      P { ω | u < threshold n ω } = ENNReal.ofReal (Real.exp (-u)))
    (hmem : ∀ n, MemLp (waitingTime clockInverse threshold n) 2 P) :
    iIndepFun (waitingTime clockInverse threshold) P ∧
      (∀ n, P.map (waitingTime clockInverse threshold n) =
        P.map (waitingTime clockInverse threshold 0)) ∧
      (∀ n t, 0 ≤ t →
        P { ω | t < waitingTime clockInverse threshold n ω } =
          ENNReal.ofReal (Real.exp (-cumulativeIntensity intensity t))) ∧
      (∀ n ℓ, 1 ≤ ℓ →
        covariance (waitingTime clockInverse threshold n)
          (waitingTime clockInverse threshold (n + ℓ)) P = 0) := by
  exact ⟨waitingTime_iIndepFun P clockInverse threshold hclock hindep,
    waitingTime_identicallyDistributed P clockInverse threshold hclock
      hthreshold hidentical,
    waitingTime_survival P intensity clockInverse threshold hintensity hinverse
      hexponential,
    waitingTime_covariance_eq_zero P clockInverse threshold hclock hindep hmem⟩

theorem cumulativeIntensity_const (rho t : ℝ) :
    cumulativeIntensity (fun _ ↦ rho) t = rho * t := by
  simp [cumulativeIntensity, mul_comm]

/-- A constant environment-blind intensity has the exponential survival law
of a Poisson process. -/
theorem constantIntensity_survival
    [MeasurableSpace Ω] (P : Measure Ω)
    (rho : ℝ) (clockInverse : ℝ → ℝ) (threshold : ℕ → Ω → ℝ)
    (hrho : 0 ≤ rho)
    (hinverse : ∀ e t, 0 ≤ t →
      (t < clockInverse e ↔ cumulativeIntensity (fun _ ↦ rho) t < e))
    (hexponential : ∀ n u, 0 ≤ u →
      P { ω | u < threshold n ω } = ENNReal.ofReal (Real.exp (-u))) :
    ∀ n t, 0 ≤ t →
      P { ω | t < waitingTime clockInverse threshold n ω } =
        ENNReal.ofReal (Real.exp (-rho * t)) := by
  intro n t ht
  simpa [cumulativeIntensity_const] using
    waitingTime_survival P (fun _ ↦ rho) clockInverse threshold
      (fun _ ↦ hrho) hinverse hexponential n t ht

end

end Renewal.EnvironmentBlind
