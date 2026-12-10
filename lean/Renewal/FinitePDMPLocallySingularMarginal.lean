import Renewal.FinitePDMPLocallySingular

/-!
# Fixed-time laws of the locally singular finite renewal PDMP

This module separates the marginal-law consequences from the relatively
expensive generalized-inverse construction of the underlying exact clocks.
-/

open Set MeasureTheory Filter ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

/-- Fixed-time marginal of the locally singular real-time finite-PDMP law. -/
noncomputable def locallySingularRealTimeMarginal
    (P : Measure (ℝ → V → ℝ)) (time : ℝ) : Measure (V → ℝ) :=
  P.map (fun path => path time)

theorem locallySingularRealTimeMarginal_isProbability
    [Fintype V] (P : Measure (ℝ → V → ℝ)) [IsProbabilityMeasure P]
    (time : ℝ) :
    IsProbabilityMeasure (locallySingularRealTimeMarginal P time) := by
  unfold locallySingularRealTimeMarginal
  exact Measure.isProbabilityMeasure_map
    (measurable_pi_apply time).aemeasurable

/-- The exact locally singular real-time process starts from the prescribed
deterministic age vector. -/
theorem locallySingularRealTimeMarginal_zero
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↑H)]
    [MeasurableSingletonClass (↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↑H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (initial : V → ℝ) :
    locallySingularRealTimeMarginal
      (locallySingularRealTimeTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial) 0 =
      Measure.dirac initial := by
  let K := locallySingularTimedKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let P := locallySingularTrajectoryMeasure H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  letI : IsMarkovKernel K := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsProbabilityMeasure P :=
    locallySingularTrajectoryMeasure_isProbability H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  have hzeroMap : P.map (fun path => path 0) = Measure.dirac (initial, 0) := by
    simpa [P] using homogeneousTrajectoryMeasure_map_zero K (initial, 0)
  have hstrict : ∀ᵐ path ∂P, StrictMono (fun n => (path n).2) := by
    simpa [P] using ae_locallySingularTrajectory_time_strictMono H coefficient
      hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
        initial
  have hstate : ∀ᵐ path ∂P, path 0 = (initial, 0) := by
    apply (ae_map_iff
      (f := fun path : ℕ → ((V → ℝ) × ℝ) => path 0)
      (measurable_pi_apply 0).aemeasurable
      (measurableSet_singleton (initial, 0))).1
    rw [hzeroMap]
    exact (ae_dirac_iff (measurableSet_singleton (initial, 0))).2 rfl
  have heq : ∀ᵐ path ∂P,
      locallySingularRealTimeTrajectory path 0 = initial := by
    filter_upwards [hstrict, hstate] with path hs hp
    have hz : (path 0).2 = 0 := by simp [hp]
    have hnext : 0 < (path 1).2 := by
      rw [← hz]
      exact hs (Nat.zero_lt_one)
    have hbetween := locallySingularRealTimeAge_eq_between path hs 0 0
      (by simp [hz]) hnext
    have hinitial : (path 0).1 = initial := by simpa using congrArg Prod.fst hp
    simpa [locallySingularRealTimeTrajectory, ageFlow, hz, hinitial] using hbetween
  unfold locallySingularRealTimeMarginal locallySingularRealTimeTrajectoryMeasure
  rw [Measure.map_map (measurable_pi_apply 0)
    measurable_locallySingularRealTimeTrajectory]
  change P.map (fun path => locallySingularRealTimeTrajectory path 0) =
    Measure.dirac initial
  rw [Measure.map_congr heq]
  simp [Measure.map_const]

/-- Complete locally singular real-time semantics together with its
fixed-time probability laws and exact initial marginal. -/
structure LocallySingularFinitePDMPMarginalSemantics
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↑H)]
    [MeasurableSingletonClass (↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↑H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hbound : UniformIntegratedIntensityBound H coefficient hazard Λ)
    (initial : V → ℝ) : Prop where
  realTime : LocallySingularFinitePDMPRealTimeSemantics H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges Λ hΛ
      hbound initial
  marginalProbability : ∀ time,
    IsProbabilityMeasure
      (locallySingularRealTimeMarginal
        (locallySingularRealTimeTrajectoryMeasure H coefficient hazard fallback
          hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial) time)
  initialMarginal :
    locallySingularRealTimeMarginal
      (locallySingularRealTimeTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial) 0 =
      Measure.dirac initial

theorem locally_singular_finite_pdmp_marginal_semantics
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↑H)]
    [MeasurableSingletonClass (↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↑H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hbound : UniformIntegratedIntensityBound H coefficient hazard Λ)
    (initial : V → ℝ) :
    LocallySingularFinitePDMPMarginalSemantics H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges Λ hΛ hbound
      initial := by
  have hprob := locallySingularRealTimeTrajectoryMeasure_isProbability H
    coefficient hazard fallback hhazardMeasurable hcoefficient hhazard hlocal
      hdiverges initial
  letI : IsProbabilityMeasure
      (locallySingularRealTimeTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial) := hprob
  refine ⟨locally_singular_finite_pdmp_real_time_semantics H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges Λ hΛ
      hbound initial, ?_, ?_⟩
  · intro time
    exact locallySingularRealTimeMarginal_isProbability _ time
  · exact locallySingularRealTimeMarginal_zero H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial

end

end Renewal.FinitePDMP
