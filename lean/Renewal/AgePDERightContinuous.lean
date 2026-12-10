import Renewal.AgePDEDynkin
import Renewal.RightContinuousPath

/-!
# Right-continuous path realization of the scalar renewal process

The countable timed skeleton is converted into an actual right-continuous
real path.  This connects the concrete PDMP interpolation to the measurable
right-continuous path space used for random-time evaluation.
-/

open Set Filter MeasureTheory ProbabilityTheory

namespace Renewal.AgePDE

open GeneralFinitePDMP

noncomputable section

/-- Before physical time zero the scalar interpolation is identically zero. -/
theorem scalarAgeRealTime_eq_zero_of_neg
    (path : ℕ → TimedState ℝ)
    (hz : (path 0).2 = 0)
    (hs : StrictMono (fun n => (path n).2))
    {time : ℝ} (htime : time < 0) :
    scalarAgeRealTime path time = 0 := by
  unfold scalarAgeRealTime
  have hnone (n : ℕ) : ¬((path n).2 ≤ time ∧ time < (path (n + 1)).2) := by
    have hnonneg : 0 ≤ (path n).2 := by
      rw [← hz]
      exact hs.monotone (Nat.zero_le n)
    exact fun h => (not_le_of_gt (htime.trans_le hnonneg)) h.1
  simp [hnone]

/-- Strict, locally finite timed scalar skeletons have a right-continuous
piecewise-flow interpolation at every real time. -/
theorem scalarAgeRealTime_continuousWithinAt_Ici
    (path : ℕ → TimedState ℝ)
    (hz : (path 0).2 = 0)
    (hs : StrictMono (fun n => (path n).2))
    (hfinite : ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite)
    (time : ℝ) :
    ContinuousWithinAt (scalarAgeRealTime path) (Set.Ici time) time := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases htime : 0 ≤ time
  · obtain ⟨n, hlower, hupper⟩ :=
      exists_scalar_candidateInterval path time (by simpa [hz]) (hfinite time)
    let δ := min ((path (n + 1)).2 - time) ε
    have hgap : 0 < (path (n + 1)).2 - time := sub_pos.mpr hupper
    have hδ : 0 < δ := lt_min hgap hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    have htx : time ≤ x := hx
    have hdist' : x - time < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htx)] using hdist
    have hxupper : x < (path (n + 1)).2 := by
      have : x - time < (path (n + 1)).2 - time :=
        hdist'.trans_le (min_le_left _ _)
      linarith
    have hxl : (path n).2 ≤ x := hlower.trans htx
    rw [scalarAgeRealTime_eq_between path hs n x hxl hxupper,
      scalarAgeRealTime_eq_between path hs n time hlower hupper]
    unfold scalarAgeFlow
    rw [Real.dist_eq, abs_of_nonneg (by linarith :
      0 ≤ ((path n).1 + (x - (path n).2)) -
        ((path n).1 + (time - (path n).2)))]
    have hδε : δ ≤ ε := min_le_right _ _
    linarith
  · have htneg : time < 0 := lt_of_not_ge htime
    let δ := min (-time) ε
    have hδ : 0 < δ := lt_min (neg_pos.mpr htneg) hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    have htx : time ≤ x := hx
    have hdist' : x - time < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htx)] using hdist
    have hxneg : x < 0 := by
      have : x - time < -time := hdist'.trans_le (min_le_left _ _)
      linarith
    rw [scalarAgeRealTime_eq_zero_of_neg path hz hs htneg,
      scalarAgeRealTime_eq_zero_of_neg path hz hs hxneg]
    simpa using hε

/-- A regular timed scalar skeleton bundled as a measurable
right-continuous real path. -/
noncomputable def scalarAgeRightContinuousPath
    (path : ℕ → TimedState ℝ)
    (hz : (path 0).2 = 0)
    (hs : StrictMono (fun n => (path n).2))
    (hfinite : ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite) :
    Renewal.RightContinuousRealPath :=
  ⟨scalarAgeRealTime path,
    scalarAgeRealTime_continuousWithinAt_Ici path hz hs hfinite⟩

set_option maxHeartbeats 1200000 in
/-- Under the constructed bounded scalar trajectory law, the real-time
interpolation is right-continuous at every real time almost surely. -/
theorem ae_scalarAgeTrajectoryMeasureFrom_rightContinuous
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ a, 0 ≤ hazard a ∧ hazard a ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    ∀ᵐ path ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ,
      ∀ time : ℝ,
        ContinuousWithinAt (scalarAgeRealTime path) (Set.Ici time) time := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  let initialTimed : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  letI : IsProbabilityMeasure initialTimed :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hzeroMap : P.map (fun path => path 0) = initialTimed := by
    simpa [P, scalarAgeTrajectoryMeasureFrom, K, initialTimed] using
      FinitePDMP.homogeneousTrajectoryMeasureFrom_map_zero K initialTimed
  have hzero : ∀ᵐ path ∂P, (path 0).2 = 0 := by
    have hzeroSet : MeasurableSet {state : TimedState ℝ | state.2 = 0} :=
      measurableSet_eq_fun measurable_snd measurable_const
    change ∀ᵐ path ∂P, path 0 ∈ {state : TimedState ℝ | state.2 = 0}
    apply (ae_map_iff (μ := P)
      ((measurable_pi_apply 0 : Measurable
        (fun path : ℕ → TimedState ℝ => path 0)).aemeasurable) hzeroSet).1
    rw [hzeroMap]
    apply (ae_map_iff (μ := Γ) (by fun_prop) hzeroSet).2
    exact Filter.Eventually.of_forall fun _age => rfl
  have hstrict : ∀ᵐ path ∂P, StrictMono (fun n => (path n).2) := by
    simpa [P] using ae_scalarAgeTrajectoryMeasureFrom_time_strictMono
      multiplier hazard C H hC hH hmultiplier hhazard
        hmultiplierMeasurable hhazardMeasurable Γ
  have hfinite : ∀ᵐ path ∂P,
      ∀ T : ℝ, (timedCandidateIndicesUpTo path T).Finite := by
    simpa [P] using ae_scalarAgeTrajectoryMeasureFrom_nonexplosive multiplier
      hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
        hhazardMeasurable Γ
  filter_upwards [hzero, hstrict, hfinite] with path hz hs hf
  exact scalarAgeRealTime_continuousWithinAt_Ici path hz hs hf

end

end Renewal.AgePDE
