import Renewal.AgePDEDynkin

/-!
# Marginal weak formulation of the bounded renewal PDMP

This file moves the path expectation in the physical-time Dynkin formula
through the time integral and rewrites every fixed-time expectation against
the corresponding one-time marginal.  Thus the explicitly constructed
bounded scalar PDMP satisfies the usual measure-valued weak forward equation.
-/

open Set MeasureTheory ProbabilityTheory

namespace Renewal.AgePDE

open GeneralFinitePDMP

noncomputable section

/-- Fubini for a bounded measurable observable of the real-time scalar age
trajectory.  The finite physical-time interval and the probability path law
make the joint integrand integrable. -/
theorem integral_intervalIntegral_scalarAgeRealTime_swap
    (P : Measure (ℕ → TimedState ℝ)) [IsProbabilityMeasure P]
    (field : TimedState ℝ → ℝ) (M time : ℝ)
    (htime : 0 ≤ time) (hfield : Measurable field)
    (hbound : ∀ state, ‖field state‖ ≤ M) :
    (∫ path, (∫ s in (0 : ℝ)..time,
        field (scalarAgeRealTime path s, s)) ∂P) =
      ∫ s in (0 : ℝ)..time,
        (∫ path, field (scalarAgeRealTime path s, s) ∂P) := by
  let f : ℝ → (ℕ → TimedState ℝ) → ℝ := fun s path =>
    field (scalarAgeRealTime path s, s)
  have hfMeasurable : Measurable (Function.uncurry f) := by
    exact hfield.comp
      (measurable_scalarAgeRealTime.comp measurable_swap |>.prodMk measurable_fst)
  have hfIntegrable : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (0 : ℝ) time)).prod P) := by
    apply Integrable.of_bound hfMeasurable.aestronglyMeasurable M
    exact ae_of_all _ fun z => hbound (scalarAgeRealTime z.2 z.1, z.1)
  have hfIntegrable' : Integrable (Function.uncurry f)
      ((volume.restrict (Set.uIoc (0 : ℝ) time)).prod P) := by
    simpa [Set.uIoc_of_le htime] using hfIntegrable
  simpa [Set.uIoc_of_le htime, f] using
    (intervalIntegral_integral_swap (μ := P) (f := f) hfIntegrable').symm

/-- The fixed-time expectations appearing after Fubini are themselves
integrable over every bounded physical-time interval. -/
theorem intervalIntegrable_integral_scalarAgeRealTime
    (P : Measure (ℕ → TimedState ℝ)) [IsProbabilityMeasure P]
    (field : TimedState ℝ → ℝ) (M time : ℝ)
    (htime : 0 ≤ time) (hfield : Measurable field)
    (hbound : ∀ state, ‖field state‖ ≤ M) :
    IntervalIntegrable
      (fun s => ∫ path, field (scalarAgeRealTime path s, s) ∂P)
      volume 0 time := by
  let f : ℝ → (ℕ → TimedState ℝ) → ℝ := fun s path =>
    field (scalarAgeRealTime path s, s)
  have hfMeasurable : Measurable (Function.uncurry f) := by
    exact hfield.comp
      (measurable_scalarAgeRealTime.comp measurable_swap |>.prodMk measurable_fst)
  have hfIntegrable : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (0 : ℝ) time)).prod P) := by
    apply Integrable.of_bound hfMeasurable.aestronglyMeasurable M
    exact ae_of_all _ fun z => hbound (scalarAgeRealTime z.2 z.1, z.1)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le htime).2
  simpa [f] using hfIntegrable.integral_prod_left

/-- Integrating an observable of the interpolated skeleton at a fixed time is
the same as integrating it against the corresponding real-time marginal. -/
theorem integral_scalarAgeRealTime_eq_integral_marginal
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ]
    (observable : ℝ → ℝ) (hobservable : Measurable observable) (time : ℝ) :
    (∫ path, observable (scalarAgeRealTime path time)
      ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) =
      ∫ age, observable age
        ∂scalarAgeRealTimeMarginal
          (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
            hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) time := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  calc
    (∫ path, observable (scalarAgeRealTime path time) ∂P) =
        ∫ age, observable age ∂P.map (fun path => scalarAgeRealTime path time) := by
          rw [integral_map (measurable_scalarAgeRealTime_fixed time).aemeasurable
            hobservable.aestronglyMeasurable]
    _ = ∫ age, observable age
          ∂scalarAgeRealTimeMarginal
            (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
              hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) time := by
      congr 1
      unfold scalarAgeRealTimeMarginal scalarAgeRealTimeTrajectoryMeasureFrom
      rw [Measure.map_map (measurable_pi_apply time)
        measurable_scalarAgeRealTimeTrajectory]
      rfl

/-- The initial skeleton expectation is integration against the supplied
initial age law. -/
theorem integral_scalarAgeSkeleton_zero_eq_initial
    (multiplier hazard : ℝ → ℝ) (C H : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ]
    (observable : ℝ → ℝ) (hobservable : Measurable observable) :
    (∫ path, observable (path 0).1
      ∂scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) =
      ∫ age, observable age ∂Γ := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  let K := scalarAgeCandidateKernel multiplier hazard C H hC hH hmultiplier
    hhazard hmultiplierMeasurable hhazardMeasurable
  letI : IsMarkovKernel K := scalarAgeCandidateKernel_isMarkov multiplier
    hazard C H hC hH hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable
  let initial : Measure (TimedState ℝ) := Γ.map (fun age => (age, 0))
  have hzero : P.map (fun path => path 0) = initial := by
    simpa [P, scalarAgeTrajectoryMeasureFrom, K, initial] using
      FinitePDMP.homogeneousTrajectoryMeasureFrom_map_zero K initial
  calc
    (∫ path, observable (path 0).1 ∂P) =
        ∫ state, observable state.1 ∂P.map (fun path => path 0) := by
          rw [integral_map (measurable_pi_apply 0).aemeasurable
            (hobservable.comp measurable_fst).aestronglyMeasurable]
    _ = ∫ state, observable state.1 ∂initial := by rw [hzero]
    _ = ∫ age, observable age ∂Γ := by
      unfold initial
      exact integral_map_of_stronglyMeasurable (by fun_prop)
        (hobservable.comp measurable_fst).stronglyMeasurable

set_option maxHeartbeats 1600000 in
/-- Measure-valued Dynkin formula for the bounded scalar renewal PDMP.  All
path expectations have been eliminated: the right-hand side contains only
the one-time marginal law at each physical time. -/
theorem scalarAgeRealTimeMarginal_dynkin_separated
    (multiplier hazard test test' : ℝ → ℝ) (C H R D time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test')
    (htestBound : ∀ age, ‖test age‖ ≤ R)
    (htest'Bound : ∀ age, ‖test' age‖ ≤ D)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    (∫ age, test age
        ∂scalarAgeRealTimeMarginal
          (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
            hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) time) -
      (∫ age, test age ∂Γ) =
        (∫ s in (0 : ℝ)..time,
          ∫ age, test' age
            ∂scalarAgeRealTimeMarginal
              (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
                hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) s) +
        ∫ s in (0 : ℝ)..time,
          ∫ age, scalarAgeJumpGenerator multiplier hazard test (age, s)
            ∂scalarAgeRealTimeMarginal
              (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
                hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) s := by
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  let Q := scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  letI : IsProbabilityMeasure P :=
    scalarAgeTrajectoryMeasureFrom_isProbability multiplier hazard C H hC hH
      hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  have htestContinuous : Continuous test := continuous_iff_continuousAt.mpr
    fun age => (htest age).continuousAt
  have htestMeasurable : Measurable test := htestContinuous.measurable
  have hleft :
      (∫ path, test (scalarAgeRealTime path time) - test (path 0).1 ∂P) =
        (∫ age, test age ∂scalarAgeRealTimeMarginal Q time) -
          ∫ age, test age ∂Γ := by
    rw [integral_sub]
    · rw [integral_scalarAgeRealTime_eq_integral_marginal multiplier hazard C H
        hC hH hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
        test htestMeasurable time]
      rw [integral_scalarAgeSkeleton_zero_eq_initial multiplier hazard C H hC hH
        hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ test
        htestMeasurable]
    · apply Integrable.of_bound
        (htestMeasurable.comp
          (measurable_scalarAgeRealTime_fixed time)).aestronglyMeasurable R
      exact ae_of_all _ fun path => htestBound _
    · apply Integrable.of_bound
        (htestMeasurable.comp
          ((measurable_pi_apply 0 : Measurable
            (fun path : ℕ → TimedState ℝ => path 0)).fst)).aestronglyMeasurable R
      exact ae_of_all _ fun path => htestBound _
  have htransportSwap :
      (∫ path, (∫ s in (0 : ℝ)..time,
          test' (scalarAgeRealTime path s)) ∂P) =
        ∫ s in (0 : ℝ)..time,
          (∫ path, test' (scalarAgeRealTime path s) ∂P) := by
    simpa using integral_intervalIntegral_scalarAgeRealTime_swap P
      (fun state : TimedState ℝ => test' state.1) D time htime
      (htest'.measurable.comp measurable_fst) (fun state => htest'Bound state.1)
  have hjumpMeasurable : Measurable
      (scalarAgeJumpGenerator multiplier hazard test) :=
    measurable_scalarAgeJumpGenerator multiplier hazard test
      hmultiplierMeasurable hhazardMeasurable htestMeasurable
  have hjumpSwap :
      (∫ path, (∫ s in (0 : ℝ)..time,
          scalarAgeRealTimeJumpGenerator multiplier hazard test path s) ∂P) =
        ∫ s in (0 : ℝ)..time,
          (∫ path, scalarAgeRealTimeJumpGenerator multiplier hazard test path s ∂P) := by
    simpa [scalarAgeRealTimeJumpGenerator] using
      integral_intervalIntegral_scalarAgeRealTime_swap P
        (scalarAgeJumpGenerator multiplier hazard test) (2 * C * H * R) time
        htime hjumpMeasurable
        (scalarAgeJumpGenerator_bound multiplier hazard test C H R hC hH
          hmultiplier hhazard htestBound)
  have htransportMarginal (s : ℝ) :
      (∫ path, test' (scalarAgeRealTime path s) ∂P) =
        ∫ age, test' age ∂scalarAgeRealTimeMarginal Q s := by
    simpa [P, Q] using
      integral_scalarAgeRealTime_eq_integral_marginal multiplier hazard C H
        hC hH hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
        test' htest'.measurable s
  have hjumpMarginal (s : ℝ) :
      (∫ path, scalarAgeRealTimeJumpGenerator multiplier hazard test path s ∂P) =
        ∫ age, scalarAgeJumpGenerator multiplier hazard test (age, s)
          ∂scalarAgeRealTimeMarginal Q s := by
    simpa [P, Q, scalarAgeRealTimeJumpGenerator] using
      integral_scalarAgeRealTime_eq_integral_marginal multiplier hazard C H
        hC hH hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
        (fun age => scalarAgeJumpGenerator multiplier hazard test (age, s))
        (hjumpMeasurable.comp (measurable_id.prodMk measurable_const)) s
  have hdynkin := integral_scalarAgeRealTime_dynkin multiplier hazard test test'
    C H R D time hC hH htime hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable htest htest' htestBound htest'Bound Γ
  rw [show scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
      hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ = P by rfl]
    at hdynkin
  rw [hleft, htransportSwap, hjumpSwap] at hdynkin
  simp_rw [htransportMarginal] at hdynkin
  simp_rw [hjumpMarginal] at hdynkin
  simpa [Q] using hdynkin

/-- Combined weak forward equation, in the same generator form as the
analytic age equation. -/
theorem scalarAgeRealTimeMarginal_weak_generator_identity
    (multiplier hazard test test' : ℝ → ℝ) (C H R D time : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (htime : 0 ≤ time)
    (hmultiplier : ∀ t, 0 ≤ multiplier t ∧ multiplier t ≤ C)
    (hhazard : ∀ age, 0 ≤ hazard age ∧ hazard age ≤ H)
    (hmultiplierMeasurable : Measurable multiplier)
    (hhazardMeasurable : Measurable hazard)
    (htest : ∀ age, HasDerivAt test (test' age) age)
    (htest' : Continuous test')
    (htestBound : ∀ age, ‖test age‖ ≤ R)
    (htest'Bound : ∀ age, ‖test' age‖ ≤ D)
    (Γ : Measure ℝ) [IsProbabilityMeasure Γ] :
    (∫ age, test age
        ∂scalarAgeRealTimeMarginal
          (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
            hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) time) =
      (∫ age, test age ∂Γ) +
        ∫ s in (0 : ℝ)..time,
          ∫ age, test' age +
              scalarAgeJumpGenerator multiplier hazard test (age, s)
            ∂scalarAgeRealTimeMarginal
              (scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
                hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ) s := by
  have hsep := scalarAgeRealTimeMarginal_dynkin_separated multiplier hazard test
    test' C H R D time hC hH htime hmultiplier hhazard hmultiplierMeasurable
      hhazardMeasurable htest htest' htestBound htest'Bound Γ
  let Q := scalarAgeRealTimeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  let P := scalarAgeTrajectoryMeasureFrom multiplier hazard C H hC hH
    hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  letI : IsProbabilityMeasure Q :=
    scalarAgeRealTimeTrajectoryMeasureFrom_isProbability multiplier hazard C H
      hC hH hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  letI : IsProbabilityMeasure P :=
    scalarAgeTrajectoryMeasureFrom_isProbability multiplier hazard C H hC hH
      hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
  have htestContinuous : Continuous test := continuous_iff_continuousAt.mpr
    fun age => (htest age).continuousAt
  have hjumpMeasurable : Measurable
      (scalarAgeJumpGenerator multiplier hazard test) :=
    measurable_scalarAgeJumpGenerator multiplier hazard test
      hmultiplierMeasurable hhazardMeasurable htestContinuous.measurable
  have hadd (s : ℝ) :
      (∫ age, test' age + scalarAgeJumpGenerator multiplier hazard test (age, s)
          ∂scalarAgeRealTimeMarginal Q s) =
        (∫ age, test' age ∂scalarAgeRealTimeMarginal Q s) +
          ∫ age, scalarAgeJumpGenerator multiplier hazard test (age, s)
            ∂scalarAgeRealTimeMarginal Q s := by
    letI : IsProbabilityMeasure (scalarAgeRealTimeMarginal Q s) :=
      scalarAgeRealTimeMarginal_isProbability Q s
    rw [integral_add]
    · apply Integrable.of_bound htest'.measurable.aestronglyMeasurable D
      exact ae_of_all _ fun age => htest'Bound age
    · have hm : Measurable
          (fun age => scalarAgeJumpGenerator multiplier hazard test (age, s)) :=
        hjumpMeasurable.comp (measurable_id.prodMk measurable_const)
      apply Integrable.of_bound hm.aestronglyMeasurable (2 * C * H * R)
      exact ae_of_all _ fun age =>
        scalarAgeJumpGenerator_bound multiplier hazard test C H R hC hH
          hmultiplier hhazard htestBound (age, s)
  dsimp only [Q] at hadd
  simp_rw [hadd]
  rw [intervalIntegral.integral_add]
  · linarith
  · have hpath := intervalIntegrable_integral_scalarAgeRealTime P
      (fun state : TimedState ℝ => test' state.1) D time htime
      (htest'.measurable.comp measurable_fst) (fun state => htest'Bound state.1)
    have heq (s : ℝ) :
        (∫ path, test' (scalarAgeRealTime path s) ∂P) =
          ∫ age, test' age ∂scalarAgeRealTimeMarginal Q s := by
      simpa [P, Q] using
        integral_scalarAgeRealTime_eq_integral_marginal multiplier hazard C H
          hC hH hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
          test' htest'.measurable s
    simpa only [funext heq] using hpath
  · have hpath := intervalIntegrable_integral_scalarAgeRealTime P
      (scalarAgeJumpGenerator multiplier hazard test) (2 * C * H * R) time
      htime hjumpMeasurable
      (scalarAgeJumpGenerator_bound multiplier hazard test C H R hC hH
        hmultiplier hhazard htestBound)
    have heq (s : ℝ) :
        (∫ path, scalarAgeRealTimeJumpGenerator multiplier hazard test path s ∂P) =
          ∫ age, scalarAgeJumpGenerator multiplier hazard test (age, s)
            ∂scalarAgeRealTimeMarginal Q s := by
      simpa [P, Q, scalarAgeRealTimeJumpGenerator] using
        integral_scalarAgeRealTime_eq_integral_marginal multiplier hazard C H
          hC hH hmultiplier hhazard hmultiplierMeasurable hhazardMeasurable Γ
          (fun age => scalarAgeJumpGenerator multiplier hazard test (age, s))
          (hjumpMeasurable.comp (measurable_id.prodMk measurable_const)) s
    have hfun :
        (fun s => ∫ path,
          scalarAgeJumpGenerator multiplier hazard test
            (scalarAgeRealTime path s, s) ∂P) =
          (fun s => ∫ age, scalarAgeJumpGenerator multiplier hazard test (age, s)
            ∂scalarAgeRealTimeMarginal Q s) := by
      funext s
      simpa [scalarAgeRealTimeJumpGenerator] using heq s
    rw [hfun] at hpath
    simpa [Q] using hpath

end

end Renewal.AgePDE
