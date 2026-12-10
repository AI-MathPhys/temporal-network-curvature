import Renewal.AgePDERightContinuous
import Mathlib.Probability.Process.Stopping

/-!
# Measurable evaluation at finite real stopping times

For a real-indexed filtration, every finite real-valued stopping time is
measurable in the ambient sigma algebra.  Combining this with measurable
joint evaluation on right-continuous paths makes the stopped coordinate a
genuine random variable.
-/

open Set MeasureTheory

namespace Renewal.AgePDE

open GeneralFinitePDMP

noncomputable section

/-- A finite real-valued stopping time is ambient-measurable. -/
theorem measurable_of_isStoppingTime_real
    {Ω : Type*} {m : MeasurableSpace Ω}
    (f : Filtration ℝ m) (τ : Ω → ℝ)
    (hτ : IsStoppingTime f (fun ω => (τ ω : WithTop ℝ))) :
    Measurable τ := by
  rw [measurable_iff_comap_le, (BorelSpace.measurable_eq (α := ℝ)),
    borel_eq_generateFrom_Iic, MeasurableSpace.comap_generateFrom]
  apply MeasurableSpace.generateFrom_le
  intro s hs
  obtain ⟨_u, ⟨t, rfl⟩, rfl⟩ := hs
  have hset := f.le t _ (hτ t)
  convert hset using 1
  ext ω
  simp

/-- On right-continuous paths, the coordinate evaluated at any finite real
stopping time is measurable. -/
theorem measurable_stoppedValue_rightContinuous
    (f : Filtration ℝ (inferInstance : MeasurableSpace
      Renewal.RightContinuousRealPath))
    (τ : Renewal.RightContinuousRealPath → ℝ)
    (hτ : IsStoppingTime f (fun path => (τ path : WithTop ℝ))) :
    Measurable (fun path : Renewal.RightContinuousRealPath => path.1 (τ path)) := by
  exact Renewal.measurable_rightContinuous_eval_at id measurable_id τ
    (measurable_of_isStoppingTime_real f τ hτ)

/-- The whole future right-continuous path starting at a finite real stopping
time is measurable. -/
theorem measurable_shiftedPath_rightContinuous
    (f : Filtration ℝ (inferInstance : MeasurableSpace
      Renewal.RightContinuousRealPath))
    (τ : Renewal.RightContinuousRealPath → ℝ)
    (hτ : IsStoppingTime f (fun path => (τ path : WithTop ℝ))) :
    Measurable (fun path : Renewal.RightContinuousRealPath =>
      Renewal.rightContinuousShift path (τ path)) := by
  exact Renewal.measurable_rightContinuousShift_at id measurable_id τ
    (measurable_of_isStoppingTime_real f τ hτ)

/-- Pullback of the canonical right-continuous real-path filtration to the
concrete timed scalar skeleton. -/
noncomputable def scalarAgeSkeletonRightContinuousFiltration :
    Filtration ℝ (inferInstance : MeasurableSpace (ℕ → TimedState ℝ)) where
  seq t := MeasurableSpace.comap scalarAgeRealTimeTrajectory
    (scalarAgeRightContinuousFiltration t)
  mono' _s _t hst := MeasurableSpace.comap_mono
    (scalarAgeRightContinuousFiltration.mono hst)
  le' t := (MeasurableSpace.comap_mono
    (scalarAgeRightContinuousFiltration.le t)).trans
      (measurable_iff_comap_le.1 measurable_scalarAgeRealTimeTrajectory)

/-- Every finite real stopping time of the pulled-back physical-time
filtration can be evaluated on the concrete scalar skeleton as a measurable
random variable. -/
theorem measurable_scalarAgeRealTime_at_stoppingTime
    (τ : (ℕ → TimedState ℝ) → ℝ)
    (hτ : IsStoppingTime scalarAgeSkeletonRightContinuousFiltration
      (fun path => (τ path : WithTop ℝ))) :
    Measurable (fun path : ℕ → TimedState ℝ => scalarAgeRealTime path (τ path)) := by
  exact measurable_scalarAgeRealTime.comp
    (measurable_id.prodMk
      (measurable_of_isStoppingTime_real
        scalarAgeSkeletonRightContinuousFiltration τ hτ))

end

end Renewal.AgePDE
