import Renewal.EmpiricalAgeSkorokhod
import Renewal.LargeDeviationPrinciple

/-!
# Concrete target for the full empirical-age path LDP

This file specializes the general zero-safe LDP predicates to the genuine
càdlàg J1 space constructed for Lévy--Prokhorov-valued empirical age paths.
It states no analytic assumption and claims no unproved bound; it merely
replaces the former opaque path-LDP proposition with the exact target type.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace Renewal.EmpiricalAgeMeasurePath

noncomputable section

/-- Particle-number speed, indexed from the first nonempty system. -/
def particleSpeed (n : ℕ) : ℝ := n + 1

theorem particleSpeed_pos (n : ℕ) : 0 < particleSpeed n := by
  unfold particleSpeed
  positivity

theorem particleSpeed_tendsto :
    Tendsto particleSpeed atTop atTop := by
  simpa [particleSpeed] using
    (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))

/-- Exact full path-space LDP proposition on the concrete J1 Borel space. -/
abbrev FullAgePathLDP
    (T : ℝ)
    (law :
      ℕ →
        Measure
          (Renewal.SkorokhodJ1.CadlagPathSpace
            T LevyProbabilityMeasure))
    (rate :
      Renewal.SkorokhodJ1.CadlagPathSpace
          T LevyProbabilityMeasure →
        ℝ≥0∞) : Prop :=
  Renewal.LargeDeviation.LargeDeviationPrinciple law particleSpeed rate

/-- To prove the full path LDP it is now enough to establish the two
probability bounds and goodness of the proposed rate; positivity and
divergence of the particle speed are discharged here. -/
theorem fullAgePathLDP_of_bounds
    {T : ℝ}
    {law :
      ℕ →
        Measure
          (Renewal.SkorokhodJ1.CadlagPathSpace
            T LevyProbabilityMeasure)}
    {rate :
      Renewal.SkorokhodJ1.CadlagPathSpace
          T LevyProbabilityMeasure →
        ℝ≥0∞}
    (hupper :
      Renewal.LargeDeviation.HasLDPUpperBound law particleSpeed rate)
    (hlower :
      Renewal.LargeDeviation.HasLDPLowerBound law particleSpeed rate)
    (hgood :
      Renewal.LargeDeviation.IsGoodRateFunction rate) :
    FullAgePathLDP T law rate where
  speed_pos := particleSpeed_pos
  speed_tendsto := particleSpeed_tendsto
  upper_bound := hupper
  lower_bound := hlower
  good_rate := hgood

end

end Renewal.EmpiricalAgeMeasurePath
