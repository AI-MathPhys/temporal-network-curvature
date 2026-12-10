import Renewal.ExponentialRenewalCount

/-!
# Independent exponential-renewal count vectors

This module lifts the one-dimensional exponential-renewal Poisson count
theorem coordinatewise.  A finite family of independent iid exponential
gap sequences therefore has an independent product of Poisson count laws at
every fixed nonnegative horizon.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Count every coordinate's exponential-renewal clock at the same
physical-time horizon. -/
def independentExponentialRenewalCountVector
    (T : ℝ) (clocks : ι → ℕ → ℝ) : ι → ℕ :=
  fun i => exponentialRenewalCountAt T (clocks i)

omit [Fintype ι] in
theorem measurable_independentExponentialRenewalCountVector
    (T : ℝ) :
    Measurable
      (independentExponentialRenewalCountVector (ι := ι) T) := by
  exact measurable_pi_lambda _ fun i =>
    (measurable_exponentialRenewalCountAt T).comp
      (measurable_pi_apply i)

/-- Coordinatewise counting sends independent exponential-renewal clocks
to the corresponding independent product of Poisson laws. -/
theorem pi_infinitePi_expMeasure_map_countVector
    (rate : ι → ℝ) (T : ℝ)
    (hrate : ∀ i, 0 < rate i) (hT : 0 ≤ T) :
    (Measure.pi (fun i : ι =>
      Measure.infinitePi (fun _ : ℕ => expMeasure (rate i)))).map
        (independentExponentialRenewalCountVector T) =
      Measure.pi (fun i : ι =>
        poissonMeasure
          ⟨rate i * T, mul_nonneg (hrate i).le hT⟩) := by
  letI (i : ι) : IsProbabilityMeasure (expMeasure (rate i)) :=
    isProbabilityMeasure_expMeasure (hrate i)
  letI (i : ι) :
      IsProbabilityMeasure
        (Measure.infinitePi (fun _ : ℕ => expMeasure (rate i))) := by
    infer_instance
  letI (i : ι) :
      IsProbabilityMeasure
        ((Measure.infinitePi
          (fun _ : ℕ => expMeasure (rate i))).map
            (exponentialRenewalCountAt T)) :=
    Measure.isProbabilityMeasure_map
      (measurable_exponentialRenewalCountAt T).aemeasurable
  change
    (Measure.pi (fun i : ι =>
      Measure.infinitePi (fun _ : ℕ => expMeasure (rate i)))).map
        (fun clocks i => exponentialRenewalCountAt T (clocks i)) =
      Measure.pi (fun i : ι =>
        poissonMeasure
          ⟨rate i * T, mul_nonneg (hrate i).le hT⟩)
  rw [Measure.pi_map_pi
    (fun i =>
      (measurable_exponentialRenewalCountAt T).aemeasurable)]
  congr 1
  funext i
  exact infinitePi_map_exponentialRenewalCountAt
    (rate i) T (hrate i) hT

/-- Every finite collection of coordinate counts has the exact product
probability dictated by the independent Poisson laws. -/
theorem pi_infinitePi_expMeasure_countVector_pi
    (rate : ι → ℝ) (T : ℝ)
    (hrate : ∀ i, 0 < rate i) (hT : 0 ≤ T)
    (event : ι → Set ℕ) (hevent : ∀ i, MeasurableSet (event i)) :
    Measure.pi (fun i : ι =>
      Measure.infinitePi (fun _ : ℕ => expMeasure (rate i)))
        ((independentExponentialRenewalCountVector T) ⁻¹'
          (Set.univ.pi event)) =
      ∏ i : ι,
        poissonMeasure
          ⟨rate i * T, mul_nonneg (hrate i).le hT⟩
          (event i) := by
  rw [show
      Measure.pi (fun i : ι =>
        Measure.infinitePi (fun _ : ℕ => expMeasure (rate i)))
          ((independentExponentialRenewalCountVector T) ⁻¹'
            (Set.univ.pi event)) =
        ((Measure.pi (fun i : ι =>
          Measure.infinitePi (fun _ : ℕ => expMeasure (rate i)))).map
            (independentExponentialRenewalCountVector T))
              (Set.univ.pi event) by
      rw [Measure.map_apply
        (measurable_independentExponentialRenewalCountVector T)
        (MeasurableSet.pi (Set.toFinite Set.univ).to_countable
          fun i _ => hevent i)]]
  rw [pi_infinitePi_expMeasure_map_countVector rate T hrate hT,
    Measure.pi_pi]

end

end Renewal.FinitePDMP
