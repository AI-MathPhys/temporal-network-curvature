import Mathlib
import Renewal.HamiltonJacobi

/-!
# Exponential bounds for Poisson candidate counts

These are the exact finite-rate estimates used in the exponential-tightness
part of a path-space large-deviation argument. No asymptotic or stochastic
process assumption is hidden here: the law is Mathlib's Poisson probability
measure and every bound is finite-dimensional.
-/

open MeasureTheory Real
open scoped NNReal Nat

namespace Renewal.PoissonExponentialBounds

open ProbabilityTheory

theorem entropyExponent_eq_poissonCost
    (η α : ℝ) :
    η * log (η / α) - η + α =
      HamiltonJacobi.poissonCost η α := rfl

/-- The exponential of the canonical Poisson count is integrable. -/
theorem integrable_exp_mul_natCast_poisson
    (r : ℝ≥0) (θ : ℝ) :
    Integrable (fun n : ℕ => exp (θ * (n : ℝ))) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have hseries :
      Summable (fun n : ℕ => (((r : ℝ) * exp θ) ^ n) / n !) :=
    (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * exp θ)).summable
  have heq :
      (fun n : ℕ =>
        exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! *
          ‖exp (θ * (n : ℝ))‖) =
      fun n : ℕ =>
        exp (-(r : ℝ)) * ((((r : ℝ) * exp θ) ^ n) / n !) := by
    funext n
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    rw [mul_comm θ, Real.exp_nat_mul, mul_pow]
    ring
  rw [heq]
  exact hseries.mul_left _

/-- Exact moment-generating function of the canonical Poisson count. -/
theorem mgf_natCast_poisson
    (r : ℝ≥0) (θ : ℝ) :
    mgf (fun n : ℕ => (n : ℝ)) (poissonMeasure r) θ =
      exp ((r : ℝ) * (exp θ - 1)) := by
  rw [mgf, integral_poissonMeasure]
  calc
    (∑' n : ℕ,
        (exp (-(r : ℝ)) * (r : ℝ) ^ n / n !) •
          exp (θ * (n : ℝ))) =
        exp (-(r : ℝ)) *
          ∑' n : ℕ, (((r : ℝ) * exp θ) ^ n) / n ! := by
            rw [← tsum_mul_left]
            congr with n
            simp only [smul_eq_mul]
            rw [mul_comm θ, Real.exp_nat_mul, mul_pow]
            ring
    _ = exp (-(r : ℝ)) * exp ((r : ℝ) * exp θ) := by
      have hs :
          (∑' n : ℕ, (((r : ℝ) * exp θ) ^ n) / n !) =
            exp ((r : ℝ) * exp θ) := by
        simpa only [← Real.exp_eq_exp_ℝ] using
          (NormedSpace.expSeries_div_hasSum_exp
            ((r : ℝ) * exp θ)).tsum_eq
      rw [hs]
    _ = exp ((r : ℝ) * (exp θ - 1)) := by
      rw [← exp_add]
      congr 1
      ring

/-- Exact cumulant-generating function of a Poisson count. -/
theorem cgf_natCast_poisson
    (r : ℝ≥0) (θ : ℝ) :
    cgf (fun n : ℕ => (n : ℝ)) (poissonMeasure r) θ =
      (r : ℝ) * (exp θ - 1) := by
  rw [cgf, mgf_natCast_poisson, log_exp]

/-- Chernoff upper tail for a Poisson count, with any nonnegative tilt. -/
theorem poisson_upper_tail
    (r : ℝ≥0) (k θ : ℝ) (hθ : 0 ≤ θ) :
    (poissonMeasure r).real {n : ℕ | k ≤ (n : ℝ)} ≤
      exp ((r : ℝ) * (exp θ - 1) - θ * k) := by
  calc
    (poissonMeasure r).real {n : ℕ | k ≤ (n : ℝ)} ≤
        exp (-θ * k) *
          mgf (fun n : ℕ => (n : ℝ)) (poissonMeasure r) θ :=
      measure_ge_le_exp_mul_mgf k hθ
        (integrable_exp_mul_natCast_poisson r θ)
    _ = exp ((r : ℝ) * (exp θ - 1) - θ * k) := by
      rw [mgf_natCast_poisson, ← exp_add]
      congr 1
      ring

/-- System-size form of the Poisson Chernoff estimate. It displays the
speed `d` and the rate contribution used in compact-containment and
modulus-of-continuity estimates. -/
theorem poisson_scaled_upper_tail
    (d q δ η θ : ℝ) (hd : 0 ≤ d) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hθ : 0 ≤ θ) :
    (poissonMeasure ⟨d * q * δ, mul_nonneg (mul_nonneg hd hq) hδ⟩).real
        {n : ℕ | d * η ≤ (n : ℝ)} ≤
      exp (-d * (θ * η - q * δ * (exp θ - 1))) := by
  have h := poisson_upper_tail
    ⟨d * q * δ, mul_nonneg (mul_nonneg hd hq) hδ⟩
    (d * η) θ hθ
  change (poissonMeasure
      ⟨d * q * δ, mul_nonneg (mul_nonneg hd hq) hδ⟩).real
        {n : ℕ | d * η ≤ (n : ℝ)} ≤
      exp ((d * q * δ) * (exp θ - 1) - θ * (d * η)) at h
  calc
    (poissonMeasure
      ⟨d * q * δ, mul_nonneg (mul_nonneg hd hq) hδ⟩).real
        {n : ℕ | d * η ≤ (n : ℝ)} ≤
        exp ((d * q * δ) * (exp θ - 1) - θ * (d * η)) := h
    _ = exp (-d * (θ * η - q * δ * (exp θ - 1))) := by
      congr 1
      ring

/-- If the displayed rate is positive, the scaled upper tail is bounded by
a genuine exponentially decaying function of the system size. -/
theorem poisson_scaled_upper_tail_of_positive_rate
    (d q δ η θ c : ℝ)
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hrate : c ≤ θ * η - q * δ * (exp θ - 1)) :
    (poissonMeasure ⟨d * q * δ, mul_nonneg (mul_nonneg hd hq) hδ⟩).real
        {n : ℕ | d * η ≤ (n : ℝ)} ≤ exp (-d * c) := by
  refine (poisson_scaled_upper_tail d q δ η θ hd hq hδ hθ).trans ?_
  apply exp_le_exp.mpr
  calc
    -d * (θ * η - q * δ * (exp θ - 1)) =
        -(d * (θ * η - q * δ * (exp θ - 1))) := by ring
    _ ≤ -(d * c) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hrate hd)
    _ = -d * c := by ring

/-- Optimizing the tilt gives the Poisson relative-entropy exponent. This
is the exact one-window estimate used in the exponential-tightness proof. -/
theorem poisson_scaled_entropy_upper_tail
    (d α η : ℝ) (hd : 0 ≤ d) (hα : 0 < α) (hη : 0 < η)
    (hαη : α ≤ η) :
    (poissonMeasure ⟨d * α, mul_nonneg hd hα.le⟩).real
        {n : ℕ | d * η ≤ (n : ℝ)} ≤
      exp (-d * (η * log (η / α) - η + α)) := by
  have hratioPos : 0 < η / α := div_pos hη hα
  have hratioOne : 1 ≤ η / α := (le_div_iff₀ hα).2 (by simpa using hαη)
  have hlog : 0 ≤ log (η / α) := Real.log_nonneg hratioOne
  have h := poisson_scaled_upper_tail d α 1 η (log (η / α))
    hd hα.le zero_le_one hlog
  have h' :
      (poissonMeasure ⟨d * α, mul_nonneg hd hα.le⟩).real
          {n : ℕ | d * η ≤ (n : ℝ)} ≤
        exp (-d *
          (log (η / α) * η - α * (exp (log (η / α)) - 1))) := by
    simpa only [mul_one] using h
  calc
    (poissonMeasure ⟨d * α, mul_nonneg hd hα.le⟩).real
        {n : ℕ | d * η ≤ (n : ℝ)} ≤
      exp (-d *
        (log (η / α) * η - α * (exp (log (η / α)) - 1))) := h'
    _ = exp (-d * (η * log (η / α) - η + α)) := by
      rw [Real.exp_log hratioPos]
      congr 1
      field_simp [hα.ne']
      ring

/-- A finite family of Poisson-dominated time windows needs no independence
assumption for the exponential union bound. This is the finite-mesh estimate
behind the modulus-of-continuity part of exponential tightness. -/
theorem finite_poisson_window_union_entropy_bound
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (count : I → Ω → ℕ)
    (d α η : ℝ) (hd : 0 ≤ d) (hα : 0 < α) (hη : 0 < η)
    (hαη : α ≤ η)
    (hlaw : ∀ i, HasLaw (count i)
      (poissonMeasure ⟨d * α, mul_nonneg hd hα.le⟩) P) :
    P.real (⋃ i : I, {ω | d * η ≤ (count i ω : ℝ)}) ≤
      Fintype.card I * exp (-d * (η * log (η / α) - η + α)) := by
  calc
    P.real (⋃ i : I, {ω | d * η ≤ (count i ω : ℝ)}) ≤
        ∑ i : I, P.real {ω | d * η ≤ (count i ω : ℝ)} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : I, exp (-d * (η * log (η / α) - η + α)) := by
      gcongr with i
      have heq := (hlaw i).measureReal_eq
        (p := fun n : ℕ => d * η ≤ (n : ℝ)) MeasurableSet.of_discrete
      rw [heq]
      exact poisson_scaled_entropy_upper_tail d α η hd hα hη hαη
    _ = Fintype.card I *
        exp (-d * (η * log (η / α) - η + α)) := by
      simp

/-- Any bad path event contained in the union of the excessive-count
windows inherits the same finite-mesh exponential bound. -/
theorem bad_event_le_finite_poisson_window_union
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (count : I → Ω → ℕ) (bad : Set Ω)
    (d α η : ℝ) (hd : 0 ≤ d) (hα : 0 < α) (hη : 0 < η)
    (hαη : α ≤ η)
    (hbad : bad ⊆ ⋃ i : I, {ω | d * η ≤ (count i ω : ℝ)})
    (hlaw : ∀ i, HasLaw (count i)
      (poissonMeasure ⟨d * α, mul_nonneg hd hα.le⟩) P) :
    P.real bad ≤
      Fintype.card I * exp (-d * (η * log (η / α) - η + α)) := by
  exact (measureReal_mono hbad).trans
    (finite_poisson_window_union_entropy_bound P count d α η
      hd hα hη hαη hlaw)

/-- The Poisson window threshold can be chosen to make the entropy exponent
larger than any prescribed finite value. -/
theorem exists_poisson_entropy_threshold
    (α L : ℝ) (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ α ≤ η ∧
      L ≤ η * log (η / α) - η + α := by
  have htends :=
    HamiltonJacobi.tendsto_poissonCost_atTop α hα
  have hcost :
      ∀ᶠ η in Filter.atTop, L ≤ HamiltonJacobi.poissonCost η α :=
    htends.eventually (Filter.eventually_ge_atTop L)
  have hev : ∀ᶠ η in Filter.atTop,
      0 < η ∧ α ≤ η ∧ L ≤ η * log (η / α) - η + α := by
    filter_upwards [hcost, Filter.eventually_gt_atTop (0 : ℝ),
      Filter.eventually_ge_atTop α] with η hηcost hη hαη
    exact ⟨hη, hαη, by
      rw [entropyExponent_eq_poissonCost]
      exact hηcost⟩
  exact hev.exists

/-- Consequently, a single Poisson time window has an arbitrarily strong
finite-speed exponential upper bound after increasing its count threshold. -/
theorem exists_poisson_scaled_tail_bound
    (d α L : ℝ) (hd : 0 ≤ d) (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ α ≤ η ∧
      (poissonMeasure ⟨d * α, mul_nonneg hd hα.le⟩).real
          {n : ℕ | d * η ≤ (n : ℝ)} ≤ exp (-d * L) := by
  obtain ⟨η, hη, hαη, hcost⟩ :=
    exists_poisson_entropy_threshold α L hα
  refine ⟨η, hη, hαη,
    (poisson_scaled_entropy_upper_tail d α η hd hα hη hαη).trans ?_⟩
  apply exp_le_exp.mpr
  calc
    -d * (η * log (η / α) - η + α) =
        -(d * (η * log (η / α) - η + α)) := by ring
    _ ≤ -(d * L) := neg_le_neg (mul_le_mul_of_nonneg_left hcost hd)
    _ = -d * L := by ring

end Renewal.PoissonExponentialBounds
