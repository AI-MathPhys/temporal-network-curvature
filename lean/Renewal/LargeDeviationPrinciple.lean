import Mathlib.Analysis.Asymptotics.ExpGrowth
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Concrete large-deviation predicates

The old analytic interface represented the path-space upper and lower bounds
as opaque propositions.  This module gives the actual zero-safe definitions.
Probabilities are logged in `EReal`, using Mathlib's convention
`ENNReal.log 0 = ⊥`; this avoids the incorrect real convention `log 0 = 0`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Renewal.LargeDeviation

noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Extended-real logarithmic probability divided by the large-deviation
speed. -/
def scaledLogProbability
    (μ : ℕ → Measure X) (speed : ℕ → ℝ) (event : Set X) (n : ℕ) : EReal :=
  ((speed n)⁻¹ : EReal) * ENNReal.log (μ n event)

/-- Closed-set upper bound with an `ENNReal`-valued rate function.  Empty
events are handled correctly because their logarithmic probability is
`⊥` and the infimum of the empty rate image is `⊤`. -/
def HasLDPUpperBound
    (μ : ℕ → Measure X) (speed : ℕ → ℝ) (rate : X → ℝ≥0∞) : Prop :=
  ∀ closed : Set X, IsClosed closed →
    limsup (fun n => scaledLogProbability μ speed closed n) atTop ≤
      -sInf ((fun x => (rate x : EReal)) '' closed)

/-- Open-set lower bound. -/
def HasLDPLowerBound
    (μ : ℕ → Measure X) (speed : ℕ → ℝ) (rate : X → ℝ≥0∞) : Prop :=
  ∀ openSet : Set X, IsOpen openSet →
    -sInf ((fun x => (rate x : EReal)) '' openSet) ≤
      liminf (fun n => scaledLogProbability μ speed openSet n) atTop

/-- A good rate function is lower semicontinuous and has compact finite
sublevel sets. -/
def IsGoodRateFunction (rate : X → ℝ≥0∞) : Prop :=
  LowerSemicontinuous rate ∧
    ∀ c : ℝ≥0, IsCompact {x | rate x ≤ (c : ℝ≥0∞)}

/-- A good large-deviation principle at the supplied speed. -/
structure LargeDeviationPrinciple
    (μ : ℕ → Measure X) (speed : ℕ → ℝ) (rate : X → ℝ≥0∞) : Prop where
  speed_pos : ∀ n, 0 < speed n
  speed_tendsto : Tendsto speed atTop atTop
  upper_bound : HasLDPUpperBound μ speed rate
  lower_bound : HasLDPLowerBound μ speed rate
  good_rate : IsGoodRateFunction rate

/-- Exponential tightness at a supplied speed, stated directly with
extended-real log probabilities. -/
def IsExponentiallyTight
    (μ : ℕ → Measure X) (speed : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R →
    ∃ compact : Set X, IsCompact compact ∧
      limsup
          (fun n =>
            scaledLogProbability μ speed compactᶜ n)
          atTop ≤ -(R : EReal)

/-- The upper and lower predicates exposed by a bundled LDP. -/
theorem LargeDeviationPrinciple.bounds
    {μ : ℕ → Measure X} {speed : ℕ → ℝ} {rate : X → ℝ≥0∞}
    (h : LargeDeviationPrinciple μ speed rate) :
    HasLDPUpperBound μ speed rate ∧ HasLDPLowerBound μ speed rate :=
  ⟨h.upper_bound, h.lower_bound⟩

/-- Every bundled LDP records the usual compact-sublevel conclusion. -/
theorem LargeDeviationPrinciple.isCompact_sublevel
    {μ : ℕ → Measure X} {speed : ℕ → ℝ} {rate : X → ℝ≥0∞}
    (h : LargeDeviationPrinciple μ speed rate) (c : ℝ≥0) :
    IsCompact {x | rate x ≤ (c : ℝ≥0∞)} :=
  h.good_rate.2 c

omit [MeasurableSpace X] in
/-- On a compact state space, lower semicontinuity alone makes a rate
function good. -/
theorem isGoodRateFunction_of_compactSpace
    [CompactSpace X] (rate : X → ℝ≥0∞)
    (hlower : LowerSemicontinuous rate) :
    IsGoodRateFunction rate := by
  refine ⟨hlower, ?_⟩
  intro c
  exact (hlower.isClosed_preimage (c : ℝ≥0∞)).isCompact

omit [TopologicalSpace X] in
/-- The empty event has logarithmic probability `-∞` at every positive
speed. -/
@[simp] theorem scaledLogProbability_empty
    (μ : ℕ → Measure X) (speed : ℕ → ℝ)
    (hspeed : ∀ n, 0 < speed n) (n : ℕ) :
    scaledLogProbability μ speed ∅ n = ⊥ := by
  unfold scaledLogProbability
  rw [measure_empty, ENNReal.log_zero]
  exact EReal.coe_mul_bot_of_pos (inv_pos.mpr (hspeed n))

omit [TopologicalSpace X] in
/-- A real exponential estimate with prefactor two gives the expected
pointwise scaled-log estimate. -/
theorem scaledLogProbability_le_log_two_div_sub
    (μ : ℕ → Measure X) (speed : ℕ → ℝ) (event : Set X)
    (R : ℝ) (n : ℕ) (hspeed : 0 < speed n)
    (hprob :
      μ n event ≤
        ENNReal.ofReal
          (2 * Real.exp (-speed n * R))) :
    scaledLogProbability μ speed event n ≤
      ((Real.log 2 / speed n - R : ℝ) : EReal) := by
  unfold scaledLogProbability
  have hlog :
      ENNReal.log (μ n event) ≤
        ENNReal.log
          (ENNReal.ofReal
            (2 * Real.exp (-speed n * R))) :=
    ENNReal.log_le_log hprob
  have hinv : (0 : EReal) ≤ ((speed n)⁻¹ : ℝ) := by positivity
  calc
    (((speed n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n event) ≤
        (((speed n)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (ENNReal.ofReal
              (2 * Real.exp (-speed n * R))) :=
      mul_le_mul_of_nonneg_left hlog hinv
    _ = ((Real.log 2 / speed n - R : ℝ) : EReal) := by
      rw [ENNReal.log_ofReal_of_pos
        (mul_pos (by norm_num) (Real.exp_pos _))]
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (Real.exp_ne_zero _), Real.log_exp]
      norm_cast
      field_simp [hspeed.ne']
      ring

omit [TopologicalSpace X] in
/-- A uniform estimate `P(event) ≤ 2 exp(-speed R)` implies the exact
large-deviation logarithmic upper bound; the harmless prefactor disappears
because the speed diverges. -/
theorem limsup_scaledLogProbability_le_of_two_exp
    (μ : ℕ → Measure X) (speed : ℕ → ℝ) (event : Set X)
    (R : ℝ) (hspeed : ∀ n, 0 < speed n)
    (hspeedTop : Tendsto speed atTop atTop)
    (hprob :
      ∀ n,
        μ n event ≤
          ENNReal.ofReal
            (2 * Real.exp (-speed n * R))) :
    limsup (fun n => scaledLogProbability μ speed event n) atTop ≤
      -(R : EReal) := by
  let bound : ℕ → EReal :=
    fun n => ((Real.log 2 / speed n - R : ℝ) : EReal)
  have hpoint :
      ∀ n, scaledLogProbability μ speed event n ≤ bound n := by
    intro n
    exact scaledLogProbability_le_log_two_div_sub
      μ speed event R n (hspeed n) (hprob n)
  have hreal :
      Tendsto
          (fun n => Real.log 2 / speed n - R)
          atTop (𝓝 (0 - R)) :=
    (tendsto_const_nhds.div_atTop hspeedTop).sub tendsto_const_nhds
  have hbound :
      Tendsto bound atTop (𝓝 (-(R : EReal))) := by
    have hcoe :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
    simpa [bound] using hcoe
  exact
    (limsup_le_limsup (Eventually.of_forall hpoint)).trans_eq
      hbound.limsup_eq

omit [TopologicalSpace X] in
/-- Real-measure version of the preceding transfer theorem, matching the
finite-PDMP Chernoff estimates proved in `Renewal.EmpiricalAgeProkhorov`. -/
theorem limsup_scaledLogProbability_le_of_measureReal_two_exp
    (μ : ℕ → Measure X) (speed : ℕ → ℝ) (event : Set X)
    (R : ℝ) (hfinite : ∀ n, μ n event ≠ ∞)
    (hspeed : ∀ n, 0 < speed n)
    (hspeedTop : Tendsto speed atTop atTop)
    (hprob :
      ∀ n,
        (μ n).real event ≤
          2 * Real.exp (-speed n * R)) :
    limsup (fun n => scaledLogProbability μ speed event n) atTop ≤
      -(R : EReal) := by
  apply limsup_scaledLogProbability_le_of_two_exp
    μ speed event R hspeed hspeedTop
  intro n
  rw [ENNReal.le_ofReal_iff_toReal_le
    (hfinite n) (by positivity)]
  exact hprob n

/-- A family of compact complements satisfying uniform
`2 exp(-speed R)` bounds is exponentially tight in the exact extended-real
sense. -/
theorem isExponentiallyTight_of_measureReal_two_exp
    (μ : ℕ → Measure X) (speed : ℕ → ℝ)
    (compact : ℝ → Set X)
    (hcompact : ∀ R, 0 ≤ R → IsCompact (compact R))
    (hfinite : ∀ R n, μ n (compact R)ᶜ ≠ ∞)
    (hspeed : ∀ n, 0 < speed n)
    (hspeedTop : Tendsto speed atTop atTop)
    (hprob :
      ∀ R, 0 ≤ R → ∀ n,
        (μ n).real (compact R)ᶜ ≤
          2 * Real.exp (-speed n * R)) :
    IsExponentiallyTight μ speed := by
  intro R hR
  exact ⟨compact R, hcompact R hR,
    limsup_scaledLogProbability_le_of_measureReal_two_exp
      μ speed (compact R)ᶜ R (hfinite R)
        hspeed hspeedTop (hprob R hR)⟩

end

end Renewal.LargeDeviation
