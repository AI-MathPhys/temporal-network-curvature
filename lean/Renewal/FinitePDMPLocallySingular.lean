import Renewal.FinitePDMPRealTime
import Renewal.Freezing
import Renewal.GeneralFinitePDMP
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompProd

/-! # Locally integrable finite-PDMP clocks

This module isolates the deterministic time-change construction needed when
hazards need not be bounded and may have locally integrable singularities.
The correct hypothesis is imposed on every finite hyperedge product after
every possible restart state.  It implies local integrability of the total
rate and hence gives an exact exponential-clock no-event law on each finite
deterministic segment.

This condition deliberately does not assert non-explosion of the recursively
restarted process: local integrability on each segment does not, by itself,
exclude accumulation of infinitely many jumps in finite time.
-/

open scoped BigOperators ProbabilityTheory ENNReal
open Finset Set Filter MeasureTheory intervalIntegral ProbabilityTheory

namespace Renewal.FinitePDMP

variable {V : Type*}

/-- Every hyperedge product rate is integrable on every bounded forward-flow
segment, uniformly in the sense that the condition holds after any restart
state.  This permits locally integrable singularities but no non-integrable
singularity on a finite deterministic segment. -/
def EdgeRatesLocallyIntegrableAlongFlow
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) : Prop :=
  ∀ (age : V → ℝ) (edge : Hyperedge V), edge ∈ H →
    ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable
        (fun t ↦ edgeIntensity coefficient hazard (ageFlow age t) edge)
        volume 0 T

/-- A finite sum of locally integrable edge clocks is a locally integrable
total clock. -/
theorem intervalIntegrable_totalIntensity_along_flow
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (age : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable
      (fun t ↦ totalIntensity H coefficient hazard (ageFlow age t))
      volume 0 T := by
  unfold totalIntensity
  have hfun :
      (fun t ↦ ∑ edge ∈ H,
        edgeIntensity coefficient hazard (ageFlow age t) edge) =
      (∑ edge ∈ H, fun t ↦
        edgeIntensity coefficient hazard (ageFlow age t) edge) := by
    funext t
    simp
  rw [hfun]
  exact IntervalIntegrable.sum H fun edge hedge ↦
    hlocal age edge hedge T hT

/-- Cumulative total intensity on a deterministic segment. -/
noncomputable def locallyIntegratedIntensity
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, totalIntensity H coefficient hazard (ageFlow age t)

theorem locallyIntegratedIntensity_spec
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (age : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable
        (fun t ↦ totalIntensity H coefficient hazard (ageFlow age t))
        volume 0 T ∧
      0 ≤ locallyIntegratedIntensity H coefficient hazard age T := by
  constructor
  · exact intervalIntegrable_totalIntensity_along_flow
      H coefficient hazard hlocal age T hT
  · unfold locallyIntegratedIntensity
    apply intervalIntegral.integral_nonneg hT
    intro t ht
    exact totalIntensity_nonneg H coefficient hazard hcoefficient hhazard
      (ageFlow age t)

theorem locallyIntegratedIntensity_nonneg
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (age : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    0 ≤ locallyIntegratedIntensity H coefficient hazard age T :=
  (locallyIntegratedIntensity_spec H coefficient hazard hcoefficient
    hhazard hlocal age T hT).2

/-- Exact survival law of the locally integrable total clock on a finite
no-jump segment.  This is the time-change semantics used before the next
restart. -/
theorem locally_integrable_clock_no_event_probability
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (age : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    (expMeasure 1).real
        (Set.Ioi (locallyIntegratedIntensity H coefficient hazard age T)) =
      Real.exp (-locallyIntegratedIntensity H coefficient hazard age T) := by
  exact exponential_clock_no_event_probability _
    (locallyIntegratedIntensity_nonneg H coefficient hazard hcoefficient
      hhazard hlocal age T hT)

/-- The segment survival probability is strictly positive for every finite
locally integrable cumulative intensity. -/
theorem locally_integrable_clock_survival_pos
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (age : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    0 < (expMeasure 1).real
      (Set.Ioi (locallyIntegratedIntensity H coefficient hazard age T)) := by
  rw [locally_integrable_clock_no_event_probability H coefficient hazard
    hcoefficient hhazard hlocal age T hT]
  exact Real.exp_pos _

/-! ## Conditional event marks -/

/-- Conditional law of the accepted hyperedge at a physical event point.
Unlike bounded uniformization there is no idle mark: the edge intensities are
normalized by their instantaneous total. -/
noncomputable def locallySingularMarkProbability
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (edge : ↥H) : ℝ :=
  edgeIntensity coefficient hazard age edge /
    totalIntensity H coefficient hazard age

theorem locallySingularMarkProbability_nonneg_sum
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (htotal : 0 < totalIntensity H coefficient hazard age) :
    (∀ edge : ↥H, 0 ≤ locallySingularMarkProbability
      H coefficient hazard age edge) ∧
      (∑ edge : ↥H,
        locallySingularMarkProbability H coefficient hazard age edge) = 1 := by
  constructor
  · intro edge
    exact div_nonneg
      (edgeIntensity_nonneg coefficient hazard hcoefficient hhazard age edge)
      htotal.le
  · unfold locallySingularMarkProbability
    rw [← Finset.sum_div, sum_subtype_edgeIntensity]
    exact div_self htotal.ne'

/-- The conditional event-mark vector as an actual finite probability mass
function. -/
noncomputable def locallySingularMarkPMF
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (htotal : 0 < totalIntensity H coefficient hazard age) : PMF ↥H :=
  PMF.ofFintype
    (fun edge => ENNReal.ofReal
      (locallySingularMarkProbability H coefficient hazard age edge))
    (by
      have hmass := locallySingularMarkProbability_nonneg_sum H coefficient
        hazard age hcoefficient hhazard htotal
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun edge _ => hmass.1 edge), hmass.2]
      simp)

@[simp] theorem locallySingularMarkPMF_apply
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (htotal : 0 < totalIntensity H coefficient hazard age)
    (edge : ↥H) :
    locallySingularMarkPMF H coefficient hazard age hcoefficient hhazard htotal
        edge = ENNReal.ofReal
          (locallySingularMarkProbability H coefficient hazard age edge) := by
  simp [locallySingularMarkPMF]

open GeneralFinitePDMP

/-- Total measurable event-mark kernel.  It is rate-proportional at positive
total intensity and uses `fallback` only at zero total intensity. -/
noncomputable def locallySingularEventMarkKernel [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u)) :
    Kernel (V → ℝ) (↥H) :=
  normalizedMarkKernel
    (fun age edge => edgeIntensity coefficient hazard age edge) fallback
    (fun age edge => edgeIntensity_nonneg coefficient hazard hcoefficient
      hhazard age edge)
    (fun edge => measurable_edgeIntensity coefficient hazard hhazardMeasurable edge)

theorem locallySingularEventMarkKernel_isMarkov [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u)) :
    IsMarkovKernel (locallySingularEventMarkKernel H coefficient hazard fallback
      hcoefficient hhazard hhazardMeasurable) := by
  unfold locallySingularEventMarkKernel
  exact normalizedMarkKernel_isMarkov _ fallback _ _

/-- At every positive-rate event state, the total mark kernel is literally
the manuscript's hazard-proportional edge law. -/
theorem normalizedEventMarkProbability_eq_locallySingular
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (fallback edge : ↥H) (age : V → ℝ)
    (htotal : 0 < totalIntensity H coefficient hazard age) :
    normalizedMarkProbability
        (fun (state : V → ℝ) (mark : ↥H) =>
          edgeIntensity coefficient hazard state mark)
        fallback age edge =
      locallySingularMarkProbability H coefficient hazard age edge := by
  classical
  have hsum : totalMarkRate
      (fun (state : V → ℝ) (mark : ↥H) =>
        edgeIntensity coefficient hazard state mark) age =
      totalIntensity H coefficient hazard age := by
    exact sum_subtype_edgeIntensity H coefficient hazard age
  simp [normalizedMarkProbability, hsum, htotal,
    locallySingularMarkProbability]

/-- Therefore the total mark kernel itself equals the original conditional
hazard-proportional PMF at every positive-rate state. -/
theorem locallySingularEventMarkKernel_apply_of_pos [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (age : V → ℝ) (htotal : 0 < totalIntensity H coefficient hazard age) :
    locallySingularEventMarkKernel H coefficient hazard fallback hcoefficient
      hhazard hhazardMeasurable age =
      (locallySingularMarkPMF H coefficient hazard age hcoefficient hhazard
        htotal).toMeasure := by
  change (normalizedMarkPMF
    (fun (state : V → ℝ) (edge : ↥H) =>
      edgeIntensity coefficient hazard state edge)
    fallback _ age).toMeasure = _
  congr 1
  apply PMF.ext
  intro edge
  rw [normalizedMarkPMF_apply, locallySingularMarkPMF_apply]
  congr 1
  exact normalizedEventMarkProbability_eq_locallySingular H coefficient
    hazard fallback edge age htotal

/-- If the total event rate is everywhere positive, the auxiliary fallback
mark is never used: any two fallback choices define the same mark kernel. -/
theorem locallySingularEventMarkKernel_eq_of_total_pos [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback₁ fallback₂ : ↥H)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (htotal : ∀ age : V → ℝ, 0 < totalIntensity H coefficient hazard age) :
    locallySingularEventMarkKernel H coefficient hazard fallback₁
        hcoefficient hhazard hhazardMeasurable =
      locallySingularEventMarkKernel H coefficient hazard fallback₂
        hcoefficient hhazard hhazardMeasurable := by
  ext age measurableSet hmeasurableSet
  rw [locallySingularEventMarkKernel_apply_of_pos H coefficient hazard fallback₁
    hcoefficient hhazard hhazardMeasurable age (htotal age)]
  rw [locallySingularEventMarkKernel_apply_of_pos H coefficient hazard fallback₂
    hcoefficient hhazard hhazardMeasurable age (htotal age)]

/-! ## Exact inversion of locally singular clocks -/

section MeasurableInverse

variable {S : Type*} [MeasurableSpace S]

/-- Canonical generalized inverse of a cumulative clock, formed from the
countable dense family of nonnegative rational times.  The `ENNReal` codomain
records failure to hit the threshold as `⊤`. -/
noncomputable def rationalClockInverse
    (cumulative : S → ℝ → ℝ) (state : S) (clock : ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ≥0,
    if clock ≤ cumulative state q then ENNReal.ofReal q else ⊤

/-- Joint measurability of the cumulative clock at rational times is enough
to make its canonical generalized inverse jointly measurable in state and
threshold. -/
theorem measurable_rationalClockInverse
    (cumulative : S → ℝ → ℝ)
    (hcumulative : ∀ q : ℚ≥0, Measurable (fun state => cumulative state q)) :
    Measurable (fun pair : S × ℝ =>
      rationalClockInverse cumulative pair.1 pair.2) := by
  unfold rationalClockInverse
  apply Measurable.iInf
  intro q
  apply Measurable.ite
    (measurableSet_le measurable_snd ((hcumulative q).comp measurable_fst))
  · exact measurable_const
  · exact measurable_const

/-- Real-valued version of the canonical rational clock inverse. -/
noncomputable def rationalClockGap
    (cumulative : S → ℝ → ℝ) (state : S) (clock : ℝ) : ℝ :=
  (rationalClockInverse cumulative state clock).toReal

theorem measurable_rationalClockGap
    (cumulative : S → ℝ → ℝ)
    (hcumulative : ∀ q : ℚ≥0, Measurable (fun state => cumulative state q)) :
    Measurable (fun pair : S × ℝ =>
      rationalClockGap cumulative pair.1 pair.2) := by
  exact ENNReal.measurable_toReal.comp
    (measurable_rationalClockInverse cumulative hcumulative)

omit [MeasurableSpace S] in theorem rationalClockInverse_le_of_hit
    (cumulative : S → ℝ → ℝ) (state : S) (clock : ℝ) (q : ℚ≥0)
    (hq : clock ≤ cumulative state q) :
    rationalClockInverse cumulative state clock ≤ ENNReal.ofReal q := by
  unfold rationalClockInverse
  exact (iInf_le (fun r : ℚ≥0 =>
    if clock ≤ cumulative state r then ENNReal.ofReal r else ⊤) q).trans_eq
      (if_pos hq)

omit [MeasurableSpace S] in theorem rationalClockInverse_ne_top_of_hit
    (cumulative : S → ℝ → ℝ) (state : S) (clock : ℝ)
    (hhit : ∃ q : ℚ≥0, clock ≤ cumulative state q) :
    rationalClockInverse cumulative state clock ≠ ⊤ := by
  obtain ⟨q, hq⟩ := hhit
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (rationalClockInverse_le_of_hit cumulative state clock q hq)

end MeasurableInverse

/-- The canonical first physical time at which a real cumulative clock reaches
a prescribed threshold. -/
noncomputable def canonicalClockGap (cumulative : ℝ → ℝ) (clock : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative t}

/-- For a continuous clock with a nonempty threshold set, the canonical first
passage time is nonnegative and itself reaches the threshold. -/
theorem canonicalClockGap_mem_threshold
    (cumulative : ℝ → ℝ) (clock : ℝ)
    (hcontinuous : Continuous cumulative)
    (hnonempty : {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative t}.Nonempty) :
    0 ≤ canonicalClockGap cumulative clock ∧
      clock ≤ cumulative (canonicalClockGap cumulative clock) := by
  let s := {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative t}
  have hsclosed : IsClosed s := by
    exact isClosed_Ici.inter (isClosed_Ici.preimage hcontinuous)
  have hsbdd : BddBelow s := ⟨0, fun t ht => ht.1⟩
  exact hsclosed.csInf_mem hnonempty hsbdd

/-- Continuity rules out overshoot: if the clock starts at zero and the
threshold is nonnegative, the canonical first passage time hits it exactly. -/
theorem canonicalClockGap_spec
    (cumulative : ℝ → ℝ) (clock : ℝ)
    (hcontinuous : Continuous cumulative) (hzero : cumulative 0 = 0)
    (hclock : 0 ≤ clock)
    (hnonempty : {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative t}.Nonempty) :
    cumulative (canonicalClockGap cumulative clock) = clock := by
  let s := {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative t}
  have hsclosed : IsClosed s := by
    exact isClosed_Ici.inter (isClosed_Ici.preimage hcontinuous)
  have hsbdd : BddBelow s := ⟨0, fun t ht => ht.1⟩
  have hgap : canonicalClockGap cumulative clock ∈ s :=
    hsclosed.csInf_mem hnonempty hsbdd
  have hmem : clock ∈ Set.Icc (cumulative 0)
      (cumulative (canonicalClockGap cumulative clock)) := by
    rw [hzero]
    exact ⟨hclock, hgap.2⟩
  obtain ⟨t, ht, htclock⟩ := intermediate_value_Icc hgap.1
    hcontinuous.continuousOn hmem
  have htle : canonicalClockGap cumulative clock ≤ t := by
    apply csInf_le hsbdd
    exact ⟨ht.1, htclock.ge⟩
  have heq : t = canonicalClockGap cumulative clock :=
    le_antisymm ht.2 htle
  simpa [heq] using htclock

/-- Survival past a deterministic horizon is exactly the event that the
driving clock exceeds the cumulative intensity at that horizon. -/
theorem canonicalClockGap_gt_iff
    (cumulative : ℝ → ℝ) (clock T : ℝ)
    (hcontinuous : Continuous cumulative)
    (hnonempty : {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative t}.Nonempty)
    (hmono : MonotoneOn cumulative (Set.Ici 0)) (hT : 0 ≤ T) :
    T < canonicalClockGap cumulative clock ↔ cumulative T < clock := by
  have hgap := canonicalClockGap_mem_threshold cumulative clock
    hcontinuous hnonempty
  have hsbdd : BddBelow {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative t} :=
    ⟨0, fun t ht => ht.1⟩
  constructor
  · intro hgapT
    by_contra hnlt
    have hTmem : T ∈ {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative t} :=
      ⟨hT, le_of_not_gt hnlt⟩
    exact (not_lt_of_ge (csInf_le hsbdd hTmem)) hgapT
  · intro hclockT
    by_contra hnlt
    have hgaple : canonicalClockGap cumulative clock ≤ T := le_of_not_gt hnlt
    have hcumle : cumulative (canonicalClockGap cumulative clock) ≤ cumulative T :=
      hmono hgap.1 (Set.mem_Ici.mpr hT) hgaple
    exact (not_lt_of_ge (hgap.2.trans hcumle)) hclockT

/-- For a continuous cumulative clock that is monotone after time zero, the
countable rational inverse used to obtain measurability is exactly the
canonical first-passage time. -/
theorem rationalClockInverse_eq_of_continuous_monotone
    {S : Type*} (cumulative : S → ℝ → ℝ) (state : S) (clock : ℝ)
    (hcontinuous : Continuous (cumulative state))
    (hnonempty : {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative state t}.Nonempty)
    (hmono : MonotoneOn (cumulative state) (Set.Ici 0)) :
    rationalClockInverse cumulative state clock =
      ENNReal.ofReal (canonicalClockGap (cumulative state) clock) := by
  let gap := canonicalClockGap (cumulative state) clock
  have hgap : 0 ≤ gap ∧ clock ≤ cumulative state gap :=
    canonicalClockGap_mem_threshold (cumulative state) clock hcontinuous hnonempty
  have hsbdd : BddBelow {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative state t} :=
    ⟨0, fun t ht => ht.1⟩
  apply le_antisymm
  · by_contra hnle
    have hlt : ENNReal.ofReal gap < rationalClockInverse cumulative state clock :=
      lt_of_not_ge hnle
    obtain ⟨q, hq0, hgapq, hqinv⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    let qnn : ℚ≥0 := ⟨q, hq0⟩
    have hq0real : 0 ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
    have hgapqReal : gap < (q : ℝ) := by
      have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
        ENNReal.coe_ne_top).2 hgapq
      simpa [ENNReal.toReal_ofReal hgap.1,
        Real.toNNReal_of_nonneg hq0real] using h
    have hthreshold : clock ≤ cumulative state (qnn : ℝ) := by
      exact hgap.2.trans (hmono hgap.1
        (Set.mem_Ici.mpr (by positivity)) hgapqReal.le)
    have hinvle := rationalClockInverse_le_of_hit cumulative state clock qnn
      hthreshold
    have heq : ENNReal.ofReal (qnn : ℝ) =
        (Real.toNNReal (q : ℝ) : ℝ≥0∞) := by
      unfold ENNReal.ofReal
      congr
    rw [heq] at hinvle
    exact (not_lt_of_ge hinvle) hqinv
  · unfold rationalClockInverse
    apply le_iInf
    intro q
    split_ifs with hq
    · apply ENNReal.ofReal_le_ofReal
      exact csInf_le hsbdd ⟨by positivity, hq⟩
    · exact le_top

/-- The real-valued rational inverse is the canonical first-passage time. -/
theorem rationalClockGap_eq_canonical
    {S : Type*} (cumulative : S → ℝ → ℝ) (state : S) (clock : ℝ)
    (hcontinuous : Continuous (cumulative state))
    (hnonempty : {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative state t}.Nonempty)
    (hmono : MonotoneOn (cumulative state) (Set.Ici 0)) :
    rationalClockGap cumulative state clock =
      canonicalClockGap (cumulative state) clock := by
  have hgap := canonicalClockGap_mem_threshold
    (cumulative state) clock hcontinuous hnonempty
  unfold rationalClockGap
  rw [rationalClockInverse_eq_of_continuous_monotone cumulative state clock
    hcontinuous hnonempty hmono]
  exact ENNReal.toReal_ofReal hgap.1

/-- Measurability of the exact canonical inverse follows from its countable
rational representation. -/
theorem measurable_canonicalClockGap_of_rational
    {S : Type*} [MeasurableSpace S]
    (cumulative : S → ℝ → ℝ)
    (hcumulative : ∀ q : ℚ≥0, Measurable (fun state => cumulative state q))
    (hcontinuous : ∀ state, Continuous (cumulative state))
    (hnonempty : ∀ state clock,
      {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative state t}.Nonempty)
    (hmono : ∀ state, MonotoneOn (cumulative state) (Set.Ici 0)) :
    Measurable (fun pair : S × ℝ =>
      canonicalClockGap (cumulative pair.1) pair.2) := by
  have heq : (fun pair : S × ℝ =>
      canonicalClockGap (cumulative pair.1) pair.2) =
      fun pair => rationalClockGap cumulative pair.1 pair.2 := by
    funext pair
    exact (rationalClockGap_eq_canonical cumulative pair.1 pair.2
      (hcontinuous pair.1) (hnonempty pair.1 pair.2) (hmono pair.1)).symm
  rw [heq]
  exact measurable_rationalClockGap cumulative hcumulative

/-- The concrete cumulative hypergraph intensity is measurable in its restart
state at every nonnegative rational time. -/
theorem measurable_locallyIntegratedIntensity_nnrat [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (hhazard : ∀ u, Measurable (hazard u))
    (q : ℚ≥0) :
    Measurable (fun age : V → ℝ =>
      locallyIntegratedIntensity H coefficient hazard age q) := by
  have hrate : Measurable (fun pair : (V → ℝ) × ℝ =>
      totalIntensity H coefficient hazard (ageFlow pair.1 pair.2)) :=
    (measurable_totalIntensity H coefficient hazard hhazard).comp measurable_ageFlow
  have hind : StronglyMeasurable (fun pair : (V → ℝ) × ℝ =>
      Set.indicator (Prod.snd ⁻¹' Set.Ioc (0 : ℝ) (q : ℝ))
        (fun pair : (V → ℝ) × ℝ =>
          totalIntensity H coefficient hazard (ageFlow pair.1 pair.2)) pair) :=
    hrate.stronglyMeasurable.indicator
      (measurableSet_Ioc.preimage measurable_snd)
  have hint := MeasureTheory.StronglyMeasurable.integral_prod_right'
    (ν := volume) hind
  rw [show (fun age : V → ℝ =>
      locallyIntegratedIntensity H coefficient hazard age q) =
      fun age => ∫ t, Set.indicator (Set.Ioc (0 : ℝ) (q : ℝ))
        (fun t => totalIntensity H coefficient hazard (ageFlow age t)) t by
    funext age
    rw [locallyIntegratedIntensity, intervalIntegral.integral_of_le (by positivity)]
    exact (MeasureTheory.integral_indicator measurableSet_Ioc).symm]
  exact hint.measurable

/-- For every fixed (not necessarily rational or nonnegative) elapsed time,
the cumulative intensity is measurable in the restart configuration. -/
theorem measurable_locallyIntegratedIntensity_fixed [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (hhazard : ∀ u, Measurable (hazard u))
    (T : ℝ) :
    Measurable (fun age : V → ℝ ↦
      locallyIntegratedIntensity H coefficient hazard age T) := by
  have hrate : Measurable (fun pair : (V → ℝ) × ℝ ↦
      totalIntensity H coefficient hazard (ageFlow pair.1 pair.2)) :=
    (measurable_totalIntensity H coefficient hazard hhazard).comp measurable_ageFlow
  by_cases hT : 0 ≤ T
  · have hind : StronglyMeasurable (fun pair : (V → ℝ) × ℝ ↦
        Set.indicator (Prod.snd ⁻¹' Set.Ioc (0 : ℝ) T)
          (fun pair : (V → ℝ) × ℝ ↦
            totalIntensity H coefficient hazard (ageFlow pair.1 pair.2)) pair) :=
      hrate.stronglyMeasurable.indicator
        (measurableSet_Ioc.preimage measurable_snd)
    have hint := MeasureTheory.StronglyMeasurable.integral_prod_right'
      (ν := volume) hind
    rw [show (fun age : V → ℝ ↦
        locallyIntegratedIntensity H coefficient hazard age T) =
        fun age ↦ ∫ t, Set.indicator (Set.Ioc (0 : ℝ) T)
          (fun t ↦ totalIntensity H coefficient hazard (ageFlow age t)) t by
      funext age
      rw [locallyIntegratedIntensity, intervalIntegral.integral_of_le hT]
      exact (MeasureTheory.integral_indicator measurableSet_Ioc).symm]
    exact hint.measurable
  · have hT' : T ≤ 0 := le_of_not_ge hT
    have hind : StronglyMeasurable (fun pair : (V → ℝ) × ℝ ↦
        Set.indicator (Prod.snd ⁻¹' Set.Ioc T (0 : ℝ))
          (fun pair : (V → ℝ) × ℝ ↦
            totalIntensity H coefficient hazard (ageFlow pair.1 pair.2)) pair) :=
      hrate.stronglyMeasurable.indicator
        (measurableSet_Ioc.preimage measurable_snd)
    have hint := MeasureTheory.StronglyMeasurable.integral_prod_right'
      (ν := volume) hind
    rw [show (fun age : V → ℝ ↦
        locallyIntegratedIntensity H coefficient hazard age T) =
        fun age ↦ -∫ t, Set.indicator (Set.Ioc T (0 : ℝ))
          (fun t ↦ totalIntensity H coefficient hazard (ageFlow age t)) t by
      funext age
      rw [locallyIntegratedIntensity, intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le hT']
      congr 1
      exact (MeasureTheory.integral_indicator measurableSet_Ioc).symm]
    exact hint.measurable.neg

/-- Local integrability after every restart makes the cumulative intensity a
continuous function of physical time, including across intervals represented
by a shifted restart state. -/
theorem continuous_locallyIntegratedIntensity [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (age : V → ℝ) :
    Continuous (locallyIntegratedIntensity H coefficient hazard age) := by
  apply intervalIntegral.continuous_primitive
  intro a b
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  have hshift := intervalIntegrable_totalIntensity_along_flow
    H coefficient hazard hlocal (ageFlow age a) (b - a) (sub_nonneg.mpr hab)
  have hfun : (fun t => totalIntensity H coefficient hazard
      (ageFlow (ageFlow age a) t)) =
      fun t => totalIntensity H coefficient hazard (ageFlow age (a + t)) := by
    funext t
    rw [ageFlow_add]
  rw [hfun] at hshift
  exact (IntervalIntegrable.comp_add_left_iff
    (f := fun t => totalIntensity H coefficient hazard (ageFlow age t))
    (a := a) (b := b) (c := a)).mp (by simpa using hshift)

/-- The cumulative intensity is jointly measurable in the restart
configuration and elapsed physical time. -/
theorem measurable_locallyIntegratedIntensity [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard) :
    Measurable (fun pair : (V → ℝ) × ℝ ↦
      locallyIntegratedIntensity H coefficient hazard pair.1 pair.2) := by
  have huncurry : Measurable (Function.uncurry
      (fun T : ℝ ↦ fun age : V → ℝ ↦
        locallyIntegratedIntensity H coefficient hazard age T)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun age ↦ continuous_locallyIntegratedIntensity
        H coefficient hazard hlocal age)
      (fun T ↦ measurable_locallyIntegratedIntensity_fixed
        H coefficient hazard hhazardMeasurable T)
  exact huncurry.comp measurable_swap

/-- Nonnegative locally integrable intensities give a cumulative clock that
is monotone on nonnegative physical times. -/
theorem locallyIntegratedIntensity_mono
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (age : V → ℝ) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    locallyIntegratedIntensity H coefficient hazard age S ≤
      locallyIntegratedIntensity H coefficient hazard age T := by
  unfold locallyIntegratedIntensity
  apply intervalIntegral.integral_mono_interval le_rfl hS hST
  · exact ae_of_all _ fun t =>
      totalIntensity_nonneg H coefficient hazard hcoefficient hhazard
        (ageFlow age t)
  · exact intervalIntegrable_totalIntensity_along_flow H coefficient hazard
      hlocal age T (hS.trans hST)

/-- Divergence of a nonnegative locally integrable cumulative clock implies
that its threshold set already contains a nonnegative rational time. -/
theorem exists_nnrat_locallyIntegratedIntensity_ge
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (age : V → ℝ) (clock : ℝ)
    (hdiverges : Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    ∃ q : ℚ≥0,
      clock ≤ locallyIntegratedIntensity H coefficient hazard age q := by
  have heventually : ∀ᶠ T in atTop,
      0 ≤ T ∧ clock ≤ locallyIntegratedIntensity H coefficient hazard age T :=
    (eventually_ge_atTop (0 : ℝ)).and
      (hdiverges.eventually (eventually_ge_atTop clock))
  obtain ⟨T, hT, hclockT⟩ := heventually.exists
  obtain ⟨n, hn⟩ := exists_nat_ge T
  let q : ℚ≥0 := n
  refine ⟨q, hclockT.trans ?_⟩
  have hmono := locallyIntegratedIntensity_mono H coefficient hazard
    hcoefficient hhazard hlocal age hT hn
  simpa [q] using hmono

/-- Hence the canonical rational generalized inverse of every divergent
locally singular segment clock is finite. -/
theorem rationalClockInverse_locallyIntegratedIntensity_ne_top
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (age : V → ℝ) (clock : ℝ)
    (hdiverges : Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    rationalClockInverse
      (fun state T => locallyIntegratedIntensity H coefficient hazard state T)
      age clock ≠ ⊤ :=
  rationalClockInverse_ne_top_of_hit _ age clock
    (exists_nnrat_locallyIntegratedIntensity_ge H coefficient hazard
      hcoefficient hhazard hlocal age clock hdiverges)

/-- The exact locally singular waiting time is a jointly measurable function
of the restart configuration and the exponential threshold. -/
theorem measurable_locallySingularCanonicalClockGap [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    Measurable (fun pair : (V → ℝ) × ℝ =>
      canonicalClockGap
        (locallyIntegratedIntensity H coefficient hazard pair.1) pair.2) := by
  apply measurable_canonicalClockGap_of_rational
  · intro q
    exact measurable_locallyIntegratedIntensity_nnrat
      H coefficient hazard hhazardMeasurable q
  · intro age
    exact continuous_locallyIntegratedIntensity H coefficient hazard hlocal age
  · intro age clock
    by_cases hclock : clock ≤ 0
    · exact ⟨0, le_rfl, by simpa [locallyIntegratedIntensity] using hclock⟩
    · obtain ⟨q, hq⟩ := exists_nnrat_locallyIntegratedIntensity_ge
        H coefficient hazard hcoefficient hhazard hlocal age clock (hdiverges age)
      exact ⟨(q : ℝ), by positivity, hq⟩
  · intro age s hs t ht hst
    exact locallyIntegratedIntensity_mono H coefficient hazard
      hcoefficient hhazard hlocal age hs hst

/-- Deterministic Markov kernel returning both the exact locally singular
waiting time and the deterministic post-flow age configuration. -/
noncomputable def locallySingularGapStateKernel [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    Kernel ((V → ℝ) × ℝ) (ℝ × (V → ℝ)) := by
  let gap : (V → ℝ) × ℝ → ℝ := fun pair =>
    canonicalClockGap
      (locallyIntegratedIntensity H coefficient hazard pair.1) pair.2
  have hgap : Measurable gap :=
    measurable_locallySingularCanonicalClockGap H coefficient hazard
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  exact Kernel.deterministic
    (fun pair => (gap pair, ageFlow pair.1 (gap pair)))
    (hgap.prodMk (measurable_ageFlow.comp (measurable_fst.prodMk hgap)))

theorem locallySingularGapStateKernel_isMarkov [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    IsMarkovKernel (locallySingularGapStateKernel H coefficient hazard
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges) := by
  unfold locallySingularGapStateKernel
  infer_instance

@[simp] theorem locallySingularGapStateKernel_apply [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (age : V → ℝ) (clock : ℝ) :
    locallySingularGapStateKernel H coefficient hazard hhazardMeasurable
      hcoefficient hhazard hlocal hdiverges (age, clock) =
      Measure.dirac
        (canonicalClockGap
          (locallyIntegratedIntensity H coefficient hazard age) clock,
        ageFlow age (canonicalClockGap
          (locallyIntegratedIntensity H coefficient hazard age) clock)) := by
  rfl

/-- Mapping away the sampled input of a deterministic conditional kernel is
the ordinary pushforward of the sampling law. -/
theorem map_snd_compProd_deterministic_apply
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (κ : Kernel α β) [IsSFiniteKernel κ]
    (f : α × β → γ) (hf : Measurable f) (x : α) :
    ((Kernel.compProd κ (Kernel.deterministic f hf)).map Prod.snd) x =
      (κ x).map (fun b => f (x, b)) := by
  ext s hs
  rw [Kernel.map_apply' _ measurable_snd x hs]
  rw [Kernel.compProd_deterministic_apply hf (measurable_snd hs) κ x]
  rw [Measure.map_apply (by fun_prop : Measurable (fun b => f (x, b))) hs]
  rfl

/-- One complete locally singular deterministic segment, now driven by an
actual unit-exponential clock.  The kernel returns its physical duration and
the corresponding pre-reset age configuration. -/
noncomputable def locallySingularSegmentKernel [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    Kernel (V → ℝ) (ℝ × (V → ℝ)) :=
  (Kernel.compProd (Kernel.const (V → ℝ) (expMeasure 1))
    (locallySingularGapStateKernel H coefficient hazard hhazardMeasurable
      hcoefficient hhazard hlocal hdiverges)).map Prod.snd

theorem locallySingularSegmentKernel_isMarkov [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    IsMarkovKernel (locallySingularSegmentKernel H coefficient hazard
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges) := by
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsMarkovKernel
      (locallySingularGapStateKernel H coefficient hazard hhazardMeasurable
        hcoefficient hhazard hlocal hdiverges) :=
    locallySingularGapStateKernel_isMarkov H coefficient hazard
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  unfold locallySingularSegmentKernel
  apply Kernel.IsMarkovKernel.map _ measurable_snd

/-- Explicit law of one locally singular segment: it is the pushforward of a
unit-exponential clock through the exact time-change and deterministic flow. -/
theorem locallySingularSegmentKernel_apply [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (age : V → ℝ) :
    locallySingularSegmentKernel H coefficient hazard hhazardMeasurable
      hcoefficient hhazard hlocal hdiverges age =
      (expMeasure 1).map (fun clock =>
        (canonicalClockGap
          (locallyIntegratedIntensity H coefficient hazard age) clock,
        ageFlow age (canonicalClockGap
          (locallyIntegratedIntensity H coefficient hazard age) clock))) := by
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  unfold locallySingularSegmentKernel locallySingularGapStateKernel
  apply map_snd_compProd_deterministic_apply

/-- Exact locally singular waiting times are nonnegative almost surely. -/
theorem ae_locallySingularSegmentKernel_gap_nonneg [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (age : V → ℝ) :
    ∀ᵐ output ∂locallySingularSegmentKernel H coefficient hazard
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges age,
      0 ≤ output.1 := by
  let cumulative := locallyIntegratedIntensity H coefficient hazard age
  let gap : ℝ → ℝ := fun clock ↦ canonicalClockGap cumulative clock
  let output : ℝ → ℝ × (V → ℝ) := fun clock ↦
    (gap clock, ageFlow age (gap clock))
  have hgapMeas : Measurable gap := by
    exact (measurable_locallySingularCanonicalClockGap H coefficient hazard
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges).comp
        (measurable_const.prodMk measurable_id)
  have houtput : Measurable output :=
    hgapMeas.prodMk (measurable_ageFlow.comp
      (measurable_const.prodMk hgapMeas))
  have hcontinuous : Continuous cumulative :=
    continuous_locallyIntegratedIntensity H coefficient hazard hlocal age
  have hnonempty (clock : ℝ) :
      {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative t}.Nonempty := by
    have heventually : ∀ᶠ T in atTop,
        0 ≤ T ∧ clock ≤ cumulative T :=
      (eventually_ge_atTop (0 : ℝ)).and
        ((hdiverges age).eventually (eventually_ge_atTop clock))
    exact heventually.exists
  rw [locallySingularSegmentKernel_apply]
  apply (ae_map_iff houtput.aemeasurable
    (measurableSet_le measurable_const measurable_fst)).2
  exact ae_of_all _ fun clock ↦
    (canonicalClockGap_mem_threshold cumulative clock hcontinuous
      (hnonempty clock)).1

/-- The latent unit-exponential threshold is exactly recoverable from a
realized segment: integrate the intensity over its observed physical gap. -/
theorem locallySingularSegmentKernel_integratedClock_map [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (age : V → ℝ) :
    (locallySingularSegmentKernel H coefficient hazard hhazardMeasurable
      hcoefficient hhazard hlocal hdiverges age).map
        (fun output =>
          locallyIntegratedIntensity H coefficient hazard age output.1) =
      expMeasure 1 := by
  let cumulative := locallyIntegratedIntensity H coefficient hazard age
  let gap : ℝ → ℝ := fun clock => canonicalClockGap cumulative clock
  let output : ℝ → ℝ × (V → ℝ) := fun clock =>
    (gap clock, ageFlow age (gap clock))
  have hcumulative : Measurable cumulative :=
    (continuous_locallyIntegratedIntensity H coefficient hazard hlocal age).measurable
  have hcumulativeContinuous : Continuous cumulative :=
    continuous_locallyIntegratedIntensity H coefficient hazard hlocal age
  have hcumulativeZero : cumulative 0 = 0 := by
    simp [cumulative, locallyIntegratedIntensity]
  have hthreshold (clock : ℝ) :
      {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative t}.Nonempty := by
    have heventually : ∀ᶠ T in atTop, 0 ≤ T ∧ clock ≤ cumulative T :=
      (eventually_ge_atTop (0 : ℝ)).and
        ((hdiverges age).eventually (eventually_ge_atTop clock))
    obtain ⟨T, hT⟩ := heventually.exists
    exact ⟨T, hT⟩
  have hgap : Measurable gap := by
    exact (measurable_locallySingularCanonicalClockGap H coefficient hazard
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges).comp
        (measurable_const.prodMk measurable_id)
  have houtput : Measurable output :=
    hgap.prodMk (measurable_ageFlow.comp (measurable_const.prodMk hgap))
  rw [locallySingularSegmentKernel_apply]
  change Measure.map (cumulative ∘ Prod.fst)
    (Measure.map output (expMeasure 1)) = expMeasure 1
  rw [Measure.map_map (hcumulative.comp measurable_fst) houtput]
  calc
    (expMeasure 1).map
        ((fun out : ℝ × (V → ℝ) => cumulative out.1) ∘ output) =
        (expMeasure 1).map id := by
      apply Measure.map_congr
      filter_upwards [ae_expMeasure_pos 1 zero_lt_one] with clock hclock
      simp only [Function.comp_apply, id_eq, output, gap]
      exact canonicalClockGap_spec cumulative clock hcumulativeContinuous
        hcumulativeZero hclock.le (hthreshold clock)
    _ = expMeasure 1 := Measure.map_id

/-- The probability that one locally singular segment survives beyond `T`
is exactly the manuscript's integrated-hazard survival law. -/
theorem locallySingularSegmentKernel_survival [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (age : V → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    (locallySingularSegmentKernel H coefficient hazard hhazardMeasurable
      hcoefficient hhazard hlocal hdiverges age).real
        {out | T < out.1} =
      Real.exp (-locallyIntegratedIntensity H coefficient hazard age T) := by
  let cumulative := locallyIntegratedIntensity H coefficient hazard age
  let gap : ℝ → ℝ := fun clock => canonicalClockGap cumulative clock
  let output : ℝ → ℝ × (V → ℝ) := fun clock =>
    (gap clock, ageFlow age (gap clock))
  have hgap : Measurable gap := by
    exact (measurable_locallySingularCanonicalClockGap H coefficient hazard
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges).comp
        (measurable_const.prodMk measurable_id)
  have houtput : Measurable output := by
    exact hgap.prodMk (measurable_ageFlow.comp (measurable_const.prodMk hgap))
  have hevent : MeasurableSet {out : ℝ × (V → ℝ) | T < out.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hcontinuous : Continuous cumulative :=
    continuous_locallyIntegratedIntensity H coefficient hazard hlocal age
  have hmono : MonotoneOn cumulative (Set.Ici 0) := by
    intro s hs t ht hst
    exact locallyIntegratedIntensity_mono H coefficient hazard hcoefficient
      hhazard hlocal age hs hst
  have hnonempty : ∀ clock : ℝ,
      {t : ℝ | 0 ≤ t ∧ clock ≤ cumulative t}.Nonempty := by
    intro clock
    by_cases hclock : clock ≤ 0
    · exact ⟨0, le_rfl, by
        simpa [cumulative, locallyIntegratedIntensity] using hclock⟩
    · obtain ⟨q, hq⟩ := exists_nnrat_locallyIntegratedIntensity_ge H coefficient
        hazard hcoefficient hhazard hlocal age clock (hdiverges age)
      exact ⟨(q : ℝ), by positivity, hq⟩
  have hpre : output ⁻¹' {out : ℝ × (V → ℝ) | T < out.1} =
      Set.Ioi (cumulative T) := by
    ext clock
    exact canonicalClockGap_gt_iff cumulative clock T hcontinuous
      (hnonempty clock) hmono hT
  rw [locallySingularSegmentKernel_apply]
  rw [Measure.real_def, Measure.map_apply houtput hevent, hpre]
  exact locally_integrable_clock_no_event_probability H coefficient hazard
    hcoefficient hhazard hlocal age T hT

/-- One fully marked locally singular segment.  Its output records the exact
gap, the pre-reset age state, and the selected event edge. -/
noncomputable def locallySingularMarkedSegmentKernel [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    Kernel (V → ℝ) ((ℝ × (V → ℝ)) × (↥H)) := by
  let segments := locallySingularSegmentKernel H coefficient hazard
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let marks := locallySingularEventMarkKernel H coefficient hazard fallback
    hcoefficient hhazard hhazardMeasurable
  let marksAfter : Kernel ((V → ℝ) × (ℝ × (V → ℝ))) (↥H) :=
    marks.comap (fun input => input.2.2) (measurable_snd.comp measurable_snd)
  exact Kernel.compProd segments marksAfter

theorem locallySingularMarkedSegmentKernel_isMarkov [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    IsMarkovKernel (locallySingularMarkedSegmentKernel H coefficient hazard
      fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges) := by
  let segments := locallySingularSegmentKernel H coefficient hazard
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let marks := locallySingularEventMarkKernel H coefficient hazard fallback
    hcoefficient hhazard hhazardMeasurable
  let marksAfter : Kernel ((V → ℝ) × (ℝ × (V → ℝ))) (↥H) :=
    marks.comap (fun input => input.2.2) (measurable_snd.comp measurable_snd)
  letI : IsMarkovKernel segments := locallySingularSegmentKernel_isMarkov
    H coefficient hazard hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel marks := locallySingularEventMarkKernel_isMarkov
    H coefficient hazard fallback hcoefficient hhazard hhazardMeasurable
  letI : IsMarkovKernel marksAfter := by
    unfold marksAfter
    infer_instance
  unfold locallySingularMarkedSegmentKernel
  infer_instance

/-- Adding a conditional event mark preserves the nonnegative physical gap. -/
theorem ae_locallySingularMarkedSegmentKernel_gap_nonneg [Fintype V]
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
    (age : V → ℝ) :
    ∀ᵐ output ∂locallySingularMarkedSegmentKernel H coefficient hazard
        fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges age,
      0 ≤ output.1.1 := by
  let segments := locallySingularSegmentKernel H coefficient hazard
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let marks := locallySingularEventMarkKernel H coefficient hazard fallback
    hcoefficient hhazard hhazardMeasurable
  let marksAfter : Kernel ((V → ℝ) × (ℝ × (V → ℝ))) (↑H) :=
    marks.comap (fun input ↦ input.2.2) (measurable_snd.comp measurable_snd)
  letI : IsMarkovKernel segments := locallySingularSegmentKernel_isMarkov
    H coefficient hazard hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel marks := locallySingularEventMarkKernel_isMarkov
    H coefficient hazard fallback hcoefficient hhazard hhazardMeasurable
  letI : IsMarkovKernel marksAfter := by
    unfold marksAfter
    infer_instance
  unfold locallySingularMarkedSegmentKernel
  apply Kernel.ae_compProd_of_ae_ae
    (measurableSet_le measurable_const
      (measurable_fst.comp measurable_fst))
  filter_upwards [ae_locallySingularSegmentKernel_gap_nonneg H coefficient
      hazard hhazardMeasurable hcoefficient hhazard hlocal hdiverges age]
      with segment hsegment
  exact ae_of_all _ fun _ ↦ hsegment

/-- Adding the conditional event mark does not change the recovered
integrated clock of a segment. -/
theorem locallySingularMarkedSegmentKernel_integratedClock_map [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (age : V → ℝ) :
    (locallySingularMarkedSegmentKernel H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges age).map
        (fun output => locallyIntegratedIntensity H coefficient hazard age
          output.1.1) = expMeasure 1 := by
  let segments := locallySingularSegmentKernel H coefficient hazard
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let marks := locallySingularEventMarkKernel H coefficient hazard fallback
    hcoefficient hhazard hhazardMeasurable
  let marksAfter : Kernel ((V → ℝ) × (ℝ × (V → ℝ))) (↥H) :=
    marks.comap (fun input => input.2.2) (measurable_snd.comp measurable_snd)
  letI : IsMarkovKernel segments := locallySingularSegmentKernel_isMarkov
    H coefficient hazard hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel marks := locallySingularEventMarkKernel_isMarkov
    H coefficient hazard fallback hcoefficient hhazard hhazardMeasurable
  letI : IsMarkovKernel marksAfter := by
    unfold marksAfter
    infer_instance
  let clockOfSegment : (ℝ × (V → ℝ)) → ℝ := fun segment =>
    locallyIntegratedIntensity H coefficient hazard age segment.1
  have hclockMeas : Measurable clockOfSegment :=
    (continuous_locallyIntegratedIntensity H coefficient hazard hlocal age).measurable.comp
      measurable_fst
  unfold locallySingularMarkedSegmentKernel
  change ((Kernel.compProd segments marksAfter) age).map
    (clockOfSegment ∘ Prod.fst) = expMeasure 1
  rw [← Measure.map_map hclockMeas measurable_fst]
  rw [← Kernel.fst_apply, Kernel.fst_compProd]
  exact locallySingularSegmentKernel_integratedClock_map H coefficient hazard
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges age

theorem locallySingularMarkedSegmentKernel_eq_of_total_pos [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback₁ fallback₂ : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (htotal : ∀ age : V → ℝ, 0 < totalIntensity H coefficient hazard age) :
    locallySingularMarkedSegmentKernel H coefficient hazard fallback₁
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges =
      locallySingularMarkedSegmentKernel H coefficient hazard fallback₂
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges := by
  unfold locallySingularMarkedSegmentKernel
  rw [locallySingularEventMarkKernel_eq_of_total_pos H coefficient hazard
    fallback₁ fallback₂ hcoefficient hhazard hhazardMeasurable htotal]

/-- Joint measurability of resetting by a selected finite hyperedge. -/
theorem measurable_resetEdge_subtype [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)] :
    Measurable (fun pair : (V → ℝ) × (↥H) =>
      resetEdge pair.2 pair.1) := by
  apply measurable_pi_iff.mpr
  intro u
  let s : Set (↥H) := {edge | u ∈ (edge : Hyperedge V)}
  have hsmark : MeasurableSet s := (Set.toFinite s).measurableSet
  have hs : MeasurableSet {pair : (V → ℝ) × (↥H) | pair.2 ∈ s} :=
    hsmark.preimage measurable_snd
  rw [show (fun pair : (V → ℝ) × (↥H) => resetEdge pair.2 pair.1 u) =
      fun pair => if pair.2 ∈ s then 0 else pair.1 u by
    funext pair
    simp [resetEdge, s]]
  exact Measurable.piecewise hs measurable_const
    ((measurable_pi_apply u).comp measurable_fst)

/-- One exact locally singular jump: integrate to the exponential threshold,
select a hazard-proportional mark, and apply its simultaneous reset. -/
noncomputable def locallySingularCandidateKernel [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    Kernel (V → ℝ) (ℝ × (V → ℝ)) := by
  let marked := locallySingularMarkedSegmentKernel H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  exact marked.map (fun output =>
    (output.1.1, resetEdge output.2 output.1.2))

theorem locallySingularCandidateKernel_isMarkov [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    IsMarkovKernel (locallySingularCandidateKernel H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges) := by
  let marked := locallySingularMarkedSegmentKernel H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel marked := locallySingularMarkedSegmentKernel_isMarkov
    H coefficient hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  unfold locallySingularCandidateKernel
  apply Kernel.IsMarkovKernel.map
  exact (measurable_fst.comp measurable_fst).prodMk
    (measurable_resetEdge_subtype H |>.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- Applying the selected reset leaves the nonnegative segment duration in
the first coordinate of the candidate output. -/
theorem ae_locallySingularCandidateKernel_gap_nonneg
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
    (age : V → ℝ) :
    ∀ᵐ output ∂locallySingularCandidateKernel H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges age,
      0 ≤ output.1 := by
  let marked := locallySingularMarkedSegmentKernel H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let jumpOutput : ((ℝ × (V → ℝ)) × (↑H)) →
      ℝ × (V → ℝ) := fun output ↦
    (output.1.1, resetEdge output.2 output.1.2)
  have hjumpMeas : Measurable jumpOutput :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_resetEdge_subtype H |>.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  unfold locallySingularCandidateKernel
  rw [Kernel.map_apply marked hjumpMeas age]
  apply (ae_map_iff hjumpMeas.aemeasurable
    (measurableSet_le measurable_const measurable_fst)).2
  exact ae_locallySingularMarkedSegmentKernel_gap_nonneg H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges age

/-- Resetting the selected edge preserves the physical gap, hence also the
recovered exponential threshold. -/
theorem locallySingularCandidateKernel_integratedClock_map
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (age : V → ℝ) :
    (locallySingularCandidateKernel H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges age).map
        (fun output => locallyIntegratedIntensity H coefficient hazard age
          output.1) = expMeasure 1 := by
  let marked := locallySingularMarkedSegmentKernel H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let jumpOutput : ((ℝ × (V → ℝ)) × (↥H)) →
      ℝ × (V → ℝ) := fun output =>
    (output.1.1, resetEdge output.2 output.1.2)
  have hjumpMeas : Measurable jumpOutput :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_resetEdge_subtype H |>.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let clockOfJump : (ℝ × (V → ℝ)) → ℝ := fun output =>
    locallyIntegratedIntensity H coefficient hazard age output.1
  have hclockMeas : Measurable clockOfJump :=
    (continuous_locallyIntegratedIntensity H coefficient hazard hlocal age).measurable.comp
      measurable_fst
  change ((Kernel.map marked jumpOutput) age).map clockOfJump = expMeasure 1
  rw [Kernel.map_apply marked hjumpMeas age]
  rw [Measure.map_map hclockMeas hjumpMeas]
  exact locallySingularMarkedSegmentKernel_integratedClock_map H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges age

theorem locallySingularCandidateKernel_eq_of_total_pos
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback₁ fallback₂ : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (htotal : ∀ age : V → ℝ, 0 < totalIntensity H coefficient hazard age) :
    locallySingularCandidateKernel H coefficient hazard fallback₁
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges =
      locallySingularCandidateKernel H coefficient hazard fallback₂
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges := by
  unfold locallySingularCandidateKernel
  rw [locallySingularMarkedSegmentKernel_eq_of_total_pos H coefficient hazard
    fallback₁ fallback₂ hhazardMeasurable hcoefficient hhazard hlocal
    hdiverges htotal]

/-- Timed one-jump kernel: the new timestamp is the old timestamp plus the
exact locally singular physical waiting time. -/
noncomputable def locallySingularTimedKernel [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    Kernel ((V → ℝ) × ℝ) ((V → ℝ) × ℝ) := by
  let jumps := locallySingularCandidateKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let jumpsFromTimed : Kernel ((V → ℝ) × ℝ) (ℝ × (V → ℝ)) :=
    jumps.comap Prod.fst measurable_fst
  letI : IsMarkovKernel jumps := locallySingularCandidateKernel_isMarkov
    H coefficient hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel jumpsFromTimed := by
    unfold jumpsFromTimed
    infer_instance
  exact Kernel.map
    (Kernel.compProd (Kernel.id : Kernel ((V → ℝ) × ℝ) ((V → ℝ) × ℝ))
      (Kernel.prodMkLeft ((V → ℝ) × ℝ) jumpsFromTimed))
    (fun pair => (pair.2.2, pair.1.2 + pair.2.1))

theorem locallySingularTimedKernel_isMarkov [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    IsMarkovKernel (locallySingularTimedKernel H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges) := by
  let jumps := locallySingularCandidateKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let jumpsFromTimed : Kernel ((V → ℝ) × ℝ) (ℝ × (V → ℝ)) :=
    jumps.comap Prod.fst measurable_fst
  letI : IsMarkovKernel jumps := locallySingularCandidateKernel_isMarkov
    H coefficient hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel jumpsFromTimed := by
    unfold jumpsFromTimed
    infer_instance
  unfold locallySingularTimedKernel
  apply Kernel.IsMarkovKernel.map
  exact (measurable_snd.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_fst).add
      (measurable_fst.comp measurable_snd))

/-- One locally singular transition never decreases its physical timestamp. -/
theorem ae_locallySingularTimedKernel_time_le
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
    (state : (V → ℝ) × ℝ) :
    ∀ᵐ next ∂locallySingularTimedKernel H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges state,
      state.2 ≤ next.2 := by
  let jumps := locallySingularCandidateKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let jumpsFromTimed : Kernel ((V → ℝ) × ℝ) (ℝ × (V → ℝ)) :=
    jumps.comap Prod.fst measurable_fst
  letI : IsMarkovKernel jumps := locallySingularCandidateKernel_isMarkov
    H coefficient hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel jumpsFromTimed := by
    unfold jumpsFromTimed
    infer_instance
  let paired := Kernel.compProd
    (Kernel.id : Kernel ((V → ℝ) × ℝ) ((V → ℝ) × ℝ))
    (Kernel.prodMkLeft ((V → ℝ) × ℝ) jumpsFromTimed)
  let timedOutput : (((V → ℝ) × ℝ) × (ℝ × (V → ℝ))) →
      ((V → ℝ) × ℝ) := fun pair ↦
    (pair.2.2, pair.1.2 + pair.2.1)
  have htimedOutput : Measurable timedOutput :=
    (measurable_snd.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_fst).add
        (measurable_fst.comp measurable_snd))
  change ∀ᵐ next ∂(Kernel.map paired timedOutput) state,
    state.2 ≤ next.2
  rw [Kernel.map_apply paired htimedOutput state]
  apply (ae_map_iff htimedOutput.aemeasurable
    (measurableSet_le measurable_const measurable_snd)).2
  apply Kernel.ae_compProd_of_ae_ae
    (measurableSet_le measurable_const
      ((measurable_snd.comp measurable_fst).add
        (measurable_fst.comp measurable_snd)))
  have hstate : ∀ᵐ first ∂
      (Kernel.id : Kernel ((V → ℝ) × ℝ) ((V → ℝ) × ℝ)) state,
      first = state := by
    rw [Kernel.id_apply]
    exact (ae_dirac_iff (measurableSet_singleton state)).2 rfl
  filter_upwards [hstate] with first hfirst
  subst first
  change ∀ᵐ jump ∂jumps state.1, state.2 ≤ state.2 + jump.1
  filter_upwards [ae_locallySingularCandidateKernel_gap_nonneg H coefficient
      hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
      state.1] with jump hjump
  linarith

/-- Every timed transition carries a recovered unit-exponential integrated
clock, even though its physical waiting time is state dependent. -/
theorem locallySingularTimedKernel_integratedClock_map
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (state : (V → ℝ) × ℝ) :
    (locallySingularTimedKernel H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges state).map
        (fun next => locallyIntegratedIntensity H coefficient hazard state.1
          (next.2 - state.2)) = expMeasure 1 := by
  let jumps := locallySingularCandidateKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let jumpsFromTimed : Kernel ((V → ℝ) × ℝ) (ℝ × (V → ℝ)) :=
    jumps.comap Prod.fst measurable_fst
  letI : IsMarkovKernel jumps := locallySingularCandidateKernel_isMarkov
    H coefficient hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel jumpsFromTimed := by
    unfold jumpsFromTimed
    infer_instance
  let paired := Kernel.compProd
    (Kernel.id : Kernel ((V → ℝ) × ℝ) ((V → ℝ) × ℝ))
    (Kernel.prodMkLeft ((V → ℝ) × ℝ) jumpsFromTimed)
  let timedOutput : (((V → ℝ) × ℝ) × (ℝ × (V → ℝ))) →
      ((V → ℝ) × ℝ) := fun pair =>
    (pair.2.2, pair.1.2 + pair.2.1)
  have htimedOutput : Measurable timedOutput :=
    (measurable_snd.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_fst).add
        (measurable_fst.comp measurable_snd))
  let clockOfNext : ((V → ℝ) × ℝ) → ℝ := fun next =>
    locallyIntegratedIntensity H coefficient hazard state.1
      (next.2 - state.2)
  have hclockNext : Measurable clockOfNext :=
    (continuous_locallyIntegratedIntensity H coefficient hazard hlocal state.1).measurable.comp
      (measurable_snd.sub measurable_const)
  let clockOfJump : (ℝ × (V → ℝ)) → ℝ := fun jump =>
    locallyIntegratedIntensity H coefficient hazard state.1 jump.1
  have hclockJump : Measurable clockOfJump :=
    (continuous_locallyIntegratedIntensity H coefficient hazard hlocal state.1).measurable.comp
      measurable_fst
  change ((Kernel.map paired timedOutput) state).map clockOfNext = expMeasure 1
  rw [Kernel.map_apply paired htimedOutput state]
  rw [Measure.map_map hclockNext htimedOutput]
  have hfirst : ∀ᵐ pair ∂(paired state), pair.1 = state := by
    apply (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_singleton state)).1
    change ∀ᵐ first ∂(paired state).map Prod.fst, first = state
    rw [← Kernel.fst_apply, Kernel.fst_compProd, Kernel.id_apply]
    exact (ae_dirac_iff (measurableSet_singleton state)).2 rfl
  have hfunctions : (clockOfNext ∘ timedOutput) =ᵐ[paired state]
      (clockOfJump ∘ Prod.snd) := hfirst.mono fun pair hpair => by
    change locallyIntegratedIntensity H coefficient hazard state.1
        (pair.1.2 + pair.2.1 - state.2) =
      locallyIntegratedIntensity H coefficient hazard state.1 pair.2.1
    rw [hpair]
    simp
  rw [Measure.map_congr hfunctions]
  rw [← Measure.map_map hclockJump measurable_snd]
  rw [← Kernel.snd_apply, Kernel.snd_compProd_prodMkLeft]
  rw [Kernel.comp_id]
  change (jumps state.1).map clockOfJump = expMeasure 1
  exact locallySingularCandidateKernel_integratedClock_map H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges state.1

theorem locallySingularTimedKernel_eq_of_total_pos
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback₁ fallback₂ : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (htotal : ∀ age : V → ℝ, 0 < totalIntensity H coefficient hazard age) :
    locallySingularTimedKernel H coefficient hazard fallback₁
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges =
      locallySingularTimedKernel H coefficient hazard fallback₂
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges := by
  unfold locallySingularTimedKernel
  rw [locallySingularCandidateKernel_eq_of_total_pos H coefficient hazard
    fallback₁ fallback₂ hhazardMeasurable hcoefficient hhazard hlocal
    hdiverges htotal]

/-- Full recursively restarted post-jump trajectory law obtained from the
timed kernel by Ionescu--Tulcea. -/
noncomputable def locallySingularTrajectoryMeasure [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (initial : V → ℝ) : Measure (ℕ → ((V → ℝ) × ℝ)) := by
  let K := locallySingularTimedKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel K := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  exact homogeneousTrajectoryMeasure K (initial, 0)

theorem locallySingularTrajectoryMeasure_isProbability
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (initial : V → ℝ) :
    IsProbabilityMeasure (locallySingularTrajectoryMeasure H coefficient hazard
      fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial) := by
  let K := locallySingularTimedKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel K := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  unfold locallySingularTrajectoryMeasure
  exact homogeneousTrajectoryMeasure_isProbability K (initial, 0)

noncomputable instance instIsProbabilityMeasureLocallySingularTrajectory
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (initial : V → ℝ) :
    IsProbabilityMeasure (locallySingularTrajectoryMeasure H coefficient hazard
      fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial) :=
  locallySingularTrajectoryMeasure_isProbability H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial

/-- Integrated hazard accumulated between two successive timed states. -/
noncomputable def locallySingularTransitionClock
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (state next : (V → ℝ) × ℝ) : ℝ :=
  locallyIntegratedIntensity H coefficient hazard state.1
    (next.2 - state.2)

theorem measurable_locallySingularTransitionClock [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard) :
    Measurable (Function.uncurry
      (locallySingularTransitionClock H coefficient hazard)) := by
  exact (measurable_locallyIntegratedIntensity H coefficient hazard
    hhazardMeasurable hlocal).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_snd).sub
          (measurable_snd.comp measurable_fst)))

/-- Recovered integrated clocks along a complete timed trajectory. -/
noncomputable def locallySingularTrajectoryClock
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (path : ℕ → ((V → ℝ) × ℝ)) (n : ℕ) : ℝ :=
  locallySingularTransitionClock H coefficient hazard (path n) (path (n + 1))

theorem measurable_locallySingularTrajectoryClock [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard) :
    Measurable (locallySingularTrajectoryClock H coefficient hazard) := by
  have htransition := measurable_locallySingularTransitionClock H coefficient
    hazard hhazardMeasurable hlocal
  exact measurable_pi_iff.2 fun n ↦ by
    simpa [locallySingularTrajectoryClock, transitionObservable]
      using measurable_transitionObservable
        (locallySingularTransitionClock H coefficient hazard) htransition n

/-- The entire sequence of recovered integrated clocks in the recursively
restarted process is an independent product of unit exponential laws. -/
theorem locallySingularTrajectory_clock_law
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
    (locallySingularTrajectoryMeasure H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial).map
        (locallySingularTrajectoryClock H coefficient hazard) =
      Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) := by
  let K := locallySingularTimedKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel K := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  change (homogeneousTrajectoryMeasure K (initial, 0)).map
      (locallySingularTrajectoryClock H coefficient hazard) = _
  simpa [locallySingularTrajectoryClock, transitionObservable,
    locallySingularTransitionClock] using
    (homogeneousTrajectoryMeasure_transition_law K (initial, 0)
      (locallySingularTransitionClock H coefficient hazard)
      (measurable_locallySingularTransitionClock H coefficient hazard
        hhazardMeasurable hlocal)
      (expMeasure 1)
      (locallySingularTimedKernel_integratedClock_map H coefficient hazard
        fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges))

/-- Every adjacent pair in the locally singular trajectory has a
nondecreasing physical timestamp. -/
theorem ae_locallySingularTrajectory_time_le_succ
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
    (initial : V → ℝ) (n : ℕ) :
    ∀ᵐ path ∂locallySingularTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial,
      (path n).2 ≤ (path (n + 1)).2 := by
  let K := locallySingularTimedKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel K := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  unfold locallySingularTrajectoryMeasure
  exact ae_homogeneousTrajectoryMeasure_step K (initial, 0)
    (fun state next ↦ state.2 ≤ next.2)
    (measurableSet_le (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd))
    (ae_locallySingularTimedKernel_time_le H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges) n

/-- Consequently all physical inter-event gaps in a sampled locally
singular trajectory are nonnegative, simultaneously at every index. -/
theorem ae_locallySingularTrajectory_gap_nonneg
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
    ∀ᵐ path ∂locallySingularTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial,
      ∀ n, 0 ≤ timedTrajectoryGap path n := by
  have hall : ∀ n : ℕ, ∀ᵐ path ∂
      locallySingularTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial,
      (path n).2 ≤ (path (n + 1)).2 := fun n ↦
    ae_locallySingularTrajectory_time_le_succ H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial n
  filter_upwards [ae_all_iff.2 hall] with path hpath
  intro n
  exact sub_nonneg.2 (hpath n)

set_option maxHeartbeats 3200000 in
/-- The exact locally singular physical timestamps are in fact strictly
increasing almost surely.  Positivity is transferred from the independent
unit-exponential integrated clocks: a zero physical gap would accumulate
zero integrated intensity and hence force the corresponding exponential
clock to vanish. -/
theorem ae_locallySingularTrajectory_time_strictMono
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
    ∀ᵐ path ∂locallySingularTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial,
      StrictMono (fun n => (path n).2) := by
  let μ := locallySingularTrajectoryMeasure H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  let clockMap := locallySingularTrajectoryClock H coefficient hazard
  have hclockMeasurable : Measurable clockMap :=
    measurable_locallySingularTrajectoryClock H coefficient hazard
      hhazardMeasurable hlocal
  have hclockLaw : μ.map clockMap =
      Measure.infinitePi (fun _ : ℕ => expMeasure 1) := by
    exact locallySingularTrajectory_clock_law H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  have hq : Measure.QuasiMeasurePreserving clockMap μ
      (Measure.infinitePi (fun _ : ℕ => expMeasure 1)) := by
    rw [← hclockLaw]
    exact hclockMeasurable.quasiMeasurePreserving μ
  have hclockStrict : ∀ᵐ path ∂μ,
      StrictMono (candidateTime (clockMap path)) :=
    hq.ae (ae_exponential_candidateTime_strictMono 1 zero_lt_one)
  have hgap : ∀ᵐ path ∂μ, ∀ n, 0 ≤ timedTrajectoryGap path n := by
    exact ae_locallySingularTrajectory_gap_nonneg H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  filter_upwards [hclockStrict, hgap] with path hstrict hgapPath
  apply strictMono_nat_of_lt_succ
  intro n
  have hclockPos : 0 < clockMap path n := by
    have hs := hstrict (Nat.lt_succ_self n)
    rw [candidateTime_succ] at hs
    linarith
  have hgapNe : timedTrajectoryGap path n ≠ 0 := by
    intro hzero
    have hclockZero : clockMap path n = 0 := by
      change (path (n + 1)).2 - (path n).2 = 0 at hzero
      dsimp [clockMap, locallySingularTrajectoryClock,
        locallySingularTransitionClock]
      rw [hzero]
      simp [locallyIntegratedIntensity]
    exact (ne_of_gt hclockPos) hclockZero
  have hgapPos : 0 < timedTrajectoryGap path n :=
    lt_of_le_of_ne (hgapPath n) (Ne.symm hgapNe)
  exact sub_pos.mp hgapPos

/-! ## Real-time interpolation of the locally singular skeleton -/

/-- Countable piecewise-flow interpolation of a locally singular timed
trajectory.  On every regular non-explosive path exactly one summand is
active at each nonnegative physical time. -/
noncomputable def locallySingularRealTimeAge
    (path : ℕ → ((V → ℝ) × ℝ)) (time : ℝ) (u : V) : ℝ :=
  ∑' n : ℕ,
    if (path n).2 ≤ time ∧ time < (path (n + 1)).2 then
      ageFlow (path n).1 (time - (path n).2) u
    else 0

theorem measurable_locallySingularRealTimeAge [Fintype V] (u : V) :
    Measurable (fun pair : (ℕ → ((V → ℝ) × ℝ)) × ℝ =>
      locallySingularRealTimeAge pair.1 pair.2 u) := by
  unfold locallySingularRealTimeAge
  apply Measurable.tsum
  intro n
  have hstate : Measurable
      (fun pair : (ℕ → ((V → ℝ) × ℝ)) × ℝ => pair.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  have hnext : Measurable
      (fun pair : (ℕ → ((V → ℝ) × ℝ)) × ℝ => pair.1 (n + 1)) :=
    (measurable_pi_apply (n + 1)).comp measurable_fst
  have hset : MeasurableSet
      {pair : (ℕ → ((V → ℝ) × ℝ)) × ℝ |
        (pair.1 n).2 ≤ pair.2 ∧ pair.2 < (pair.1 (n + 1)).2} :=
    (measurableSet_le hstate.snd measurable_snd).inter
      (measurableSet_lt measurable_snd hnext.snd)
  apply Measurable.ite hset
  · unfold ageFlow
    exact ((measurable_pi_apply u).comp hstate.fst).add
      (measurable_snd.sub hstate.snd)
  · exact measurable_const

theorem measurable_locallySingularRealTimeAge_fixed [Fintype V]
    (time : ℝ) (u : V) :
    Measurable (fun path : ℕ → ((V → ℝ) × ℝ) =>
      locallySingularRealTimeAge path time u) :=
  (measurable_locallySingularRealTimeAge u).comp
    (measurable_id.prodMk measurable_const)

/-- The complete real-indexed locally singular age path. -/
noncomputable def locallySingularRealTimeTrajectory
    (path : ℕ → ((V → ℝ) × ℝ)) : ℝ → V → ℝ :=
  fun time u => locallySingularRealTimeAge path time u

theorem measurable_locallySingularRealTimeTrajectory [Fintype V] :
    Measurable (locallySingularRealTimeTrajectory (V := V)) := by
  apply measurable_pi_iff.2
  intro time
  apply measurable_pi_iff.2
  intro u
  exact measurable_locallySingularRealTimeAge_fixed time u

/-- Probability law of the complete real-time interpolation of the exact
locally singular finite PDMP. -/
noncomputable def locallySingularRealTimeTrajectoryMeasure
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
    (initial : V → ℝ) : Measure (ℝ → V → ℝ) :=
  (locallySingularTrajectoryMeasure H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial).map
      locallySingularRealTimeTrajectory

theorem locallySingularRealTimeTrajectoryMeasure_isProbability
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
    IsProbabilityMeasure
      (locallySingularRealTimeTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial) := by
  unfold locallySingularRealTimeTrajectoryMeasure
  letI := locallySingularTrajectoryMeasure_isProbability H coefficient hazard
    fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  exact Measure.isProbabilityMeasure_map
    measurable_locallySingularRealTimeTrajectory.aemeasurable

/-- On an interval between consecutive exact jump times, the real-time
interpolation is the deterministic age flow from the preceding post-jump
state. -/
theorem locallySingularRealTimeAge_eq_between
    (path : ℕ → ((V → ℝ) × ℝ))
    (hstrict : StrictMono (fun n => (path n).2))
    (n : ℕ) (time : ℝ) (hlower : (path n).2 ≤ time)
    (hupper : time < (path (n + 1)).2) :
    locallySingularRealTimeAge path time =
      ageFlow (path n).1 (time - (path n).2) := by
  funext u
  unfold locallySingularRealTimeAge
  rw [tsum_eq_single n]
  · simp [hlower, hupper]
  · intro j hjn
    by_cases hj : j < n
    · have htime : (path (j + 1)).2 ≤ (path n).2 :=
        hstrict.monotone (Nat.succ_le_iff.mpr hj)
      simp [not_lt_of_ge (htime.trans hlower)]
    · have hnj : n < j := lt_of_le_of_ne (Nat.le_of_not_gt hj) (Ne.symm hjn)
      have htime : (path (n + 1)).2 ≤ (path j).2 :=
        hstrict.monotone (Nat.succ_le_iff.mpr hnj)
      simp [not_le_of_gt (hupper.trans_le htime)]

/-- Regularity required for a complete physical-time interpolation. -/
def LocallySingularPathRegular
    (path : ℕ → ((V → ℝ) × ℝ)) : Prop :=
  StrictMono (fun n => (path n).2) ∧ (path 0).2 = 0 ∧
    Tendsto (fun n => (path n).2) atTop atTop

theorem LocallySingularPathRegular.exists_interval
    {path : ℕ → ((V → ℝ) × ℝ)}
    (hregular : LocallySingularPathRegular path)
    {time : ℝ} (htime : 0 ≤ time) :
    ∃ n : ℕ, (path n).2 ≤ time ∧ time < (path (n + 1)).2 := by
  have hex : ∃ N : ℕ, time < (path N).2 := by
    obtain ⟨N, hN⟩ := (tendsto_atTop.1 hregular.2.2 (time + 1)).exists
    exact ⟨N, by linarith⟩
  let N := Nat.find hex
  have hN : time < (path N).2 := Nat.find_spec hex
  have hNpos : 0 < N := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, hregular.2.1] at hN
    exact (not_lt_of_ge htime) hN
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
  have hn' : Nat.find hex = n + 1 := by
    simpa [N, Nat.succ_eq_add_one] using hn
  refine ⟨n, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (by omega))
  · simpa [N, hn'] using hN

theorem locallySingularRealTimeAge_eq_interpolatedAge
    (path : ℕ → ((V → ℝ) × ℝ))
    (hregular : LocallySingularPathRegular path)
    {time : ℝ} (htime : 0 ≤ time) :
    locallySingularRealTimeAge path time = interpolatedAge path time := by
  obtain ⟨n, hlower, hupper⟩ := hregular.exists_interval htime
  rw [locallySingularRealTimeAge_eq_between path hregular.1 n time hlower hupper,
    interpolatedAge_between_candidates path hregular.1 n time hlower hupper]


/-- In the positive-total-rate regime, the complete recursively restarted
trajectory law is intrinsic and does not depend on the totalization mark. -/
theorem locallySingularTrajectoryMeasure_eq_of_total_pos
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback₁ fallback₂ : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (htotal : ∀ age : V → ℝ, 0 < totalIntensity H coefficient hazard age)
    (initial : V → ℝ) :
  locallySingularTrajectoryMeasure H coefficient hazard fallback₁
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial =
      locallySingularTrajectoryMeasure H coefficient hazard fallback₂
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial := by
  let K₁ := locallySingularTimedKernel H coefficient hazard fallback₁
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let K₂ := locallySingularTimedKernel H coefficient hazard fallback₂
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel K₁ := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback₁ hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel K₂ := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback₂ hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  have hK : K₁ = K₂ := locallySingularTimedKernel_eq_of_total_pos H coefficient hazard
    fallback₁ fallback₂ hhazardMeasurable hcoefficient hhazard hlocal
    hdiverges htotal
  exact homogeneousTrajectoryMeasure_congr K₁ K₂ hK (initial, 0)

/-- At every deterministic jump index, the regular conditional law of the
next timed state given the complete finite history is precisely the constructed
locally singular history kernel. -/
theorem condDistrib_locallySingularTrajectoryMeasure
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (↥H)]
    [MeasurableSingletonClass (↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (fallback : ↥H)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (initial : V → ℝ) (n : ℕ) :
    let K := locallySingularTimedKernel H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges
    condDistrib (fun path : ℕ → ((V → ℝ) × ℝ) => path (n + 1))
        (Preorder.frestrictLe n)
        (locallySingularTrajectoryMeasure H coefficient hazard fallback
          hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial) =ᵐ[
      (locallySingularTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial).map
          (Preorder.frestrictLe n)]
      homogeneousHistoryKernel K n := by
  dsimp only
  let K := locallySingularTimedKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  letI : IsMarkovKernel K := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  unfold locallySingularTrajectoryMeasure
  exact condDistrib_homogeneousTrajectoryMeasure K (initial, 0) n

/-- If the cumulative intensity of a restarted deterministic segment is
continuous and diverges, every nonnegative exponential threshold is reached
at some finite nonnegative physical waiting time. -/
theorem exists_locallySingular_gap
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (age : V → ℝ) (clock : ℝ) (hclock : 0 ≤ clock)
    (hdiverges : Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    ∃ gap : ℝ, 0 ≤ gap ∧
      locallyIntegratedIntensity H coefficient hazard age gap = clock := by
  have heventually : ∀ᶠ T in atTop,
      0 ≤ T ∧ clock ≤ locallyIntegratedIntensity H coefficient hazard age T :=
    (eventually_ge_atTop (0 : ℝ)).and
      (hdiverges.eventually (eventually_ge_atTop clock))
  obtain ⟨T, hT, hclockT⟩ := heventually.exists
  have hcontinuous : ContinuousOn
      (locallyIntegratedIntensity H coefficient hazard age) (Set.Icc (0 : ℝ) T) := by
    unfold locallyIntegratedIntensity
    have hint := intervalIntegrable_totalIntensity_along_flow
      H coefficient hazard hlocal age T hT
    simpa [Set.uIcc_of_le hT] using
      (intervalIntegral.continuousOn_primitive_interval' hint
        (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 T))
  have hzero : locallyIntegratedIntensity H coefficient hazard age 0 = 0 := by
    simp [locallyIntegratedIntensity]
  have hmem : clock ∈ Set.Icc
      (locallyIntegratedIntensity H coefficient hazard age 0)
      (locallyIntegratedIntensity H coefficient hazard age T) := by
    rw [hzero]
    exact ⟨hclock, hclockT⟩
  obtain ⟨gap, hgap, hgapClock⟩ :=
    intermediate_value_Icc hT hcontinuous hmem
  exact ⟨gap, hgap.1, hgapClock⟩

/-- The measurable canonical gap used by the segment kernel exactly exhausts
its exponential clock, rather than merely crossing it. -/
theorem canonicalClockGap_locallyIntegratedIntensity_spec [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (age : V → ℝ) (clock : ℝ) (hclock : 0 ≤ clock)
    (hdiverges : Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop) :
    locallyIntegratedIntensity H coefficient hazard age
        (canonicalClockGap
          (locallyIntegratedIntensity H coefficient hazard age) clock) =
      clock := by
  have hcontinuous := continuous_locallyIntegratedIntensity
    H coefficient hazard hlocal age
  have hzero : locallyIntegratedIntensity H coefficient hazard age 0 = 0 := by
    simp [locallyIntegratedIntensity]
  obtain ⟨gap, hgap, hgapClock⟩ := exists_locallySingular_gap
    H coefficient hazard hlocal age clock hclock hdiverges
  apply canonicalClockGap_spec
    (locallyIntegratedIntensity H coefficient hazard age) clock
      hcontinuous hzero hclock
  exact ⟨gap, hgap, hgapClock.ge⟩

/-- Exact inversion can be performed simultaneously for every restart index.
The restart ages may depend on the whole preceding construction; only the
segmentwise divergence of their cumulative clocks is used here. -/
theorem exists_locallySingular_gap_sequence
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (ages : ℕ → V → ℝ) (clock : ℕ → ℝ)
    (hclock : ∀ n, 0 ≤ clock n)
    (hdiverges : ∀ n, Tendsto
      (locallyIntegratedIntensity H coefficient hazard (ages n)) atTop atTop) :
    ∃ gap : ℕ → ℝ, ∀ n,
      0 ≤ gap n ∧
      locallyIntegratedIntensity H coefficient hazard (ages n) (gap n) =
        clock n := by
  have hexists : ∀ n, ∃ gap : ℝ, 0 ≤ gap ∧
      locallyIntegratedIntensity H coefficient hazard (ages n) gap = clock n :=
    fun n => exists_locallySingular_gap H coefficient hazard hlocal
      (ages n) (clock n) (hclock n) (hdiverges n)
  choose gap hgap using hexists
  exact ⟨gap, hgap⟩

/-- A canonical (classically selected) inverse of one restarted cumulative
intensity clock. -/
noncomputable def locallySingularSelectedGap
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (age : V → ℝ) (clock : ℝ) (hclock : 0 ≤ clock) : ℝ :=
  Classical.choose (exists_locallySingular_gap H coefficient hazard hlocal
    age clock hclock (hdiverges age))

theorem locallySingularSelectedGap_spec
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (age : V → ℝ) (clock : ℝ) (hclock : 0 ≤ clock) :
    0 ≤ locallySingularSelectedGap H coefficient hazard hlocal hdiverges
        age clock hclock ∧
      locallyIntegratedIntensity H coefficient hazard age
        (locallySingularSelectedGap H coefficient hazard hlocal hdiverges
          age clock hclock) = clock :=
  Classical.choose_spec (exists_locallySingular_gap H coefficient hazard hlocal
    age clock hclock (hdiverges age))

/-- Recursive post-reset age configurations driven by exact integrated clocks
and a supplied sequence of accepted hyperedge marks. -/
noncomputable def locallySingularRestartAges [DecidableEq V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (initial : V → ℝ) (clock : ℕ → ℝ)
    (hclock : ∀ n, 0 ≤ clock n) (marks : ℕ → ↑H) : ℕ → V → ℝ
  | 0 => initial
  | n + 1 =>
      let age := locallySingularRestartAges H coefficient hazard hlocal
        hdiverges initial clock hclock marks n
      let gap := locallySingularSelectedGap H coefficient hazard hlocal
        hdiverges age (clock n) (hclock n)
      resetEdge (marks n) (ageFlow age gap)

/-- Physical inter-event gaps of the recursive locally singular skeleton. -/
noncomputable def locallySingularRecursiveGap [DecidableEq V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (initial : V → ℝ) (clock : ℕ → ℝ)
    (hclock : ∀ n, 0 ≤ clock n) (marks : ℕ → ↑H) (n : ℕ) : ℝ :=
  locallySingularSelectedGap H coefficient hazard hlocal hdiverges
    (locallySingularRestartAges H coefficient hazard hlocal hdiverges
      initial clock hclock marks n) (clock n) (hclock n)

theorem locallySingularRecursiveGap_spec [DecidableEq V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (initial : V → ℝ) (clock : ℕ → ℝ)
    (hclock : ∀ n, 0 ≤ clock n) (marks : ℕ → ↑H) (n : ℕ) :
    0 ≤ locallySingularRecursiveGap H coefficient hazard hlocal hdiverges
        initial clock hclock marks n ∧
      locallyIntegratedIntensity H coefficient hazard
        (locallySingularRestartAges H coefficient hazard hlocal hdiverges
          initial clock hclock marks n)
        (locallySingularRecursiveGap H coefficient hazard hlocal hdiverges
          initial clock hclock marks n) = clock n := by
  exact locallySingularSelectedGap_spec H coefficient hazard hlocal hdiverges
    (locallySingularRestartAges H coefficient hazard hlocal hdiverges
      initial clock hclock marks n) (clock n) (hclock n)

@[simp] theorem locallySingularRestartAges_succ [DecidableEq V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (initial : V → ℝ) (clock : ℕ → ℝ)
    (hclock : ∀ n, 0 ≤ clock n) (marks : ℕ → ↑H) (n : ℕ) :
    locallySingularRestartAges H coefficient hazard hlocal hdiverges initial
        clock hclock marks (n + 1) =
      resetEdge (marks n)
        (ageFlow
          (locallySingularRestartAges H coefficient hazard hlocal hdiverges
            initial clock hclock marks n)
          (locallySingularRecursiveGap H coefficient hazard hlocal hdiverges
            initial clock hclock marks n)) := by
  rfl

/-! ## A concrete pathwise non-explosion criterion -/

/-- Uniform linear control of every restarted cumulative clock.  This still
allows pointwise unbounded and locally singular rates; what is controlled is
their integrated mass on each forward-flow segment. -/
def UniformIntegratedIntensityBound
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (Λ : ℝ) : Prop :=
  ∀ (age : V → ℝ) (T : ℝ), 0 ≤ T →
    locallyIntegratedIntensity H coefficient hazard age T ≤ Λ * T

/-- If a restarted segment must accumulate at least the next clock value
before it jumps, the uniform integrated-intensity bound forces its physical
waiting time to dominate that clock value divided by `Λ`. -/
theorem locallySingular_gap_ge_clock_div
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hbound : UniformIntegratedIntensityBound H coefficient hazard Λ)
    (ages : ℕ → V → ℝ) (clock gap : ℕ → ℝ)
    (hgap : ∀ n, 0 ≤ gap n)
    (hthreshold : ∀ n, clock n ≤
      locallyIntegratedIntensity H coefficient hazard (ages n) (gap n)) :
    ∀ n, clock n / Λ ≤ gap n := by
  intro n
  have hclock : clock n ≤ Λ * gap n :=
    (hthreshold n).trans (hbound (ages n) (gap n) (hgap n))
  exact (div_le_iff₀ hΛ).2 (by simpa [mul_comm] using hclock)

/-- Pathwise non-explosion for a recursively restarted locally singular
finite PDMP.  The proof compares its physical waiting times with any
divergent positive clock sequence, in particular an almost-sure sequence of
independent unit exponentials. -/
theorem locallySingular_candidateTime_tendsto_atTop
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hbound : UniformIntegratedIntensityBound H coefficient hazard Λ)
    (ages : ℕ → V → ℝ) (clock gap : ℕ → ℝ)
    (hgap : ∀ n, 0 ≤ gap n)
    (hthreshold : ∀ n, clock n ≤
      locallyIntegratedIntensity H coefficient hazard (ages n) (gap n))
    (hclockDiverges : Tendsto (candidateTime clock) atTop atTop) :
    Tendsto (candidateTime gap) atTop atTop := by
  have hterm := locallySingular_gap_ge_clock_div H coefficient hazard Λ hΛ
    hbound ages clock gap hgap hthreshold
  refine tendsto_atTop.2 fun b => ?_
  have heventually : ∀ᶠ n in atTop, Λ * b < candidateTime clock n :=
    hclockDiverges.eventually (Ioi_mem_atTop (Λ * b))
  filter_upwards [heventually] with n hn
  have hsum : candidateTime (fun i => clock i / Λ) n ≤ candidateTime gap n := by
    unfold candidateTime
    exact Finset.sum_le_sum fun i _ => hterm i
  have hdiv : candidateTime (fun i => clock i / Λ) n =
      candidateTime clock n / Λ := by
    unfold candidateTime
    rw [Finset.sum_div]
  rw [hdiv] at hsum
  have hb : b < candidateTime clock n / Λ := by
    rw [lt_div_iff₀ hΛ]
    simpa [mul_comm] using hn
  exact (hb.trans_le hsum).le

/-- Consequently only finitely many restarted events occur before every
finite physical horizon. -/
theorem locallySingular_candidateIndicesUpTo_finite
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hbound : UniformIntegratedIntensityBound H coefficient hazard Λ)
    (ages : ℕ → V → ℝ) (clock gap : ℕ → ℝ)
    (hgap : ∀ n, 0 ≤ gap n)
    (hthreshold : ∀ n, clock n ≤
      locallyIntegratedIntensity H coefficient hazard (ages n) (gap n))
    (hclockDiverges : Tendsto (candidateTime clock) atTop atTop) (T : ℝ) :
    (candidateIndicesUpTo gap T).Finite :=
  candidateIndicesUpTo_finite_of_tendsto gap
    (locallySingular_candidateTime_tendsto_atTop H coefficient hazard Λ hΛ
      hbound ages clock gap hgap hthreshold hclockDiverges) T

theorem candidateTime_tendsto_atTop_of_all_indices_finite
    (clock : ℕ → ℝ)
    (hfinite : ∀ T : ℝ, (candidateIndicesUpTo clock T).Finite) :
    Tendsto (candidateTime clock) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hs := hfinite b
  rw [eventually_atTop]
  by_cases he : hs.toFinset.Nonempty
  · refine ⟨(hs.toFinset.max' he).succ, fun n hn => ?_⟩
    have hnnot : n ∉ candidateIndicesUpTo clock b := by
      intro hmem
      exact Nat.not_succ_le_self _
        (hn.trans (hs.toFinset.le_max' n (hs.mem_toFinset.2 hmem)))
    simp only [candidateIndicesUpTo, Set.mem_setOf_eq, not_le] at hnnot
    exact hnnot.le

  · refine ⟨0, fun n _ => ?_⟩
    have hnnot : n ∉ candidateIndicesUpTo clock b := by
      intro hmem
      exact he ⟨n, hs.mem_toFinset.2 hmem⟩
    simp only [candidateIndicesUpTo, Set.mem_setOf_eq, not_le] at hnnot
    exact hnnot.le

/-- Under the uniform integrated-intensity criterion, the exact recursively
selected clock inverses are non-explosive whenever their driving clocks have
divergent partial sums. -/
theorem exists_locallySingular_nonexplosive_gap_sequence
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (Lambda : ℝ) (hLambda : 0 < Lambda)
    (hbound : UniformIntegratedIntensityBound H coefficient hazard Lambda)
    (ages : ℕ → V → ℝ) (clock : ℕ → ℝ)
    (hclock : ∀ n, 0 ≤ clock n)
    (hdiverges : ∀ n, Tendsto
      (locallyIntegratedIntensity H coefficient hazard (ages n)) atTop atTop)
    (hclockSum : Tendsto (candidateTime clock) atTop atTop) :
    ∃ gap : ℕ → ℝ,
      (∀ n, 0 ≤ gap n ∧
        locallyIntegratedIntensity H coefficient hazard (ages n) (gap n) =
          clock n) ∧
      Tendsto (candidateTime gap) atTop atTop ∧
      ∀ T : ℝ, (candidateIndicesUpTo gap T).Finite := by
  obtain ⟨gap, hgap⟩ := exists_locallySingular_gap_sequence
    H coefficient hazard hlocal ages clock hclock hdiverges
  have hthreshold : ∀ n, clock n ≤
      locallyIntegratedIntensity H coefficient hazard (ages n) (gap n) :=
    fun n => (hgap n).2.ge
  have htendsto := locallySingular_candidateTime_tendsto_atTop
    H coefficient hazard Lambda hLambda hbound ages clock gap
      (fun n => (hgap n).1) hthreshold hclockSum
  exact ⟨gap, hgap, htendsto,
    fun T => candidateIndicesUpTo_finite_of_tendsto gap htendsto T⟩

/-- The fully recursive marked skeleton constructed above is non-explosive
under the uniform integrated-intensity criterion. -/
theorem locallySingularRecursiveGap_nonexplosive [DecidableEq V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hlocal : EdgeRatesLocallyIntegrableAlongFlow H coefficient hazard)
    (hdiverges : ∀ age : V → ℝ, Tendsto
      (locallyIntegratedIntensity H coefficient hazard age) atTop atTop)
    (Lambda : ℝ) (hLambda : 0 < Lambda)
    (hbound : UniformIntegratedIntensityBound H coefficient hazard Lambda)
    (initial : V → ℝ) (clock : ℕ → ℝ)
    (hclock : ∀ n, 0 ≤ clock n) (marks : ℕ → ↑H)
    (hclockSum : Tendsto (candidateTime clock) atTop atTop) :
    Tendsto
        (candidateTime (locallySingularRecursiveGap H coefficient hazard hlocal
          hdiverges initial clock hclock marks)) atTop atTop ∧
      ∀ T : ℝ,
        (candidateIndicesUpTo
          (locallySingularRecursiveGap H coefficient hazard hlocal hdiverges
            initial clock hclock marks) T).Finite := by
  let ages := locallySingularRestartAges H coefficient hazard hlocal hdiverges
    initial clock hclock marks
  let gap := locallySingularRecursiveGap H coefficient hazard hlocal hdiverges
    initial clock hclock marks
  have hspec : ∀ n, 0 ≤ gap n ∧
      locallyIntegratedIntensity H coefficient hazard (ages n) (gap n) =
        clock n := by
    intro n
    exact locallySingularRecursiveGap_spec H coefficient hazard hlocal hdiverges
      initial clock hclock marks n
  have htendsto := locallySingular_candidateTime_tendsto_atTop H coefficient
    hazard Lambda hLambda hbound ages clock gap (fun n => (hspec n).1)
      (fun n => (hspec n).2.ge) hclockSum
  exact ⟨htendsto,
    fun T => candidateIndicesUpTo_finite_of_tendsto gap htendsto T⟩

/-- Under the canonical independent unit-exponential clocks, the preceding
criterion gives almost-sure non-explosion for any measurable or nonmeasurable
recursive construction whose realized gaps satisfy the clock threshold. -/
theorem ae_locallySingular_candidateIndicesUpTo_finite
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hbound : UniformIntegratedIntensityBound H coefficient hazard Λ)
    (ages : (ℕ → ℝ) → ℕ → V → ℝ) (gap : (ℕ → ℝ) → ℕ → ℝ)
    (hgap : ∀ clock n, 0 ≤ gap clock n)
    (hthreshold : ∀ clock n, clock n ≤
      locallyIntegratedIntensity H coefficient hazard
        (ages clock n) (gap clock n)) :
    ∀ᵐ clock ∂Measure.infinitePi (fun _ : ℕ => expMeasure 1),
      ∀ T : ℝ, (candidateIndicesUpTo (gap clock) T).Finite := by
  filter_upwards [ae_exponential_candidates_nonexplosive 1 zero_lt_one]
      with clock hclock
  intro T
  exact locallySingular_candidateIndicesUpTo_finite H coefficient hazard Λ hΛ
    hbound (ages clock) clock (gap clock) (hgap clock) (hthreshold clock)
    (candidateTime_tendsto_atTop_of_all_indices_finite clock hclock) T

/-- The constructed recursively restarted locally singular trajectory is
almost surely non-explosive under the uniform integrated-intensity bound.
Unlike the preceding abstract transfer theorem, this statement applies
directly to the Ionescu--Tulcea law and its realized physical timestamps. -/
theorem ae_locallySingularTrajectory_nonexplosive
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
    ∀ᵐ path ∂locallySingularTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial,
      ∀ T : ℝ, (candidateIndicesUpTo (timedTrajectoryGap path) T).Finite := by
  let μ := locallySingularTrajectoryMeasure H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  let clockMap := locallySingularTrajectoryClock H coefficient hazard
  have hclockMeasurable : Measurable clockMap := by
    have htransition := measurable_locallySingularTransitionClock H coefficient
      hazard hhazardMeasurable hlocal
    exact measurable_pi_iff.2 fun n ↦ by
      simpa [clockMap, locallySingularTrajectoryClock, transitionObservable]
        using measurable_transitionObservable
          (locallySingularTransitionClock H coefficient hazard) htransition n
  have hclockLaw : μ.map clockMap =
      Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) := by
    exact locallySingularTrajectory_clock_law H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  have hq : Measure.QuasiMeasurePreserving clockMap μ
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)) := by
    rw [← hclockLaw]
    exact hclockMeasurable.quasiMeasurePreserving μ
  have hclockFinite : ∀ᵐ path ∂μ,
      ∀ T : ℝ, (candidateIndicesUpTo (clockMap path) T).Finite :=
    hq.ae (ae_exponential_candidates_nonexplosive 1 zero_lt_one)
  have hgap : ∀ᵐ path ∂μ, ∀ n, 0 ≤ timedTrajectoryGap path n := by
    exact ae_locallySingularTrajectory_gap_nonneg H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  filter_upwards [hgap, hclockFinite] with path hgapPath hclockPath
  intro T
  exact locallySingular_candidateIndicesUpTo_finite H coefficient hazard Λ hΛ
    hbound (fun n ↦ (path n).1) (clockMap path)
      (timedTrajectoryGap path) hgapPath
      (fun n ↦ by
        simp only [clockMap, locallySingularTrajectoryClock,
          locallySingularTransitionClock, timedTrajectoryGap]
        exact le_rfl)
      (candidateTime_tendsto_atTop_of_all_indices_finite
        (clockMap path) hclockPath) T

set_option maxHeartbeats 1600000 in
/-- Under the concrete integrated-intensity non-explosion criterion, sampled
locally singular paths are regular complete physical-time paths almost
surely: they start at zero, have strict timestamps, and escape every bounded
time interval. -/
theorem ae_locallySingularTrajectory_regular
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
    ∀ᵐ path ∂locallySingularTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial,
      LocallySingularPathRegular path := by
  let K := locallySingularTimedKernel H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  let μ := locallySingularTrajectoryMeasure H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  letI : IsMarkovKernel K := locallySingularTimedKernel_isMarkov H coefficient
    hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges
  have hzeroMap := homogeneousTrajectoryMeasure_map_zero K (initial, 0)
  have hzero : ∀ᵐ path ∂μ, (path 0).2 = 0 := by
    have hstate : ∀ᵐ path ∂μ, path 0 = (initial, 0) := by
      change ∀ᵐ path ∂homogeneousTrajectoryMeasure K (initial, 0),
        path 0 = (initial, 0)
      apply (ae_map_iff
        (f := fun path : ℕ → ((V → ℝ) × ℝ) => path 0)
        (measurable_pi_apply 0).aemeasurable
        (measurableSet_singleton (initial, 0))).1
      change ∀ᵐ state ∂(homogeneousTrajectoryMeasure K (initial, 0)).map
        (fun path => path 0), state = (initial, 0)
      rw [hzeroMap]
      exact (ae_dirac_iff (measurableSet_singleton (initial, 0))).2 rfl
    filter_upwards [hstate] with path hp
    simp [hp]
  have hstrict : ∀ᵐ path ∂μ, StrictMono (fun n => (path n).2) := by
    exact ae_locallySingularTrajectory_time_strictMono H coefficient hazard
      fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  have hfinite : ∀ᵐ path ∂μ,
      ∀ T : ℝ, (candidateIndicesUpTo (timedTrajectoryGap path) T).Finite := by
    exact ae_locallySingularTrajectory_nonexplosive H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges Λ hΛ hbound initial
  filter_upwards [hzero, hstrict, hfinite] with path hz hs hf
  refine ⟨hs, hz, ?_⟩
  have htend : Tendsto (candidateTime (timedTrajectoryGap path)) atTop atTop :=
    candidateTime_tendsto_atTop_of_all_indices_finite _ hf
  have heq : candidateTime (timedTrajectoryGap path) = fun n => (path n).2 := by
    funext n
    rw [candidateTime_timedTrajectoryGap, hz, sub_zero]
  rwa [heq] at htend

/-! ## Packaged locally singular semantics -/

/-- Kernel-checked operational semantics for a finite renewal PDMP with
locally integrable, possibly locally singular hazards.  The process is
specified at its successive jump indices.  Its complete integrated-clock
sequence is an independent product of unit exponential laws, and the
uniform integrated-intensity criterion makes the physical timestamps
non-explosive. -/
structure LocallySingularFinitePDMPSemantics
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
  probability : IsProbabilityMeasure
    (locallySingularTrajectoryMeasure H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial)
  nextState : ∀ n : ℕ,
    let K := locallySingularTimedKernel H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges
    condDistrib (fun path : ℕ → ((V → ℝ) × ℝ) => path (n + 1))
        (Preorder.frestrictLe n)
        (locallySingularTrajectoryMeasure H coefficient hazard fallback
          hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial) =ᵐ[
      (locallySingularTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial).map
          (Preorder.frestrictLe n)]
      homogeneousHistoryKernel K n
  integratedClockLaw :
    (locallySingularTrajectoryMeasure H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial).map
        (locallySingularTrajectoryClock H coefficient hazard) =
      Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  gapsNonnegative : ∀ᵐ path ∂
      locallySingularTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial,
    ∀ n, 0 ≤ timedTrajectoryGap path n
  nonexplosive : ∀ᵐ path ∂
      locallySingularTrajectoryMeasure H coefficient hazard fallback
        hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial,
    ∀ T : ℝ, (candidateIndicesUpTo (timedTrajectoryGap path) T).Finite

/-- Locally integrable finite hazards whose restarted cumulative intensity
diverges and satisfies the uniform integrated-intensity bound admit the
packaged non-explosive jump-index semantics above.  No project-specific
interface or axiom is used. -/
theorem locally_singular_finite_pdmp_semantics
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
    LocallySingularFinitePDMPSemantics H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges Λ hΛ hbound
      initial := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact locallySingularTrajectoryMeasure_isProbability H coefficient hazard
      fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  · intro n
    exact condDistrib_locallySingularTrajectoryMeasure H coefficient hazard
      fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial n
  · exact locallySingularTrajectory_clock_law H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  · exact ae_locallySingularTrajectory_gap_nonneg H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  · exact ae_locallySingularTrajectory_nonexplosive H coefficient hazard
      fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges Λ hΛ
      hbound initial

/-- Packaged real-time strengthening of the locally singular jump-index
semantics.  It includes a probability law on complete real-indexed age paths
and almost-sure regularity of the underlying exact timestamps. -/
structure LocallySingularFinitePDMPRealTimeSemantics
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
  jumpSemantics : LocallySingularFinitePDMPSemantics H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges Λ hΛ hbound initial
  realTimeProbability : IsProbabilityMeasure
    (locallySingularRealTimeTrajectoryMeasure H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial)
  regular : ∀ᵐ path ∂locallySingularTrajectoryMeasure H coefficient hazard
      fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial,
    LocallySingularPathRegular path

/-- Locally integrable hazards satisfying the explicit restarted-clock
divergence and integrated non-explosion criterion admit complete measurable
real-time finite-PDMP semantics. -/
theorem locally_singular_finite_pdmp_real_time_semantics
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
    LocallySingularFinitePDMPRealTimeSemantics H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges Λ hΛ hbound
      initial := by
  refine ⟨locally_singular_finite_pdmp_semantics H coefficient hazard fallback
    hhazardMeasurable hcoefficient hhazard hlocal hdiverges Λ hΛ hbound initial,
    ?_, ?_⟩
  · exact locallySingularRealTimeTrajectoryMeasure_isProbability H coefficient
      hazard fallback hhazardMeasurable hcoefficient hhazard hlocal hdiverges initial
  · exact ae_locallySingularTrajectory_regular H coefficient hazard fallback
      hhazardMeasurable hcoefficient hhazard hlocal hdiverges Λ hΛ hbound initial

end Renewal.FinitePDMP
