import Renewal.FinitePDMPClock

/-!
# Marked finite-PDMP and conditional intensity semantics

The timed candidate kernel in `Renewal.FinitePDMP` deliberately marginalizes
the accept/reject mark.  This module constructs its canonical marked
extension.  A candidate record retains the deterministic pre-reset state, the
accepted edge (or rejection), and the post-reset state.  The extension has the
original timed kernel as its post-state marginal.

The mark is sampled conditionally on the pre-reset state.  Since proposals
arrive at rate `Λ` and an edge is accepted with probability
`edgeIntensity / Λ`, the resulting conditional edge intensity is exactly
the manuscript's multiplicative hyperedge intensity.  This is the bounded
finite-system natural-filtration semantics supplied by Poisson
uniformization.
-/

open scoped ENNReal MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory Set Filter

namespace Renewal.FinitePDMP

variable {V : Type*}

/-- The mark kernel on timed states; the physical time is irrelevant to the
accept/reject decision. -/
noncomputable def boundedUniformizedTimedMarkKernel
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (TimedAgeState V) (Option ↑H) :=
  Kernel.comap
    (boundedUniformizedMarkKernel H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hglobal)
    Prod.fst measurable_fst

theorem boundedUniformizedTimedMarkKernel_isMarkov
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) := by
  unfold boundedUniformizedTimedMarkKernel
  letI : IsMarkovKernel
      (boundedUniformizedMarkKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal) :=
    boundedUniformizedMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  infer_instance

/-- Exact conditional mass of one accepted edge at a proposal. -/
theorem boundedUniformizedTimedMarkKernel_singleton_edge
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) (edge : ↑H) :
    boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal state {some edge} =
      ENNReal.ofReal
        (uniformizedEventProbability coefficient hazard state.1 Λ edge) := by
  unfold boundedUniformizedTimedMarkKernel boundedUniformizedMarkKernel
  rw [Kernel.comap_apply]
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

/-- Multiplying the conditional acceptance probability by the dominating
proposal rate recovers the original hyperedge intensity exactly. -/
theorem boundedUniformized_edge_conditional_intensity
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) (edge : ↑H) :
    Λ * (boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal state {some edge}).toReal =
      edgeIntensity coefficient hazard state.1 edge := by
  rw [boundedUniformizedTimedMarkKernel_singleton_edge H coefficient hazard M Λ
    hΛ hcoefficient hhazard hhazardMeasurable hglobal state edge]
  rw [ENNReal.toReal_ofReal]
  · unfold uniformizedEventProbability
    field_simp
  · exact div_nonneg
      (edgeIntensity_nonneg coefficient hazard hcoefficient
        (fun u a => (hhazard u a).1) state.1 edge)
      hΛ.le

/-- Total conditional probability that a proposal is accepted, expressed as
the finite sum of its edge-mark probabilities. -/
noncomputable def boundedUniformizedAcceptedProbability
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) : ℝ :=
  ∑ edge : ↑H,
    (boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal state {some edge}).toReal

/-- The total accepted-event rate is exactly the sum of the hyperedge
intensities. -/
theorem boundedUniformized_total_conditional_intensity
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    Λ * boundedUniformizedAcceptedProbability H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal state =
      totalIntensity H coefficient hazard state.1 := by
  unfold boundedUniformizedAcceptedProbability
  rw [Finset.mul_sum]
  calc
    ∑ edge : ↑H,
        Λ * (boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
          hcoefficient hhazard hhazardMeasurable hglobal state
          {some edge}).toReal =
        ∑ edge : ↑H, edgeIntensity coefficient hazard state.1 edge := by
      apply Finset.sum_congr rfl
      intro edge _
      exact boundedUniformized_edge_conditional_intensity H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal state edge
    _ = totalIntensity H coefficient hazard state.1 :=
      sum_subtype_edgeIntensity H coefficient hazard state.1

/-- On every deterministic no-jump segment, the cumulative compensator
obtained from the proposal rate times the conditional edge-acceptance
probability is exactly the integrated hyperedge intensity. -/
theorem boundedUniformized_edge_compensator_along_flow
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (age : V → ℝ) (edge : ↑H) (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
        Λ * (boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
          hcoefficient hhazard hhazardMeasurable hglobal
          (ageFlow age t, t) {some edge}).toReal) =
      ∫ t in (0 : ℝ)..T,
        edgeIntensity coefficient hazard (ageFlow age t) edge := by
  apply intervalIntegral.integral_congr
  intro t _
  exact boundedUniformized_edge_conditional_intensity H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal (ageFlow age t, t) edge

/-- Summing the preceding compensators over all marks recovers the manuscript's
integrated total intensity on each no-jump segment. -/
theorem boundedUniformized_total_compensator_along_flow
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (age : V → ℝ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
        Λ * boundedUniformizedAcceptedProbability H coefficient hazard M Λ hΛ
          hcoefficient hhazard hhazardMeasurable hglobal (ageFlow age t, t)) =
      ∫ t in (0 : ℝ)..T,
        totalIntensity H coefficient hazard (ageFlow age t) := by
  apply intervalIntegral.integral_congr
  intro t _
  exact boundedUniformized_total_conditional_intensity H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal (ageFlow age t, t)

/-- A pre-reset state together with the accept/reject mark sampled there. -/
abbrev TimedPreMark (V : Type*) (H : Hypergraph V) :=
  TimedAgeState V × Option ↑H

/-- Measure of the next pre-reset state and its mark, starting from a timed
post-candidate state. -/
noncomputable def boundedUniformizedTimedPreMarkMeasure
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) : Measure (TimedPreMark V H) :=
  exponentialTimedAgeFlowKernel (V := V) Λ state ⊗ₘ
    boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal

noncomputable instance instIsProbabilityMeasureBoundedUniformizedTimedPreMark
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    IsProbabilityMeasure
      (boundedUniformizedTimedPreMarkMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal state) := by
  let flowK := exponentialTimedAgeFlowKernel (V := V) Λ
  let markK := boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel flowK := exponentialTimedAgeFlowKernel_isMarkov Λ hΛ
  letI : IsMarkovKernel markK :=
    boundedUniformizedTimedMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  change IsProbabilityMeasure (flowK state ⊗ₘ markK)
  infer_instance

/-- Given the pre-reset state, the regular conditional law of the mark is
exactly the uniformized state-dependent mark kernel. -/
theorem condDistrib_mark_boundedUniformizedTimedPreMarkMeasure
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    [StandardBorelSpace (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    let μ := boundedUniformizedTimedPreMarkMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal state
    let markK := boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
    condDistrib Prod.snd Prod.fst μ =ᵐ[μ.map Prod.fst] markK := by
  dsimp only
  let flowK := exponentialTimedAgeFlowKernel (V := V) Λ
  let flowμ := flowK state
  let markK := boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel flowK := exponentialTimedAgeFlowKernel_isMarkov Λ hΛ
  letI : IsProbabilityMeasure flowμ := by
    dsimp [flowμ]
    infer_instance
  letI : IsMarkovKernel markK :=
    boundedUniformizedTimedMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsProbabilityMeasure (flowμ ⊗ₘ markK) := by infer_instance
  change condDistrib Prod.snd Prod.fst (flowμ ⊗ₘ markK) =ᵐ[
    (flowμ ⊗ₘ markK).map Prod.fst] markK
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (X := Prod.fst) (Y := Prod.snd) measurable_fst measurable_snd
  rw [show (fun pair : TimedPreMark V H => (pair.1, pair.2)) = id by rfl]
  rw [Measure.map_id]
  rw [show (flowμ ⊗ₘ markK).map Prod.fst = (flowμ ⊗ₘ markK).fst by rfl]
  rw [Measure.fst_compProd]

/-- A complete candidate record stores `(post-reset state, pre-reset state)`
and the proposal mark. -/
abbrev TimedCandidateRecord (V : Type*) (H : Hypergraph V) :=
  (TimedAgeState V × TimedAgeState V) × Option ↑H

def timedCandidateRecordPost {H : Hypergraph V}
    (record : TimedCandidateRecord V H) : TimedAgeState V := record.1.1

def timedCandidateRecordPre {H : Hypergraph V}
    (record : TimedCandidateRecord V H) : TimedAgeState V := record.1.2

def timedCandidateRecordMark {H : Hypergraph V}
    (record : TimedCandidateRecord V H) : Option ↑H := record.2

@[fun_prop] theorem measurable_timedCandidateRecordPost {H : Hypergraph V}
    [MeasurableSpace (Option ↑H)] :
    Measurable (timedCandidateRecordPost : TimedCandidateRecord V H → TimedAgeState V) :=
  measurable_fst.comp measurable_fst

@[fun_prop] theorem measurable_timedCandidateRecordPre {H : Hypergraph V}
    [MeasurableSpace (Option ↑H)] :
    Measurable (timedCandidateRecordPre : TimedCandidateRecord V H → TimedAgeState V) :=
  measurable_snd.comp measurable_fst

@[fun_prop] theorem measurable_timedCandidateRecordMark {H : Hypergraph V}
    [MeasurableSpace (Option ↑H)] :
    Measurable (timedCandidateRecordMark : TimedCandidateRecord V H → Option ↑H) :=
  measurable_snd

/-- Turn a pre-reset state and mark into the corresponding complete record. -/
def timedCandidateRecordOfPreMark
    [DecidableEq V] {H : Hypergraph V} (pair : TimedPreMark V H) :
    TimedCandidateRecord V H :=
  ((timedApplyMark pair.2 pair.1, pair.1), pair.2)

theorem measurable_timedCandidateRecordOfPreMark
    [Fintype V] [DecidableEq V] {H : Hypergraph V}
    [MeasurableSpace (Option ↑H)] [MeasurableSingletonClass (Option ↑H)] :
    Measurable
      (timedCandidateRecordOfPreMark : TimedPreMark V H → TimedCandidateRecord V H) := by
  exact ((measurable_timedApplyMark.prodMk measurable_fst).prodMk measurable_snd)

@[simp] theorem timedCandidateRecordPost_ofPreMark
    [DecidableEq V] {H : Hypergraph V} (pair : TimedPreMark V H) :
    timedCandidateRecordPost (timedCandidateRecordOfPreMark pair) =
      timedApplyMark pair.2 pair.1 := rfl

@[simp] theorem timedCandidateRecordPre_ofPreMark
    [DecidableEq V] {H : Hypergraph V} (pair : TimedPreMark V H) :
    timedCandidateRecordPre (timedCandidateRecordOfPreMark pair) = pair.1 := rfl

@[simp] theorem timedCandidateRecordMark_ofPreMark
    [DecidableEq V] {H : Hypergraph V} (pair : TimedPreMark V H) :
    timedCandidateRecordMark (timedCandidateRecordOfPreMark pair) = pair.2 := rfl

/-- From a post-candidate state, sample the next exponential pre-reset state
and then its state-dependent proposal mark. -/
noncomputable def boundedUniformizedTimedCandidatePreMarkKernel
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (TimedAgeState V) (TimedPreMark V H) :=
  let markK := boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  let preMarkK := Kernel.compProd
    (Kernel.id : Kernel (TimedAgeState V) (TimedAgeState V))
    (Kernel.prodMkLeft (TimedAgeState V) markK)
  Kernel.comp preMarkK (exponentialTimedAgeFlowKernel (V := V) Λ)

theorem boundedUniformizedTimedCandidatePreMarkKernel_isMarkov
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedUniformizedTimedCandidatePreMarkKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) := by
  let markK := boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel markK :=
    boundedUniformizedTimedMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  let preMarkK := Kernel.compProd
    (Kernel.id : Kernel (TimedAgeState V) (TimedAgeState V))
    (Kernel.prodMkLeft (TimedAgeState V) markK)
  letI : IsMarkovKernel preMarkK := by infer_instance
  let flowK := exponentialTimedAgeFlowKernel (V := V) Λ
  letI : IsMarkovKernel flowK := exponentialTimedAgeFlowKernel_isMarkov Λ hΛ
  change IsMarkovKernel (Kernel.comp preMarkK flowK)
  infer_instance

/-- The marked candidate-record kernel. -/
noncomputable def boundedUniformizedTimedCandidateRecordKernel
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (TimedAgeState V) (TimedCandidateRecord V H) :=
  Kernel.map
    (boundedUniformizedTimedCandidatePreMarkKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal)
    timedCandidateRecordOfPreMark

theorem boundedUniformizedTimedCandidateRecordKernel_isMarkov
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedUniformizedTimedCandidateRecordKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) := by
  letI : IsMarkovKernel
      (boundedUniformizedTimedCandidatePreMarkKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) :=
    boundedUniformizedTimedCandidatePreMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  unfold boundedUniformizedTimedCandidateRecordKernel
  exact Kernel.IsMarkovKernel.map _ measurable_timedCandidateRecordOfPreMark

/-- Forgetting the pre-reset state and mark recovers exactly the original
timed candidate transition. -/
theorem boundedUniformizedTimedCandidateRecordKernel_post_map
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    (boundedUniformizedTimedCandidateRecordKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal).map timedCandidateRecordPost =
    boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal := by
  unfold boundedUniformizedTimedCandidateRecordKernel
    boundedUniformizedTimedCandidatePreMarkKernel
    boundedUniformizedTimedCandidateKernel
    boundedUniformizedTimedResetKernel
    boundedUniformizedTimedMarkKernel
  rw [← Kernel.map_comp_right _ measurable_timedCandidateRecordOfPreMark
    measurable_timedCandidateRecordPost]
  rw [show timedCandidateRecordPost ∘
      (timedCandidateRecordOfPreMark : TimedPreMark V H → TimedCandidateRecord V H) =
      fun pair : TimedPreMark V H => timedApplyMark pair.2 pair.1 by rfl]
  rw [Kernel.map_comp]

/-- Marked transition on records, reading only the current post-reset state. -/
noncomputable def boundedUniformizedMarkedRecordTransitionKernel
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (TimedCandidateRecord V H) (TimedCandidateRecord V H) :=
  Kernel.comap
    (boundedUniformizedTimedCandidateRecordKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal)
    timedCandidateRecordPost measurable_timedCandidateRecordPost

theorem boundedUniformizedMarkedRecordTransitionKernel_isMarkov
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) := by
  letI : IsMarkovKernel
      (boundedUniformizedTimedCandidateRecordKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) :=
    boundedUniformizedTimedCandidateRecordKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  unfold boundedUniformizedMarkedRecordTransitionKernel
  infer_instance

/-- The post-state marginal of the marked record transition is the existing
timed candidate kernel, read at the current post-state. -/
theorem boundedUniformizedMarkedRecordTransitionKernel_post_map
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    (boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal).map timedCandidateRecordPost =
    Kernel.comap
      (boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal)
      timedCandidateRecordPost measurable_timedCandidateRecordPost := by
  unfold boundedUniformizedMarkedRecordTransitionKernel
  rw [← Kernel.comap_map_comm _ measurable_timedCandidateRecordPost
    measurable_timedCandidateRecordPost]
  rw [boundedUniformizedTimedCandidateRecordKernel_post_map]

/-- Every marked transition has the same rate-`Λ` exponential timestamp
increment as its unmarked post-state marginal. -/
theorem boundedUniformizedMarkedRecordTransitionKernel_gap_map
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (record : TimedCandidateRecord V H) :
    (boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal record).map
        (fun next => (timedCandidateRecordPost next).2 -
          (timedCandidateRecordPost record).2) = expMeasure Λ := by
  let recordK := boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  let timedK := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  have hpostKernel := boundedUniformizedMarkedRecordTransitionKernel_post_map H coefficient
    hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal
  have hpost : (recordK record).map timedCandidateRecordPost =
      timedK (timedCandidateRecordPost record) := by
    have := congrArg
      (fun kernel : Kernel (TimedCandidateRecord V H) (TimedAgeState V) => kernel record)
      hpostKernel
    rw [← Kernel.map_apply recordK measurable_timedCandidateRecordPost record]
    simpa [recordK, timedK] using this
  calc
    (recordK record).map
        (fun next => (timedCandidateRecordPost next).2 -
          (timedCandidateRecordPost record).2) =
        ((recordK record).map timedCandidateRecordPost).map
          (fun next => next.2 - (timedCandidateRecordPost record).2) := by
      rw [Measure.map_map]
      · rfl
      · fun_prop
      · exact measurable_timedCandidateRecordPost
    _ = (timedK (timedCandidateRecordPost record)).map
          (fun next => next.2 - (timedCandidateRecordPost record).2) := by rw [hpost]
    _ = expMeasure Λ :=
      boundedUniformizedTimedCandidateKernel_gap_map H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal
        (timedCandidateRecordPost record)

/-- Deterministic initial record at physical time zero.  Its mark is a dummy
rejection because no proposal has yet occurred. -/
def initialTimedCandidateRecord {H : Hypergraph V} (initial : V → ℝ) :
    TimedCandidateRecord V H :=
  (((initial, 0), (initial, 0)), none)

/-- Infinite marked candidate-record trajectory. -/
noncomputable def boundedUniformizedMarkedRecordTrajectoryMeasure
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) : Measure (ℕ → TimedCandidateRecord V H) :=
  @homogeneousTrajectoryMeasure (TimedCandidateRecord V H) inferInstance
    (boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal)
    (boundedUniformizedMarkedRecordTransitionKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal)
    (initialTimedCandidateRecord initial)

theorem boundedUniformizedMarkedRecordTrajectoryMeasure_isProbability
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    IsProbabilityMeasure
      (boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal initial) := by
  let K := boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedMarkedRecordTransitionKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  change IsProbabilityMeasure
    (homogeneousTrajectoryMeasure K (initialTimedCandidateRecord initial))
  exact homogeneousTrajectoryMeasure_isProbability K (initialTimedCandidateRecord initial)

noncomputable instance instIsProbabilityMeasureBoundedMarkedRecordTrajectory
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    IsProbabilityMeasure
      (boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal initial) :=
  boundedUniformizedMarkedRecordTrajectoryMeasure_isProbability H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal initial

/-- Inter-proposal gap read from the retained post-reset timestamps. -/
def markedRecordTrajectoryGap {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H) (n : ℕ) : ℝ :=
  (timedCandidateRecordPost (path (n + 1))).2 -
    (timedCandidateRecordPost (path n)).2

theorem measurable_markedRecordTrajectoryGap
    {H : Hypergraph V} [MeasurableSpace (Option ↑H)] (n : ℕ) :
    Measurable
      (fun path : ℕ → TimedCandidateRecord V H => markedRecordTrajectoryGap path n) := by
  unfold markedRecordTrajectoryGap
  fun_prop

/-- The complete proposal-gap sequence remains the independent exponential
product clock under the marked natural-filtration trajectory. -/
theorem boundedUniformizedMarkedRecordTrajectory_gap_law
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    (boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal initial).map
        (fun path n => markedRecordTrajectoryGap path n) =
      Measure.infinitePi (fun _ : ℕ => expMeasure Λ) := by
  let K := boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedMarkedRecordTransitionKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsProbabilityMeasure (expMeasure Λ) := isProbabilityMeasure_expMeasure hΛ
  change (homogeneousTrajectoryMeasure K (initialTimedCandidateRecord initial)).map
      (fun path n => markedRecordTrajectoryGap path n) = _
  simpa [markedRecordTrajectoryGap, transitionObservable] using
    (homogeneousTrajectoryMeasure_transition_law K (initialTimedCandidateRecord initial)
      (fun record next : TimedCandidateRecord V H =>
        (timedCandidateRecordPost next).2 - (timedCandidateRecordPost record).2)
      (by fun_prop) (expMeasure Λ)
      (boundedUniformizedMarkedRecordTransitionKernel_gap_map H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal))

theorem candidateTime_markedRecordTrajectoryGap
    {H : Hypergraph V} (path : ℕ → TimedCandidateRecord V H) (n : ℕ) :
    candidateTime (markedRecordTrajectoryGap path) n =
      (timedCandidateRecordPost (path n)).2 -
        (timedCandidateRecordPost (path 0)).2 := by
  induction n with
  | zero => simp [candidateTime]
  | succ n ih =>
      rw [candidateTime_succ, ih]
      simp only [markedRecordTrajectoryGap]
      ring

def markedCandidateIndicesUpTo {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H) (T : ℝ) : Set ℕ :=
  {n | (timedCandidateRecordPost (path n)).2 ≤ T}

/-- The marked trajectory itself is non-explosive; this is not merely a
property of a separate auxiliary clock. -/
theorem ae_boundedUniformizedMarkedRecordTrajectory_nonexplosive
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    ∀ᵐ path ∂boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial,
      ∀ T : ℝ, (markedCandidateIndicesUpTo path T).Finite := by
  let K := boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedMarkedRecordTransitionKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  let μ := boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal initial
  have hzeroMap := homogeneousTrajectoryMeasure_map_zero K
    (initialTimedCandidateRecord initial)
  have hzero : ∀ᵐ path ∂μ, (timedCandidateRecordPost (path 0)).2 = 0 := by
    have hstate : ∀ᵐ path ∂μ, path 0 = initialTimedCandidateRecord initial := by
      change ∀ᵐ path ∂homogeneousTrajectoryMeasure K
        (initialTimedCandidateRecord initial),
        path 0 = initialTimedCandidateRecord initial
      apply (ae_map_iff
        (f := fun path : ℕ → TimedCandidateRecord V H => path 0)
        (measurable_pi_apply 0).aemeasurable
        (measurableSet_singleton (initialTimedCandidateRecord initial))).1
      change ∀ᵐ state ∂(homogeneousTrajectoryMeasure K
        (initialTimedCandidateRecord initial)).map (fun path => path 0),
        state = initialTimedCandidateRecord initial
      rw [hzeroMap]
      exact (ae_dirac_iff
        (measurableSet_singleton (initialTimedCandidateRecord initial))).2 rfl
    filter_upwards [hstate] with path hp
    rw [hp]
    rfl
  have hgapLaw := boundedUniformizedMarkedRecordTrajectory_gap_law H coefficient hazard
    M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  have hgapMeasurable : Measurable
      (fun path : ℕ → TimedCandidateRecord V H =>
        fun n => markedRecordTrajectoryGap path n) :=
    measurable_pi_iff.2 fun n => measurable_markedRecordTrajectoryGap n
  have hq : Measure.QuasiMeasurePreserving
      (fun path : ℕ → TimedCandidateRecord V H =>
        fun n => markedRecordTrajectoryGap path n)
      μ (Measure.infinitePi (fun _ : ℕ => expMeasure Λ)) := by
    rw [← hgapLaw]
    exact hgapMeasurable.quasiMeasurePreserving μ
  have hfinite := hq.ae (ae_exponential_candidates_nonexplosive Λ hΛ)
  filter_upwards [hzero, hfinite] with path hp hpath
  intro T
  have hset : markedCandidateIndicesUpTo path T =
      candidateIndicesUpTo (markedRecordTrajectoryGap path) T := by
    ext n
    simp only [markedCandidateIndicesUpTo, candidateIndicesUpTo, Set.mem_setOf_eq]
    rw [candidateTime_markedRecordTrajectoryGap, hp, sub_zero]
  rw [hset]
  exact hpath T

/-- Natural-filtration semantics of the full marked trajectory: conditional
on every complete candidate record through `n`, the next record is sampled
from the marked transition kernel at the current post-reset state. -/
theorem condDistrib_boundedUniformizedMarkedRecordTrajectory
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    [StandardBorelSpace (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (n : ℕ) :
    let K := boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
    let μ := boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal initial
    condDistrib (fun path : ℕ → TimedCandidateRecord V H => path (n + 1))
        (Preorder.frestrictLe n) μ =ᵐ[μ.map (Preorder.frestrictLe n)]
      homogeneousHistoryKernel K n := by
  dsimp only
  let K := boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedMarkedRecordTransitionKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  change condDistrib
      (fun path : ℕ → TimedCandidateRecord V H => path (n + 1))
      (Preorder.frestrictLe n)
      (homogeneousTrajectoryMeasure K (initialTimedCandidateRecord initial)) =ᵐ[
        (homogeneousTrajectoryMeasure K (initialTimedCandidateRecord initial)).map
          (Preorder.frestrictLe n)]
      homogeneousHistoryKernel K n
  exact condDistrib_homogeneousTrajectoryMeasure K (initialTimedCandidateRecord initial) n

/-- The predictable edge intensity attached to a candidate record is read
from its pre-reset age vector. -/
def timedCandidateRecordEdgeIntensity
    {H : Hypergraph V} (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (record : TimedCandidateRecord V H)
    (edge : ↑H) : ℝ :=
  edgeIntensity coefficient hazard (timedCandidateRecordPre record).1 edge

/-- Exact conditional-intensity identity along every marked record.  Together
with `condDistrib_boundedUniformizedMarkedRecordTrajectory` and the conditional
mark law, this says that the accepted edge counting process has predictable
rate equal to the original multiplicative hyperedge intensity. -/
theorem boundedUniformizedMarkedRecord_conditional_intensity
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (record : TimedCandidateRecord V H) (edge : ↑H) :
    Λ * (boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal
        (timedCandidateRecordPre record) {some edge}).toReal =
      timedCandidateRecordEdgeIntensity coefficient hazard record edge := by
  exact boundedUniformized_edge_conditional_intensity H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
    (timedCandidateRecordPre record) edge

/-- Candidate indices carrying an accepted occurrence of a fixed edge before
physical horizon `T`. -/
def acceptedEdgeIndicesUpTo {H : Hypergraph V}
    (path : ℕ → TimedCandidateRecord V H) (edge : ↑H) (T : ℝ) : Set ℕ :=
  {n | (timedCandidateRecordPost (path n)).2 ≤ T ∧
    timedCandidateRecordMark (path n) = some edge}

theorem acceptedEdgeIndicesUpTo_finite
    {H : Hypergraph V} (path : ℕ → TimedCandidateRecord V H)
    (edge : ↑H) (T : ℝ)
    (hfinite : {n | (timedCandidateRecordPost (path n)).2 ≤ T}.Finite) :
    (acceptedEdgeIndicesUpTo path edge T).Finite := by
  apply hfinite.subset
  intro n hn
  exact hn.1

/-- Every accepted-edge counting process is locally finite under the marked
trajectory law. -/
theorem ae_acceptedEdgeIndicesUpTo_finite
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    ∀ᵐ path ∂boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial,
      ∀ (edge : ↑H) (T : ℝ), (acceptedEdgeIndicesUpTo path edge T).Finite := by
  filter_upwards [ae_boundedUniformizedMarkedRecordTrajectory_nonexplosive H coefficient
    hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial] with path hpath
  intro edge T
  exact acceptedEdgeIndicesUpTo_finite path edge T (hpath T)

/-! ## Packaged bounded finite-PDMP semantics

The manuscript's well-posedness assumption is more general because it also
allows locally singular, merely locally integrable hazards.  For the bounded
finite model constructed in this development, however, all of the required
probabilistic objects and their operational properties can be packaged
without an interface assumption.
-/

/-- Kernel-checked operational semantics of the bounded finite renewal PDMP.
The fields deliberately retain the marked candidate path: this is the object
with respect to whose natural filtration the conditional law and intensity
identities have been proved. -/
structure BoundedFinitePDMPSemantics
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    [StandardBorelSpace (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) : Prop where
  probability : IsProbabilityMeasure
    (boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal initial)
  nonexplosive : ∀ᵐ path ∂
      boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal initial,
    ∀ T : ℝ, (markedCandidateIndicesUpTo path T).Finite
  nextRecord : ∀ n : ℕ,
    condDistrib (fun path : ℕ → TimedCandidateRecord V H => path (n + 1))
        (Preorder.frestrictLe n)
        (boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard M Λ hΛ
          hcoefficient hhazard hhazardMeasurable hglobal initial) =ᵐ[
      (boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal initial).map
          (Preorder.frestrictLe n)]
      homogeneousHistoryKernel
        (boundedUniformizedMarkedRecordTransitionKernel H coefficient hazard M Λ hΛ
          hcoefficient hhazard hhazardMeasurable hglobal) n
  edgeIntensity : ∀ (record : TimedCandidateRecord V H) (edge : ↑H),
    Λ * (boundedUniformizedTimedMarkKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal
        (timedCandidateRecordPre record) {some edge}).toReal =
      timedCandidateRecordEdgeIntensity coefficient hazard record edge
  acceptedLocallyFinite : ∀ᵐ path ∂
      boundedUniformizedMarkedRecordTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal initial,
    ∀ (edge : ↑H) (T : ℝ), (acceptedEdgeIndicesUpTo path edge T).Finite

/-- Bounded measurable finite hazards admit a concrete non-explosive marked
renewal PDMP with the original multiplicative edge intensities.  No
project-specific axiom or analytic interface is used. -/
theorem bounded_finite_pdmp_semantics
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↑H)]
    [MeasurableSingletonClass (Option ↑H)]
    [StandardBorelSpace (Option ↑H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    BoundedFinitePDMPSemantics H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hglobal initial := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact boundedUniformizedMarkedRecordTrajectoryMeasure_isProbability H coefficient
      hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  · exact ae_boundedUniformizedMarkedRecordTrajectory_nonexplosive H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial
  · intro n
    exact condDistrib_boundedUniformizedMarkedRecordTrajectory H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal initial n
  · intro record edge
    exact boundedUniformizedMarkedRecord_conditional_intensity H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal record edge
  · exact ae_acceptedEdgeIndicesUpTo_finite H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hglobal initial

end Renewal.FinitePDMP
