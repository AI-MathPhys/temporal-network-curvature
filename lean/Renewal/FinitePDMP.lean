import Renewal.Foundations

/-!
# Deterministic finite-PDMP intensity layer

This module formalizes the deterministic flow and the total no-jump
intensity of the finite hypergraph renewal model.  It proves the bounded-
hazard criterion for finite integrated intensity, the first analytic input
to the manuscript's finite-system PDMP construction.
-/

open scoped BigOperators ProbabilityTheory ENNReal
open Finset Set MeasureTheory intervalIntegral Filter ProbabilityTheory Topology

namespace Renewal.FinitePDMP

variable {V : Type*}

/-- Between jumps, every age increases at unit speed. -/
def ageFlow (age : V → ℝ) (t : ℝ) (u : V) : ℝ := age u + t

@[simp] theorem ageFlow_zero (age : V → ℝ) : ageFlow age 0 = age := by
  funext u
  simp [ageFlow]

theorem ageFlow_add (age : V → ℝ) (s t : ℝ) :
    ageFlow (ageFlow age s) t = ageFlow age (s + t) := by
  funext u
  simp [ageFlow, add_assoc]

theorem measurable_ageFlow [Fintype V] :
    Measurable (fun pair : (V → ℝ) × ℝ => ageFlow pair.1 pair.2) := by
  apply measurable_pi_iff.mpr
  intro u
  exact ((measurable_pi_apply u).comp measurable_fst).add measurable_snd

/-- Rate of one hyperedge along an age configuration. -/
def edgeIntensity (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (edge : Hyperedge V) : ℝ :=
  coefficient edge * ∏ u ∈ edge, hazard u (age u)

/-- Total rate of all finite hyperedge clocks. -/
def totalIntensity (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) : ℝ :=
  ∑ edge ∈ H, edgeIntensity coefficient hazard age edge

/-- The explicit uniform total-rate bound supplied by a common hazard bound. -/
def totalIntensityBound (H : Hypergraph V)
    (coefficient : Hyperedge V → ℝ) (M : ℝ) : ℝ :=
  ∑ edge ∈ H, coefficient edge * M ^ edge.card

theorem edgeIntensity_nonneg
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (age : V → ℝ) (edge : Hyperedge V) :
    0 ≤ edgeIntensity coefficient hazard age edge := by
  exact mul_nonneg (hcoefficient edge)
    (Finset.prod_nonneg fun u _ => hhazard u (age u))

theorem totalIntensity_nonneg
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (age : V → ℝ) :
    0 ≤ totalIntensity H coefficient hazard age := by
  exact Finset.sum_nonneg fun edge _ =>
    edgeIntensity_nonneg coefficient hazard hcoefficient hhazard age edge

/-- Bounded vertex hazards give an explicit state-uniform bound on the total
finite hypergraph intensity. -/
theorem totalIntensity_le_bound
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M : ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (age : V → ℝ) :
    totalIntensity H coefficient hazard age ≤
      totalIntensityBound H coefficient M := by
  unfold totalIntensity totalIntensityBound edgeIntensity
  apply Finset.sum_le_sum
  intro edge hedge
  apply mul_le_mul_of_nonneg_left _ (hcoefficient edge)
  calc
    ∏ u ∈ edge, hazard u (age u) ≤ ∏ _u ∈ edge, M := by
      apply Finset.prod_le_prod
      · intro u hu
        exact (hhazard u (age u)).1
      · intro u hu
        exact (hhazard u (age u)).2
    _ = M ^ edge.card := by simp

section Uniformization

theorem measurable_edgeIntensity
    [Fintype V]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hhazard : ∀ u, Measurable (hazard u)) (edge : Hyperedge V) :
    Measurable (fun age : V → ℝ => edgeIntensity coefficient hazard age edge) := by
  unfold edgeIntensity
  apply Measurable.const_mul
  apply Finset.measurable_prod
  intro u hu
  exact (hhazard u).comp (measurable_pi_apply u)

theorem measurable_totalIntensity
    [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (hhazard : ∀ u, Measurable (hazard u)) :
    Measurable (fun age : V → ℝ => totalIntensity H coefficient hazard age) := by
  unfold totalIntensity
  apply Finset.measurable_sum
  intro edge hedge
  exact measurable_edgeIntensity coefficient hazard hhazard edge

/-- At a candidate jump time of a dominating Poisson clock, this is the
probability of accepting a particular hyperedge firing. -/
noncomputable def uniformizedEventProbability
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (age : V → ℝ) (Λ : ℝ) (edge : Hyperedge V) : ℝ :=
  edgeIntensity coefficient hazard age edge / Λ

/-- Probability that a dominating Poisson candidate is rejected. -/
noncomputable def uniformizedIdleProbability
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (Λ : ℝ) : ℝ :=
  1 - totalIntensity H coefficient hazard age / Λ

theorem sum_subtype_edgeIntensity
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) :
    (∑ edge : ↥H, edgeIntensity coefficient hazard age edge) =
      totalIntensity H coefficient hazard age := by
  simpa only [Finset.univ_eq_attach] using
    (Finset.sum_attach H (fun edge => edgeIntensity coefficient hazard age edge))

/-- The finite accepted-edge masses and the rejection mass form an exact
probability vector whenever `Λ` dominates the total statewise intensity. -/
theorem uniformizedProbabilities
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (Λ : ℝ)
    (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hbound : totalIntensity H coefficient hazard age ≤ Λ) :
    (∀ edge : ↥H, 0 ≤ uniformizedEventProbability
        coefficient hazard age Λ edge) ∧
      0 ≤ uniformizedIdleProbability H coefficient hazard age Λ ∧
      uniformizedIdleProbability H coefficient hazard age Λ +
        ∑ edge : ↥H, uniformizedEventProbability
          coefficient hazard age Λ edge = 1 := by
  have htotal0 := totalIntensity_nonneg H coefficient hazard
    hcoefficient hhazard age
  refine ⟨?_, ?_, ?_⟩
  · intro edge
    exact div_nonneg
      (edgeIntensity_nonneg coefficient hazard hcoefficient hhazard age edge) hΛ.le
  · unfold uniformizedIdleProbability
    exact sub_nonneg.mpr ((div_le_one hΛ).2 hbound)
  · unfold uniformizedIdleProbability uniformizedEventProbability
    rw [← Finset.sum_div, sum_subtype_edgeIntensity]
    field_simp
    ring

/-- One finite mark law combines accepted hyperedges (`some edge`) with the
rejected candidate (`none`). -/
noncomputable def uniformizedMarkProbability
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (Λ : ℝ) : Option ↥H → ℝ
  | none => uniformizedIdleProbability H coefficient hazard age Λ
  | some edge => uniformizedEventProbability coefficient hazard age Λ edge

theorem measurable_uniformizedMarkProbability
    [Fintype V]
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (hhazard : ∀ u, Measurable (hazard u))
    (Λ : ℝ) (mark : Option ↥H) :
    Measurable (fun age : V → ℝ =>
      uniformizedMarkProbability H coefficient hazard age Λ mark) := by
  cases mark with
  | none =>
      unfold uniformizedMarkProbability uniformizedIdleProbability
      exact measurable_const.sub
        ((measurable_totalIntensity H coefficient hazard hhazard).div_const Λ)
  | some edge =>
      unfold uniformizedMarkProbability uniformizedEventProbability
      exact (measurable_edgeIntensity coefficient hazard hhazard edge).div_const Λ

theorem uniformizedMarkProbability_nonneg_sum
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (Λ : ℝ)
    (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hbound : totalIntensity H coefficient hazard age ≤ Λ) :
    (∀ mark, 0 ≤ uniformizedMarkProbability H coefficient hazard age Λ mark) ∧
      (∑ mark, uniformizedMarkProbability H coefficient hazard age Λ mark) = 1 := by
  have hprob := uniformizedProbabilities H coefficient hazard age Λ hΛ
    hcoefficient hhazard hbound
  constructor
  · intro mark
    cases mark with
    | none => exact hprob.2.1
    | some edge => exact hprob.1 edge
  · simpa [uniformizedMarkProbability] using hprob.2.2

/-- The normalized finite event-mark vector as an actual probability mass
function.  This is the statewise mark kernel used by Poisson uniformization. -/
noncomputable def uniformizedMarkPMF
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (Λ : ℝ)
    (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hbound : totalIntensity H coefficient hazard age ≤ Λ) :
    PMF (Option ↥H) :=
  PMF.ofFintype
    (fun mark => ENNReal.ofReal
      (uniformizedMarkProbability H coefficient hazard age Λ mark))
    (by
      have hmass := uniformizedMarkProbability_nonneg_sum H coefficient hazard age Λ
        hΛ hcoefficient hhazard hbound
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun mark _ => hmass.1 mark), hmass.2]
      simp)

@[simp] theorem uniformizedMarkPMF_apply
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (Λ : ℝ)
    (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hbound : totalIntensity H coefficient hazard age ≤ Λ)
    (mark : Option ↥H) :
    uniformizedMarkPMF H coefficient hazard age Λ hΛ hcoefficient hhazard hbound mark =
      ENNReal.ofReal (uniformizedMarkProbability H coefficient hazard age Λ mark) := rfl

section MarkKernel

variable [Fintype V]

/-- A globally dominated version of the event-mark PMF.  The statewise bound
is discharged from the common hazard bound rather than supplied separately at
every age configuration. -/
noncomputable def boundedUniformizedMarkPMF
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M Λ : ℝ)
    (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (age : V → ℝ) : PMF (Option ↥H) :=
  uniformizedMarkPMF H coefficient hazard age Λ hΛ hcoefficient
    (fun u a => (hhazard u a).1)
    ((totalIntensity_le_bound H coefficient hazard M hcoefficient hhazard age).trans hglobal)

omit [Fintype V] in
@[simp] theorem boundedUniformizedMarkPMF_apply
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M Λ : ℝ)
    (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (age : V → ℝ) (mark : Option ↥H) :
    boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
        hhazard hglobal age mark =
      ENNReal.ofReal
        (uniformizedMarkProbability H coefficient hazard age Λ mark) := rfl

/-- The normalized event marks as a genuine state-dependent Markov kernel on
the finite mark space. -/
noncomputable def boundedUniformizedMarkKernel
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (V → ℝ) (Option ↥H) where
  toFun age :=
    (boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hglobal age).toMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [PMF.toMeasure_apply_fintype]
    apply Finset.measurable_sum
    intro mark hmark
    by_cases hm : mark ∈ s
    · simp only [Set.indicator_of_mem hm, boundedUniformizedMarkPMF_apply]
      exact ENNReal.measurable_ofReal.comp
        (measurable_uniformizedMarkProbability H coefficient hazard
          hhazardMeasurable Λ mark)
    · simp [Set.indicator_of_notMem hm]

theorem boundedUniformizedMarkKernel_isMarkov
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedUniformizedMarkKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal) := by
  constructor
  intro age
  change IsProbabilityMeasure
    ((boundedUniformizedMarkPMF H coefficient hazard M Λ hΛ hcoefficient
      hhazard hglobal age).toMeasure)
  infer_instance

end MarkKernel

section ResetTransition

variable [DecidableEq V]

/-- Firing an edge resets precisely the ages of its incident vertices. -/
def resetEdge (edge : Hyperedge V) (age : V → ℝ) (u : V) : ℝ :=
  if u ∈ edge then 0 else age u

@[simp] theorem resetEdge_apply_of_mem
    (edge : Hyperedge V) (age : V → ℝ) {u : V} (hu : u ∈ edge) :
    resetEdge edge age u = 0 := by
  simp [resetEdge, hu]

@[simp] theorem resetEdge_apply_of_not_mem
    (edge : Hyperedge V) (age : V → ℝ) {u : V} (hu : u ∉ edge) :
    resetEdge edge age u = age u := by
  simp [resetEdge, hu]

/-- A rejected uniformization mark leaves the state unchanged; an accepted
mark applies the corresponding simultaneous edge reset. -/
def applyMark {H : Hypergraph V} (mark : Option ↥H) (age : V → ℝ) : V → ℝ :=
  match mark with
  | none => age
  | some edge => resetEdge edge age

@[simp] theorem applyMark_none {H : Hypergraph V} (age : V → ℝ) :
    applyMark (H := H) none age = age := rfl

@[simp] theorem applyMark_some {H : Hypergraph V} (edge : ↥H) (age : V → ℝ) :
    applyMark (some edge) age = resetEdge edge age := rfl

@[simp] theorem resetEdge_idempotent (edge : Hyperedge V) (age : V → ℝ) :
    resetEdge edge (resetEdge edge age) = resetEdge edge age := by
  funext u
  by_cases hu : u ∈ edge <;> simp [resetEdge, hu]

/-- The finite collection of marks that reset a fixed vertex. -/
noncomputable def resetMarks (H : Hypergraph V) (u : V) : Finset (Option ↥H) := by
  classical
  exact Finset.univ.filter fun mark =>
    match mark with
    | none => False
    | some edge => u ∈ (edge : Hyperedge V)

theorem applyMark_coordinate
    {H : Hypergraph V} (mark : Option ↥H) (age : V → ℝ) (u : V) :
    applyMark mark age u = if mark ∈ resetMarks H u then 0 else age u := by
  cases mark with
  | none => simp [applyMark, resetMarks]
  | some edge =>
      by_cases hu : u ∈ (edge : Hyperedge V)
      · simp [applyMark, resetEdge, resetMarks, hu]
      · simp [applyMark, resetEdge, resetMarks, hu]

theorem measurable_applyMark
    [Fintype V] {H : Hypergraph V}
    [MeasurableSpace (Option ↥H)] [MeasurableSingletonClass (Option ↥H)] :
    Measurable (fun pair : (V → ℝ) × Option ↥H =>
      applyMark pair.2 pair.1) := by
  apply measurable_pi_iff.mpr
  intro u
  have hs : MeasurableSet {pair : (V → ℝ) × Option ↥H |
      pair.2 ∈ resetMarks H u} :=
    (resetMarks H u).measurableSet.preimage measurable_snd
  rw [show (fun pair : (V → ℝ) × Option ↥H => applyMark pair.2 pair.1 u) =
      fun pair => if pair.2 ∈ resetMarks H u then 0 else pair.1 u by
    funext pair
    exact applyMark_coordinate pair.2 pair.1 u]
  exact Measurable.piecewise hs measurable_const
    ((measurable_pi_apply u).comp measurable_fst)

/-- The state law after processing one uniformization mark.  The candidate
waiting time is represented by first applying the deterministic age flow. -/
noncomputable def uniformizedStepPMF
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (t Λ : ℝ)
    (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hbound : totalIntensity H coefficient hazard (ageFlow age t) ≤ Λ) :
    PMF (V → ℝ) :=
  (uniformizedMarkPMF H coefficient hazard (ageFlow age t) Λ hΛ
      hcoefficient hhazard hbound).map
    (fun mark => applyMark mark (ageFlow age t))

/-- The post-candidate reset transition as a state-to-state kernel.  It first
samples the measurable finite mark kernel and then pushes the pair of current
state and mark through the simultaneous reset map. -/
noncomputable def boundedUniformizedResetKernel
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (V → ℝ) (V → ℝ) := by
  let markKernel := boundedUniformizedMarkKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel markKernel :=
    boundedUniformizedMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  exact Kernel.map
    (Kernel.compProd (Kernel.id : Kernel (V → ℝ) (V → ℝ))
      (Kernel.prodMkLeft (V → ℝ) markKernel))
    (fun pair => applyMark pair.2 pair.1)

theorem boundedUniformizedResetKernel_isMarkov
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedUniformizedResetKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal) := by
  let markKernel := boundedUniformizedMarkKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel markKernel :=
    boundedUniformizedMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  change IsMarkovKernel
    (Kernel.map
      (Kernel.compProd (Kernel.id : Kernel (V → ℝ) (V → ℝ))
        (Kernel.prodMkLeft (V → ℝ) markKernel))
      (fun pair => applyMark pair.2 pair.1))
  exact Kernel.IsMarkovKernel.map _ measurable_applyMark

/-- The no-jump aging state after one exponential candidate waiting time. -/
noncomputable def exponentialAgeFlowKernel
    [Fintype V] (Λ : ℝ) :
    Kernel (V → ℝ) (V → ℝ) := by
  let waitKernel : Kernel (V → ℝ) ℝ := Kernel.const (V → ℝ) (expMeasure Λ)
  exact Kernel.map
    (Kernel.compProd (Kernel.id : Kernel (V → ℝ) (V → ℝ))
      (Kernel.prodMkLeft (V → ℝ) waitKernel))
    (fun pair => ageFlow pair.1 pair.2)

omit [DecidableEq V] in
theorem exponentialAgeFlowKernel_isMarkov
    [Fintype V] (Λ : ℝ) (hΛ : 0 < Λ) :
    IsMarkovKernel (exponentialAgeFlowKernel (V := V) Λ) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  let waitKernel : Kernel (V → ℝ) ℝ := Kernel.const (V → ℝ) (expMeasure Λ)
  change IsMarkovKernel
    (Kernel.map
      (Kernel.compProd (Kernel.id : Kernel (V → ℝ) (V → ℝ))
        (Kernel.prodMkLeft (V → ℝ) waitKernel))
      (fun pair => ageFlow pair.1 pair.2))
  exact Kernel.IsMarkovKernel.map _ measurable_ageFlow

/-- One complete uniformized PDMP candidate step: sample an exponential
waiting time, age deterministically, sample the statewise mark, and apply the
accepted edge reset (or idle mark). -/
noncomputable def boundedUniformizedCandidateKernel
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (V → ℝ) (V → ℝ) :=
  Kernel.comp
    (boundedUniformizedResetKernel H coefficient hazard M Λ hΛ hcoefficient
      hhazard hhazardMeasurable hglobal)
    (exponentialAgeFlowKernel (V := V) Λ)

theorem boundedUniformizedCandidateKernel_isMarkov
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedUniformizedCandidateKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal) := by
  letI : IsMarkovKernel
      (exponentialAgeFlowKernel (V := V) Λ) :=
    exponentialAgeFlowKernel_isMarkov Λ hΛ
  letI : IsMarkovKernel
      (boundedUniformizedResetKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard hhazardMeasurable hglobal) :=
    boundedUniformizedResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  unfold boundedUniformizedCandidateKernel
  infer_instance

end ResetTransition

section TimedCandidateTransition

/-- An embedded candidate state records both the post-candidate age vector
and the elapsed physical time. -/
abbrev TimedAgeState (V : Type*) := (V → ℝ) × ℝ

/-- Deterministic evolution of an age vector and its elapsed-time coordinate
during one candidate waiting gap. -/
def timedAgeFlow (state : TimedAgeState V) (gap : ℝ) : TimedAgeState V :=
  (ageFlow state.1 gap, state.2 + gap)

@[simp] theorem timedAgeFlow_age (state : TimedAgeState V) (gap : ℝ) :
    (timedAgeFlow state gap).1 = ageFlow state.1 gap := rfl

@[simp] theorem timedAgeFlow_time (state : TimedAgeState V) (gap : ℝ) :
    (timedAgeFlow state gap).2 = state.2 + gap := rfl

theorem measurable_timedAgeFlow [Fintype V] :
    Measurable (fun pair : TimedAgeState V × ℝ =>
      timedAgeFlow pair.1 pair.2) := by
  exact
    (measurable_ageFlow.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd)

/-- The exponential waiting kernel lifted to the augmented age/time state. -/
noncomputable def exponentialTimedAgeFlowKernel
    [Fintype V] (Λ : ℝ) :
    Kernel (TimedAgeState V) (TimedAgeState V) := by
  let waitKernel : Kernel (TimedAgeState V) ℝ :=
    Kernel.const (TimedAgeState V) (expMeasure Λ)
  exact Kernel.map
    (Kernel.compProd
      (Kernel.id : Kernel (TimedAgeState V) (TimedAgeState V))
      (Kernel.prodMkLeft (TimedAgeState V) waitKernel))
    (fun pair => timedAgeFlow pair.1 pair.2)

theorem exponentialTimedAgeFlowKernel_isMarkov
    [Fintype V] (Λ : ℝ) (hΛ : 0 < Λ) :
    IsMarkovKernel (exponentialTimedAgeFlowKernel (V := V) Λ) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  let waitKernel : Kernel (TimedAgeState V) ℝ :=
    Kernel.const (TimedAgeState V) (expMeasure Λ)
  change IsMarkovKernel
    (Kernel.map
      (Kernel.compProd
        (Kernel.id : Kernel (TimedAgeState V) (TimedAgeState V))
        (Kernel.prodMkLeft (TimedAgeState V) waitKernel))
      (fun pair => timedAgeFlow pair.1 pair.2))
  exact Kernel.IsMarkovKernel.map _ measurable_timedAgeFlow

/-- Exact physical-time marginal of the exponential flow kernel: conditional
on the incoming state, the next timestamp is the current timestamp plus an
independent rate-`Λ` exponential gap. -/
theorem exponentialTimedAgeFlowKernel_time_map
    [Fintype V] (Λ : ℝ) (hΛ : 0 < Λ) (state : TimedAgeState V) :
    (exponentialTimedAgeFlowKernel (V := V) Λ state).map Prod.snd =
      (expMeasure Λ).map (fun gap => state.2 + gap) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  unfold exponentialTimedAgeFlowKernel
  rw [Kernel.map_apply _ measurable_timedAgeFlow]
  rw [Measure.map_map measurable_snd measurable_timedAgeFlow]
  ext s hs
  have hadd : Measurable (fun gap : ℝ => state.2 + gap) :=
    measurable_const.add measurable_id
  rw [Measure.map_apply (measurable_snd.comp measurable_timedAgeFlow) hs]
  rw [Measure.map_apply hadd hs]
  have hpre : MeasurableSet
      ((Prod.snd ∘ fun pair : TimedAgeState V × ℝ => timedAgeFlow pair.1 pair.2) ⁻¹' s) :=
    hs.preimage (measurable_snd.comp measurable_timedAgeFlow)
  rw [Kernel.compProd_apply hpre]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply, Kernel.const_apply]
  rw [lintegral_dirac']
  · rfl
  · exact Kernel.measurable_kernel_prodMk_left'
      (η := Kernel.prodMkLeft (TimedAgeState V)
        (Kernel.const (TimedAgeState V) (expMeasure Λ))) hpre state

/-- Mapping a bound Markov kernel through `f` reduces to mapping its input
measure through `g` when every statewise `f`-marginal is the Dirac mass at
`g`. -/
theorem map_bind_eq_map_of_kernel_map_eq_dirac
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [SFinite μ]
    (K : Kernel α β) [IsMarkovKernel K]
    (f : β → γ) (g : α → γ) (hf : Measurable f) (hg : Measurable g)
    (hmap : ∀ x, (K x).map f = Measure.dirac (g x)) :
    (μ.bind K).map f = μ.map g := by
  ext s hs
  rw [Measure.map_apply hf hs]
  rw [Measure.bind_apply (hs.preimage hf) (Kernel.aemeasurable K)]
  rw [Measure.map_apply hg hs]
  have heq : (fun x => K x (f ⁻¹' s)) =
      fun x => (Measure.dirac (g x)) s := by
    funext x
    rw [← hmap x, Measure.map_apply hf hs]
  rw [heq]
  simp only [Measure.dirac_apply' _ hs]
  simpa using
    (lintegral_indicator_const_comp (μ := μ) hg hs (1 : ℝ≥0∞))

/-- A uniformization mark resets the age vector and leaves elapsed physical
time unchanged. -/
def timedApplyMark [DecidableEq V] {H : Hypergraph V}
    (mark : Option ↥H) (state : TimedAgeState V) : TimedAgeState V :=
  (applyMark mark state.1, state.2)

@[simp] theorem timedApplyMark_time [DecidableEq V] {H : Hypergraph V}
    (mark : Option ↥H) (state : TimedAgeState V) :
    (timedApplyMark mark state).2 = state.2 := rfl

theorem measurable_timedApplyMark
    [Fintype V] [DecidableEq V] {H : Hypergraph V}
    [MeasurableSpace (Option ↥H)] [MeasurableSingletonClass (Option ↥H)] :
    Measurable (fun pair : TimedAgeState V × Option ↥H =>
      timedApplyMark pair.2 pair.1) := by
  exact
    (measurable_applyMark.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)

/-- Any state-dependent mark kernel followed by `timedApplyMark` preserves
the incoming physical timestamp almost surely. -/
theorem ae_timedApplyMarkKernel_time_eq
    [Fintype V] [DecidableEq V] {H : Hypergraph V}
    [MeasurableSpace (Option ↥H)] [MeasurableSingletonClass (Option ↥H)]
    (markKernel : Kernel (TimedAgeState V) (Option ↥H))
    [IsSFiniteKernel markKernel] (state : TimedAgeState V) :
    ∀ᵐ next ∂Kernel.map
        (Kernel.compProd
          (Kernel.id : Kernel (TimedAgeState V) (TimedAgeState V))
          (Kernel.prodMkLeft (TimedAgeState V) markKernel))
        (fun pair => timedApplyMark pair.2 pair.1) state,
      next.2 = state.2 := by
  rw [Kernel.map_apply _ measurable_timedApplyMark]
  rw [ae_map_iff measurable_timedApplyMark.aemeasurable
    (measurableSet_eq_fun measurable_snd measurable_const)]
  apply Kernel.ae_compProd_of_ae_ae
    (measurableSet_eq_fun
      (measurable_snd.comp measurable_timedApplyMark)
      (measurable_const.comp measurable_fst))
  have hstate : ∀ᵐ b ∂
      (Kernel.id : Kernel (TimedAgeState V) (TimedAgeState V)) state,
      b = state := by
    rw [Kernel.id_apply]
    exact (ae_dirac_iff (measurableSet_singleton state)).2 rfl
  filter_upwards [hstate] with b hb
  subst b
  exact Filter.Eventually.of_forall fun mark => rfl

/-- Post-candidate mark/reset kernel on the augmented age/time state.  The
mark probabilities read the age coordinate only. -/
noncomputable def boundedUniformizedTimedResetKernel
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (TimedAgeState V) (TimedAgeState V) := by
  let ageMarkKernel := boundedUniformizedMarkKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  let timedMarkKernel : Kernel (TimedAgeState V) (Option ↥H) :=
    Kernel.comap ageMarkKernel Prod.fst measurable_fst
  exact Kernel.map
    (Kernel.compProd
      (Kernel.id : Kernel (TimedAgeState V) (TimedAgeState V))
      (Kernel.prodMkLeft (TimedAgeState V) timedMarkKernel))
    (fun pair => timedApplyMark pair.2 pair.1)

/-- The concrete bounded uniformization reset kernel preserves the physical
timestamp almost surely. -/
theorem ae_boundedUniformizedTimedResetKernel_time_eq
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    ∀ᵐ next ∂boundedUniformizedTimedResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal state,
      next.2 = state.2 := by
  let ageMarkKernel := boundedUniformizedMarkKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  let timedMarkKernel : Kernel (TimedAgeState V) (Option ↥H) :=
    Kernel.comap ageMarkKernel Prod.fst measurable_fst
  letI : IsMarkovKernel ageMarkKernel :=
    boundedUniformizedMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel timedMarkKernel := by
    dsimp [timedMarkKernel]
    infer_instance
  change ∀ᵐ next ∂Kernel.map
      (Kernel.compProd
        (Kernel.id : Kernel (TimedAgeState V) (TimedAgeState V))
        (Kernel.prodMkLeft (TimedAgeState V) timedMarkKernel))
      (fun pair => timedApplyMark pair.2 pair.1) state,
    next.2 = state.2
  exact ae_timedApplyMarkKernel_time_eq timedMarkKernel state

theorem boundedUniformizedTimedResetKernel_isMarkov
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedUniformizedTimedResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) := by
  let ageMarkKernel := boundedUniformizedMarkKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel ageMarkKernel :=
    boundedUniformizedMarkKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  let timedMarkKernel : Kernel (TimedAgeState V) (Option ↥H) :=
    Kernel.comap ageMarkKernel Prod.fst measurable_fst
  letI : IsMarkovKernel timedMarkKernel := by
    dsimp [timedMarkKernel]
    infer_instance
  change IsMarkovKernel
    (Kernel.map
      (Kernel.compProd
        (Kernel.id : Kernel (TimedAgeState V) (TimedAgeState V))
        (Kernel.prodMkLeft (TimedAgeState V) timedMarkKernel))
      (fun pair => timedApplyMark pair.2 pair.1))
  exact Kernel.IsMarkovKernel.map _ measurable_timedApplyMark

/-- The timestamp marginal of the concrete reset kernel is the Dirac mass at
the incoming time: resets change ages but never physical time. -/
theorem boundedUniformizedTimedResetKernel_time_map
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    (boundedUniformizedTimedResetKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal state).map Prod.snd =
        Measure.dirac state.2 := by
  let K := boundedUniformizedTimedResetKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedTimedResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  have htime : (Prod.snd : TimedAgeState V → ℝ) =ᵐ[K state]
      (fun _ => state.2) :=
    ae_boundedUniformizedTimedResetKernel_time_eq H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal state
  change (K state).map Prod.snd = Measure.dirac state.2
  calc
    (K state).map Prod.snd = (K state).map (fun _ => state.2) :=
      Measure.map_congr htime
    _ = Measure.dirac state.2 := by simp [Measure.map_const]

/-- One complete augmented candidate transition.  Unlike the age-only
embedded kernel, this transition retains the physical candidate time. -/
noncomputable def boundedUniformizedTimedCandidateKernel
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    Kernel (TimedAgeState V) (TimedAgeState V) :=
  Kernel.comp
    (boundedUniformizedTimedResetKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal)
    (exponentialTimedAgeFlowKernel (V := V) Λ)

theorem boundedUniformizedTimedCandidateKernel_isMarkov
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ) :
    IsMarkovKernel
      (boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) := by
  letI : IsMarkovKernel (exponentialTimedAgeFlowKernel (V := V) Λ) :=
    exponentialTimedAgeFlowKernel_isMarkov Λ hΛ
  letI : IsMarkovKernel
      (boundedUniformizedTimedResetKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal) :=
    boundedUniformizedTimedResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  unfold boundedUniformizedTimedCandidateKernel
  infer_instance

/-- Exact timestamp marginal of one complete bounded candidate transition.
The age-dependent accept/reject mark changes the age vector but leaves the
rate-`Λ` exponential clock marginal untouched. -/
theorem boundedUniformizedTimedCandidateKernel_time_map
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    (boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal state).map Prod.snd =
        (expMeasure Λ).map (fun gap => state.2 + gap) := by
  let flowK := exponentialTimedAgeFlowKernel (V := V) Λ
  let resetK := boundedUniformizedTimedResetKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel flowK := exponentialTimedAgeFlowKernel_isMarkov Λ hΛ
  letI : IsMarkovKernel resetK :=
    boundedUniformizedTimedResetKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  change ((flowK state).bind resetK).map Prod.snd =
    (expMeasure Λ).map (fun gap => state.2 + gap)
  calc
    ((flowK state).bind resetK).map Prod.snd = (flowK state).map Prod.snd :=
      map_bind_eq_map_of_kernel_map_eq_dirac (flowK state) resetK Prod.snd Prod.snd
        measurable_snd measurable_snd
        (boundedUniformizedTimedResetKernel_time_map H coefficient hazard M Λ hΛ
          hcoefficient hhazard hhazardMeasurable hglobal)
    _ = (expMeasure Λ).map (fun gap => state.2 + gap) :=
      exponentialTimedAgeFlowKernel_time_map Λ hΛ state

end TimedCandidateTransition

section ResetTransition

variable [DecidableEq V]

/-- The real-valued expectation of a reward after one statewise
uniformization mark.  This finite formula is the expectation associated with
`uniformizedStepPMF` before adjoining the exponential candidate time. -/
noncomputable def uniformizedStepExpectation
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (Λ : ℝ)
    (reward : (V → ℝ) → ℝ) : ℝ :=
  uniformizedIdleProbability H coefficient hazard age Λ * reward age +
    ∑ edge : ↥H, uniformizedEventProbability coefficient hazard age Λ edge *
      reward (resetEdge edge age)

/-- Exact generator identity for Poisson uniformization.  Multiplying the
one-candidate expected increment by the dominating rate cancels all rejected
marks and recovers the finite jump generator. -/
theorem uniformizedStepExpectation_generator
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (Λ : ℝ)
    (reward : (V → ℝ) → ℝ) (hΛ : Λ ≠ 0) :
    Λ * (uniformizedStepExpectation H coefficient hazard age Λ reward - reward age) =
      ∑ edge : ↥H, edgeIntensity coefficient hazard age edge *
        (reward (resetEdge edge age) - reward age) := by
  unfold uniformizedStepExpectation uniformizedIdleProbability
    uniformizedEventProbability
  have hcancel :
      Λ * (∑ edge : ↥H, edgeIntensity coefficient hazard age edge / Λ *
        reward (resetEdge edge age)) =
        ∑ edge : ↥H, edgeIntensity coefficient hazard age edge *
          reward (resetEdge edge age) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro edge hedge
    field_simp [hΛ]
  have hleft :
      Λ * ((1 - totalIntensity H coefficient hazard age / Λ) * reward age +
          (∑ edge : ↥H, edgeIntensity coefficient hazard age edge / Λ *
            reward (resetEdge edge age)) - reward age) =
        Λ * (∑ edge : ↥H, edgeIntensity coefficient hazard age edge / Λ *
            reward (resetEdge edge age)) -
          totalIntensity H coefficient hazard age * reward age := by
    field_simp [hΛ]
    ring
  rw [hleft, hcancel]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_subtype_edgeIntensity]

theorem continuous_resetEdge (edge : Hyperedge V) :
    Continuous (resetEdge edge : (V → ℝ) → V → ℝ) := by
  apply continuous_pi
  intro u
  by_cases hu : u ∈ edge
  · simpa [resetEdge, hu] using (continuous_const : Continuous (fun _ : V → ℝ => (0 : ℝ)))
  · simpa [resetEdge, hu] using (continuous_apply u : Continuous (fun age : V → ℝ => age u))

theorem measurable_resetEdge [Fintype V] (edge : Hyperedge V) :
    Measurable (resetEdge edge : (V → ℝ) → V → ℝ) :=
  (continuous_resetEdge edge).measurable

end ResetTransition

end Uniformization

section DiscreteTrajectory

variable {S : Type*} [MeasurableSpace S]

/-- The homogeneous one-step kernel viewed as a history-dependent kernel by
reading only the current (last) state from a finite trajectory. -/
noncomputable def homogeneousHistoryKernel
    (K : Kernel S S) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → S) S := by
  let last : ↥(Finset.Iic n) := ⟨n, by simp⟩
  exact Kernel.comap K
    (fun history => history last)
    (measurable_pi_apply last)

theorem homogeneousHistoryKernel_isMarkov
    (K : Kernel S S) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (homogeneousHistoryKernel K n) := by
  unfold homogeneousHistoryKernel
  infer_instance

/-- Ionescu--Tulcea trajectory measure of a homogeneous Markov transition,
started from a deterministic state. -/
noncomputable def homogeneousTrajectoryMeasure
    (K : Kernel S S) [IsMarkovKernel K] (initial : S) :
    Measure (ℕ → S) := by
  letI (n : ℕ) : IsMarkovKernel (homogeneousHistoryKernel K n) :=
    homogeneousHistoryKernel_isMarkov K n
  exact Kernel.trajMeasure (X := fun _ => S) (Measure.dirac initial)
    (fun n => homogeneousHistoryKernel K n)

/-- The Ionescu--Tulcea trajectory law depends only on the transition kernel,
not on the particular proof that the kernel is Markov. -/
theorem homogeneousTrajectoryMeasure_congr
    (K L : Kernel S S) [IsMarkovKernel K] [IsMarkovKernel L]
    (hKL : K = L) (initial : S) :
    homogeneousTrajectoryMeasure K initial =
      homogeneousTrajectoryMeasure L initial := by
  subst L
  rfl

theorem homogeneousTrajectoryMeasure_isProbability
    (K : Kernel S S) [IsMarkovKernel K] (initial : S) :
    IsProbabilityMeasure (homogeneousTrajectoryMeasure K initial) := by
  letI (n : ℕ) : IsMarkovKernel (homogeneousHistoryKernel K n) :=
    homogeneousHistoryKernel_isMarkov K n
  unfold homogeneousTrajectoryMeasure
  infer_instance

noncomputable instance instIsProbabilityMeasureHomogeneousTrajectory
    (K : Kernel S S) [IsMarkovKernel K] (initial : S) :
    IsProbabilityMeasure (homogeneousTrajectoryMeasure K initial) :=
  homogeneousTrajectoryMeasure_isProbability K initial

/-- Under the Ionescu--Tulcea trajectory law, the regular conditional law of
the next state given the complete finite history is exactly the homogeneous
history kernel. -/
theorem condDistrib_homogeneousTrajectoryMeasure
    [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (initial : S) (n : ℕ) :
    condDistrib (fun path : ℕ → S => path (n + 1)) (Preorder.frestrictLe n)
        (homogeneousTrajectoryMeasure K initial) =ᵐ[
      (homogeneousTrajectoryMeasure K initial).map (Preorder.frestrictLe n)]
      homogeneousHistoryKernel K n := by
  letI (k : ℕ) : IsMarkovKernel (homogeneousHistoryKernel K k) :=
    homogeneousHistoryKernel_isMarkov K k
  unfold homogeneousTrajectoryMeasure
  exact Kernel.condDistrib_trajMeasure

/-- A measurable image of the next state has the correspondingly mapped
conditional kernel under a homogeneous Ionescu--Tulcea trajectory law. -/
theorem condDistrib_map_homogeneousTrajectoryMeasure
    {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (initial : S)
    (f : S → T) (hf : Measurable f) (n : ℕ) :
    condDistrib (fun path : ℕ → S => f (path (n + 1)))
        (Preorder.frestrictLe n) (homogeneousTrajectoryMeasure K initial) =ᵐ[
      (homogeneousTrajectoryMeasure K initial).map (Preorder.frestrictLe n)]
      (homogeneousHistoryKernel K n).map f := by
  let μ := homogeneousTrajectoryMeasure K initial
  have hcomp := condDistrib_comp (μ := μ) (mβ := MeasurableSpace.pi)
    (Y := fun path : ℕ → S => path (n + 1)) (f := f)
    (Preorder.frestrictLe n : (ℕ → S) → ((i : Finset.Iic n) → S))
    ((measurable_pi_apply (n + 1)).aemeasurable) hf
  have hbase := condDistrib_homogeneousTrajectoryMeasure K initial n
  filter_upwards [hcomp, hbase] with history hcompHistory hbaseHistory
  change condDistrib (fun path : ℕ → S => f (path (n + 1)))
      (Preorder.frestrictLe n) μ history =
    Kernel.map (homogeneousHistoryKernel K n) f history
  rw [show (fun path : ℕ → S => f (path (n + 1))) =
      f ∘ (fun path => path (n + 1)) by rfl]
  rw [hcompHistory, Kernel.map_apply _ hf, Kernel.map_apply _ hf, hbaseHistory]

/-- Any measurable support property of a homogeneous one-step kernel holds
for each adjacent pair under its Ionescu--Tulcea trajectory law. -/
theorem ae_homogeneousTrajectoryMeasure_step
    (K : Kernel S S) [IsMarkovKernel K] (initial : S)
    (R : S → S → Prop)
    (hR : MeasurableSet {pair : S × S | R pair.1 pair.2})
    (hstep : ∀ state, ∀ᵐ next ∂K state, R state next)
    (n : ℕ) :
    ∀ᵐ path ∂homogeneousTrajectoryMeasure K initial,
      R (path n) (path (n + 1)) := by
  let κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → S) S :=
    fun k => homogeneousHistoryKernel K k
  letI (k : ℕ) : IsMarkovKernel (κ k) := by
    dsimp [κ]
    exact homogeneousHistoryKernel_isMarkov K k
  let μ := Kernel.trajMeasure (X := fun _ => S) (Measure.dirac initial) κ
  have hpair :
      μ.map (Preorder.frestrictLe n) ⊗ₘ κ n =
        μ.map (fun path => (Preorder.frestrictLe n path, path (n + 1))) := by
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  let last : ↥(Finset.Iic n) := ⟨n, by simp⟩
  let Q : ((i : Finset.Iic n) → S) × S → Prop :=
    fun pair => R (pair.1 last) pair.2
  let F : (((i : Finset.Iic n) → S) × S) → S × S :=
    fun pair => (pair.1 last, pair.2)
  have hF : Measurable F := by
    exact ((measurable_pi_apply last).comp measurable_fst).prodMk measurable_snd
  have hQ : MeasurableSet {pair | Q pair} := by
    change MeasurableSet (F ⁻¹' {pair : S × S | R pair.1 pair.2})
    exact hR.preimage hF
  have hpairAE : ∀ᵐ pair ∂μ.map
      (fun path => (Preorder.frestrictLe n path, path (n + 1))),
      Q pair := by
    rw [← hpair]
    apply Measure.ae_compProd_of_ae_ae hQ
    exact Filter.Eventually.of_forall fun history => hstep (history last)
  rw [ae_map_iff (by fun_prop) hQ] at hpairAE
  simpa [Q, F, last, μ, κ, homogeneousTrajectoryMeasure,
    Preorder.frestrictLe_apply] using hpairAE

end DiscreteTrajectory

section CandidateTrajectory

variable [DecidableEq V]

/-- Infinite embedded candidate-chain law of the bounded finite renewal PDMP,
started from a deterministic age configuration. -/
noncomputable def boundedUniformizedCandidateTrajectoryMeasure
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) : Measure (ℕ → V → ℝ) := by
  let candidateKernel := boundedUniformizedCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel candidateKernel :=
    boundedUniformizedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  exact homogeneousTrajectoryMeasure candidateKernel initial

theorem boundedUniformizedCandidateTrajectoryMeasure_isProbability
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    IsProbabilityMeasure
      (boundedUniformizedCandidateTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal initial) := by
  let candidateKernel := boundedUniformizedCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel candidateKernel :=
    boundedUniformizedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  change IsProbabilityMeasure (homogeneousTrajectoryMeasure candidateKernel initial)
  exact homogeneousTrajectoryMeasure_isProbability candidateKernel initial

/-- Infinite embedded candidate-chain law retaining elapsed physical time,
started at time zero from a deterministic age configuration. -/
noncomputable def boundedUniformizedTimedCandidateTrajectoryMeasure
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) : Measure (ℕ → TimedAgeState V) :=
  @homogeneousTrajectoryMeasure (TimedAgeState V) inferInstance
    (boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal)
    (boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal)
    (initial, 0)

theorem boundedUniformizedTimedCandidateTrajectoryMeasure_isProbability
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    IsProbabilityMeasure
      (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal initial) := by
  let candidateKernel := boundedUniformizedTimedCandidateKernel H coefficient hazard
    M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel candidateKernel :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  change IsProbabilityMeasure
    (homogeneousTrajectoryMeasure candidateKernel (initial, 0))
  exact homogeneousTrajectoryMeasure_isProbability candidateKernel (initial, 0)

noncomputable instance instIsProbabilityMeasureBoundedTimedCandidateTrajectory
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    IsProbabilityMeasure
      (boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal initial) :=
  boundedUniformizedTimedCandidateTrajectoryMeasure_isProbability H coefficient hazard
    M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial

/-- Discrete natural-filtration semantics of the timed candidate process:
given its complete history through candidate `n`, the regular conditional law
of candidate `n+1` is the current-state transition kernel. -/
theorem condDistrib_boundedUniformizedTimedCandidateTrajectory
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (n : ℕ) :
    let K := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
    let μ := boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal initial
    condDistrib (fun path : ℕ → TimedAgeState V => path (n + 1))
        (Preorder.frestrictLe n) μ =ᵐ[μ.map (Preorder.frestrictLe n)]
      homogeneousHistoryKernel K n := by
  dsimp only
  let K := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  change condDistrib (fun path : ℕ → TimedAgeState V => path (n + 1))
        (Preorder.frestrictLe n) (homogeneousTrajectoryMeasure K (initial, 0)) =ᵐ[
      (homogeneousTrajectoryMeasure K (initial, 0)).map (Preorder.frestrictLe n)]
    homogeneousHistoryKernel K n
  exact condDistrib_homogeneousTrajectoryMeasure K (initial, 0) n

/-- Conditional timestamp law under the actual timed trajectory measure:
given the complete candidate history, the next timestamp is governed by the
time marginal of the current-state candidate kernel. -/
theorem condDistrib_time_boundedUniformizedTimedCandidateTrajectory
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (n : ℕ) :
    let K := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
    let μ := boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal initial
    condDistrib (fun path : ℕ → TimedAgeState V => (path (n + 1)).2)
        (Preorder.frestrictLe n) μ =ᵐ[μ.map (Preorder.frestrictLe n)]
      (homogeneousHistoryKernel K n).map Prod.snd := by
  dsimp only
  let K := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  change condDistrib (fun path : ℕ → TimedAgeState V => (path (n + 1)).2)
      (Preorder.frestrictLe n) (homogeneousTrajectoryMeasure K (initial, 0)) =ᵐ[
        (homogeneousTrajectoryMeasure K (initial, 0)).map (Preorder.frestrictLe n)]
      (homogeneousHistoryKernel K n).map Prod.snd
  exact condDistrib_map_homogeneousTrajectoryMeasure K (initial, 0)
    Prod.snd measurable_snd n

/-- Statewise form of the preceding conditional timestamp kernel: its value
at a finite history is exactly current time plus a rate-`Λ` exponential gap. -/
theorem homogeneousHistoryKernel_time_map_eq_exponential
    [Fintype V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (n : ℕ) (history : (i : Finset.Iic n) → TimedAgeState V) :
    let K := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
    ((homogeneousHistoryKernel K n).map Prod.snd) history =
      (expMeasure Λ).map
        (fun gap => (history ⟨n, by simp⟩).2 + gap) := by
  dsimp only
  rw [Kernel.map_apply _ measurable_snd]
  change (boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal (history ⟨n, by simp⟩)).map
        Prod.snd = _
  exact boundedUniformizedTimedCandidateKernel_time_map H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal (history ⟨n, by simp⟩)

end CandidateTrajectory

section CandidateTimes

/-- The identity is integrable under the positive-rate exponential law. -/
theorem integrable_id_expMeasure (r : ℝ) (hr : 0 < r) :
    Integrable id (expMeasure r) := by
  unfold expMeasure gammaMeasure
  rw [integrable_withDensity_iff]
  · have hbase : IntegrableOn
        (fun x : ℝ => Real.exp (-x) * x) (Ioi 0) := by
      convert (Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)) using 1
      ext x
      norm_num [Real.rpow_one]
    have hscaled : IntegrableOn
        (fun x : ℝ => Real.exp (-(r * x)) * (r * x)) (Ioi 0) := by
      have h := (integrableOn_Ioi_comp_mul_left_iff
        (fun y : ℝ => Real.exp (-y) * y) 0 hr).2 (by simpa using hbase)
      simpa using h
    have htarget : IntegrableOn
        (fun x : ℝ => x * (r * Real.exp (-(r * x)))) (Ioi 0) := by
      exact hscaled.congr_fun (fun x hx => by ring) measurableSet_Ioi
    have heq :
        (fun x : ℝ => x * (gammaPDF 1 r x).toReal) =
          (Set.Ioi 0).indicator (fun x : ℝ => x * (r * Real.exp (-(r * x)))) := by
      funext x
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx),
          gammaPDF_of_nonneg hx.le]
        rw [ENNReal.toReal_ofReal (by positivity)]
        norm_num [Real.rpow_zero]
      · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx)]
        by_cases hzero : x = 0
        · simp [hzero]
        · have hneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hx) hzero
          simp [gammaPDF_of_neg hneg]
    change Integrable (fun x : ℝ => x * (gammaPDF 1 r x).toReal) volume
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Ioi).2 htarget
  · exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 r)
  · exact ae_of_all _ fun x => ENNReal.ofReal_lt_top

/-- The positive-rate exponential law has mean `1 / r`. -/
theorem integral_id_expMeasure (r : ℝ) (hr : 0 < r) :
    ∫ x, x ∂expMeasure r = 1 / r := by
  unfold expMeasure gammaMeasure
  have hpdf : Measurable (gammaPDF 1 r) := by
    simpa only [gammaPDF] using
      ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 r)
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 r)
    hpdf (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  have heq :
      (fun x : ℝ => (gammaPDF 1 r x).toReal * x) =
        (Set.Ioi 0).indicator (fun x : ℝ => r * (x * Real.exp (-(r * x)))) := by
    funext x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx),
        gammaPDF_of_nonneg hx.le]
      rw [ENNReal.toReal_ofReal (by positivity)]
      norm_num [Real.rpow_zero]
      ring
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx)]
      by_cases hzero : x = 0
      · simp [hzero]
      · have hneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hx) hzero
        simp [gammaPDF_of_neg hneg]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Ioi]
  rw [MeasureTheory.integral_const_mul]
  rw [show (fun x : ℝ => x * Real.exp (-(r * x))) =
      fun x => x ^ ((2 : ℝ) - 1) * Real.exp (-(r * x)) by
    funext x
    norm_num [Real.rpow_one]]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
  norm_num [Real.Gamma_ofNat_eq_factorial]
  field_simp

/-- Time of the `n`th candidate of a uniformizing clock, expressed as the
partial sum of its inter-candidate gaps. -/
def candidateTime (gap : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, gap i

/-- Candidate indices occurring no later than a fixed finite horizon. -/
def candidateIndicesUpTo (gap : ℕ → ℝ) (T : ℝ) : Set ℕ :=
  {n | candidateTime gap n ≤ T}

/-- Divergence of candidate times is exactly the pathwise input needed for
non-explosion: only finitely many candidates can occur before any fixed
finite horizon. -/
theorem candidateIndicesUpTo_finite_of_tendsto
    (gap : ℕ → ℝ)
    (hdiverge : Tendsto (candidateTime gap) atTop atTop)
    (T : ℝ) :
    (candidateIndicesUpTo gap T).Finite := by
  have heventually : ∀ᶠ n in atTop, T < candidateTime gap n :=
    hdiverge.eventually (Ioi_mem_atTop T)
  obtain ⟨N, hN⟩ := (eventually_atTop.1 heventually)
  refine (Finset.range N).finite_toSet.subset ?_
  intro n hn
  simp only [candidateIndicesUpTo, Set.mem_setOf_eq] at hn
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hnot
  have hnN : N ≤ n := Nat.le_of_not_gt hnot
  exact (not_lt_of_ge hn) (hN n hnN)

/-- A positive limiting average gap forces the candidate times themselves
to diverge.  This separates the probabilistic strong law from the pathwise
non-explosion argument. -/
theorem candidateTime_tendsto_atTop_of_average
    (gap : ℕ → ℝ) (mean : ℝ) (hmean : 0 < mean)
    (haverage : Tendsto
      (fun n : ℕ => candidateTime gap n / (n : ℝ)) atTop (𝓝 mean)) :
    Tendsto (candidateTime gap) atTop atTop := by
  have hmul := haverage.pos_mul_atTop hmean
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hmul.congr'
  filter_upwards [] with n
  by_cases hn : n = 0
  · simp [candidateTime, hn]
  · exact div_mul_cancel₀ (candidateTime gap n) (Nat.cast_ne_zero.mpr hn)

/-- Strong-law non-explosion criterion for the dominating renewal clock.
Any pairwise-independent, identically distributed, integrable gap sequence
with positive mean has only finitely many candidates on every bounded time
interval, almost surely.  Exponential gaps are the uniformization instance. -/
theorem ae_candidateIndicesUpTo_finite_of_iid
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gap : ℕ → Ω → ℝ)
    (hintegrable : Integrable (gap 0) μ)
    (hindependent : Pairwise fun i j => IndepFun (gap i) (gap j) μ)
    (hidentical : ∀ i, IdentDistrib (gap i) (gap 0) μ μ)
    (hmean : 0 < ∫ ω, gap 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ,
      (candidateIndicesUpTo (fun i => gap i ω) T).Finite := by
  filter_upwards [strong_law_ae_real gap hintegrable hindependent hidentical] with ω hω
  intro T
  exact candidateIndicesUpTo_finite_of_tendsto (fun i => gap i ω)
    (candidateTime_tendsto_atTop_of_average (fun i => gap i ω)
      (∫ ω, gap 0 ω ∂μ) hmean hω) T

/-- The dominating exponential candidate clock is non-explosive: under the
canonical infinite product of rate-`r` exponential gaps, almost every sample
has only finitely many candidate times below every finite horizon. -/
theorem ae_exponential_candidates_nonexplosive (r : ℝ) (hr : 0 < r) :
    ∀ᵐ gap ∂Measure.infinitePi (fun _ : ℕ => expMeasure r),
      ∀ T : ℝ, (candidateIndicesUpTo gap T).Finite := by
  let expFamily : ℕ → Measure ℝ := fun _ => expMeasure r
  letI : IsProbabilityMeasure (expMeasure r) :=
    isProbabilityMeasure_expMeasure hr
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi expFamily
  have hintegrable : Integrable (fun gap : ℕ → ℝ => gap 0) μ := by
    simpa [μ, Function.comp_def] using
      (measurePreserving_eval_infinitePi expFamily 0).integrable_comp_of_integrable
        (integrable_id_expMeasure r hr)
  have hindependent : Pairwise fun i j =>
      IndepFun (fun gap : ℕ → ℝ => gap i) (fun gap => gap j) μ := by
    have hall : iIndepFun (fun i (gap : ℕ → ℝ) => gap i) μ := by
      simpa [μ] using
        (iIndepFun_infinitePi (P := expFamily)
          (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id))
    intro i j hij
    exact hall.indepFun hij
  have hidentical : ∀ i, IdentDistrib
      (fun gap : ℕ → ℝ => gap i) (fun gap => gap 0) μ μ := by
    intro i
    exact (MeasurePreserving.hasLaw
      (measurePreserving_eval_infinitePi expFamily i)).identDistrib
      (MeasurePreserving.hasLaw
        (measurePreserving_eval_infinitePi expFamily 0))
  have hmeanEq : (∫ gap : ℕ → ℝ, gap 0 ∂μ) = 1 / r := by
    have hmap := (measurePreserving_eval_infinitePi
      expFamily 0).map_eq
    calc
      (∫ gap : ℕ → ℝ, gap 0 ∂μ) = ∫ x : ℝ, x ∂expMeasure r := by
        change (∫ gap : ℕ → ℝ, gap 0 ∂Measure.infinitePi expFamily) =
          ∫ x : ℝ, x ∂expFamily 0
        rw [← hmap]
        exact (integral_map (μ := μ) (measurable_pi_apply 0).aemeasurable
          aestronglyMeasurable_id).symm
      _ = 1 / r := integral_id_expMeasure r hr
  have hmean : 0 < ∫ gap : ℕ → ℝ, gap 0 ∂μ := by
    rw [hmeanEq]
    exact one_div_pos.mpr hr
  simpa [μ, expFamily] using
    (ae_candidateIndicesUpTo_finite_of_iid μ
      (fun i (gap : ℕ → ℝ) => gap i) hintegrable hindependent hidentical hmean)

theorem expMeasure_Iic_zero (r : ℝ) (hr : 0 < r) :
    expMeasure r (Set.Iic (0 : ℝ)) = 0 := by
  letI : IsProbabilityMeasure (expMeasure r) :=
    isProbabilityMeasure_expMeasure hr
  have hcdf := cdf_expMeasure_eq hr 0
  rw [cdf_eq_real] at hcdf
  simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self] at hcdf
  exact (measureReal_eq_zero_iff (by finiteness)).1 hcdf

theorem ae_expMeasure_pos (r : ℝ) (hr : 0 < r) :
    ∀ᵐ gap ∂expMeasure r, 0 < gap := by
  rw [ae_iff]
  simpa only [Set.compl_setOf, not_lt] using expMeasure_Iic_zero r hr

/-- The physical-time coordinate produced by the exponential flow kernel is
strictly larger than the incoming timestamp almost surely.  This connects
the abstract waiting-time law to the support of the augmented state kernel. -/
theorem ae_exponentialTimedAgeFlowKernel_time_gt
    [Fintype V] (Λ : ℝ) (hΛ : 0 < Λ) (state : TimedAgeState V) :
    ∀ᵐ next ∂exponentialTimedAgeFlowKernel (V := V) Λ state,
      state.2 < next.2 := by
  unfold exponentialTimedAgeFlowKernel
  rw [Kernel.map_apply _ measurable_timedAgeFlow]
  rw [ae_map_iff measurable_timedAgeFlow.aemeasurable
    (measurableSet_lt measurable_const measurable_snd)]
  simp only [timedAgeFlow_time]
  apply Kernel.ae_compProd_of_ae_ae
    (measurableSet_lt measurable_const
      ((measurable_snd.comp measurable_fst).add measurable_snd))
  have hstate : ∀ᵐ b ∂
      (Kernel.id : Kernel (TimedAgeState V) (TimedAgeState V)) state,
      b = state := by
    rw [Kernel.id_apply]
    exact (ae_dirac_iff (measurableSet_singleton state)).2 rfl
  filter_upwards [hstate] with b hb
  subst b
  simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply, Function.comp_apply,
    lt_add_iff_pos_right] using ae_expMeasure_pos Λ hΛ

/-- A complete bounded candidate transition strictly increases physical time
almost surely: the exponential flow increases it, and the subsequent mark
reset leaves it unchanged. -/
theorem ae_boundedUniformizedTimedCandidateKernel_time_gt
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (state : TimedAgeState V) :
    ∀ᵐ next ∂boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal state,
      state.2 < next.2 := by
  unfold boundedUniformizedTimedCandidateKernel
  apply Kernel.ae_comp_of_ae_ae
    (measurableSet_lt measurable_const measurable_snd)
  filter_upwards [ae_exponentialTimedAgeFlowKernel_time_gt Λ hΛ state]
      with flowed hflow
  filter_upwards [ae_boundedUniformizedTimedResetKernel_time_eq H coefficient hazard
      M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal flowed]
      with next htime
  rw [htime]
  exact hflow

set_option maxHeartbeats 4000000 in
/-- Every adjacent pair in the infinite timed candidate path has strictly
increasing physical timestamps almost surely. -/
theorem ae_boundedUniformizedTimedCandidateTrajectory_time_lt_succ
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) (n : ℕ) :
    ∀ᵐ path ∂boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial,
      (path n).2 < (path (n + 1)).2 := by
  let K := boundedUniformizedTimedCandidateKernel H coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable hglobal
  letI : IsMarkovKernel K :=
    boundedUniformizedTimedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal
  change ∀ᵐ path ∂homogeneousTrajectoryMeasure K (initial, 0),
    (path n).2 < (path (n + 1)).2
  exact ae_homogeneousTrajectoryMeasure_step K (initial, 0)
    (fun state next => state.2 < next.2)
    (measurableSet_lt (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd))
    (ae_boundedUniformizedTimedCandidateKernel_time_gt H coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable hglobal) n

/-- The entire physical timestamp sequence of the Ionescu--Tulcea timed
candidate process is strictly increasing almost surely. -/
theorem ae_boundedUniformizedTimedCandidateTrajectory_time_strictMono
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    ∀ᵐ path ∂boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard
        M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial,
      StrictMono (fun n => (path n).2) := by
  have hall : ∀ n : ℕ, ∀ᵐ path ∂
      boundedUniformizedTimedCandidateTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard hhazardMeasurable hglobal initial,
      (path n).2 < (path (n + 1)).2 := by
    intro n
    exact ae_boundedUniformizedTimedCandidateTrajectory_time_lt_succ H coefficient
      hazard M Λ hΛ hcoefficient hhazard hhazardMeasurable hglobal initial n
  filter_upwards [ae_all_iff.2 hall] with path hpath
  exact strictMono_nat_of_lt_succ fun n => by
    simpa [Nat.succ_eq_add_one] using hpath n

@[simp] theorem candidateTime_succ (gap : ℕ → ℝ) (n : ℕ) :
    candidateTime gap (n + 1) = candidateTime gap n + gap n := by
  simp [candidateTime, Finset.sum_range_succ]

theorem candidateTime_strictMono
    (gap : ℕ → ℝ) (hgap : ∀ n, 0 < gap n) :
    StrictMono (candidateTime gap) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [candidateTime_succ]
  exact lt_add_of_pos_right _ (hgap n)

/-- Under the canonical product exponential clock, candidate timestamps are
strictly increasing almost surely. -/
theorem ae_exponential_candidateTime_strictMono (r : ℝ) (hr : 0 < r) :
    ∀ᵐ gap ∂Measure.infinitePi (fun _ : ℕ => expMeasure r),
      StrictMono (candidateTime gap) := by
  let expFamily : ℕ → Measure ℝ := fun _ => expMeasure r
  letI : IsProbabilityMeasure (expMeasure r) :=
    isProbabilityMeasure_expMeasure hr
  have hpos : ∀ i : ℕ, ∀ᵐ gap ∂Measure.infinitePi expFamily, 0 < gap i := by
    intro i
    exact (measurePreserving_eval_infinitePi expFamily i).quasiMeasurePreserving.tendsto_ae
      (ae_expMeasure_pos r hr)
  filter_upwards [ae_all_iff.2 hpos] with gap hgap
  exact candidateTime_strictMono gap hgap

/-- The two pathwise clock properties used by uniformization hold
simultaneously: candidate times are strictly increasing and locally finite. -/
theorem ae_exponential_candidate_clock_regular (r : ℝ) (hr : 0 < r) :
    ∀ᵐ gap ∂Measure.infinitePi (fun _ : ℕ => expMeasure r),
      StrictMono (candidateTime gap) ∧
        ∀ T : ℝ, (candidateIndicesUpTo gap T).Finite := by
  filter_upwards [ae_exponential_candidateTime_strictMono r hr,
    ae_exponential_candidates_nonexplosive r hr] with gap hstrict hfinite
  exact ⟨hstrict, hfinite⟩

section RealTimeInterpolation

/-- Candidate indices in a timed embedded path whose physical timestamp is no
later than `T`. -/
def timedCandidateIndicesUpTo
    (path : ℕ → TimedAgeState V) (T : ℝ) : Set ℕ :=
  {n | (path n).2 ≤ T}

/-- The last embedded candidate available at physical time `T`.  The `sSup`
definition is canonical on every nonempty locally finite candidate set; the
lemmas below identify it explicitly on each inter-candidate interval. -/
noncomputable def lastTimedCandidateIndex
    (path : ℕ → TimedAgeState V) (T : ℝ) : ℕ :=
  sSup (timedCandidateIndicesUpTo path T)

/-- Real-time interpolation of the timed candidate skeleton: start from the
last post-candidate age vector and age it deterministically for the elapsed
time since that candidate. -/
noncomputable def interpolatedAge
    (path : ℕ → TimedAgeState V) (T : ℝ) : V → ℝ :=
  ageFlow (path (lastTimedCandidateIndex path T)).1
    (T - (path (lastTimedCandidateIndex path T)).2)

theorem timedCandidateIndicesUpTo_eq_Iic
    (path : ℕ → TimedAgeState V)
    (htime : StrictMono fun n => (path n).2)
    (n : ℕ) (T : ℝ)
    (hlower : (path n).2 ≤ T) (hupper : T < (path (n + 1)).2) :
    timedCandidateIndicesUpTo path T = Set.Iic n := by
  ext k
  simp only [timedCandidateIndicesUpTo, Set.mem_setOf_eq, Set.mem_Iic]
  constructor
  · intro hk
    by_contra hkn
    have hnk : n < k := lt_of_not_ge hkn
    have hnext : (path (n + 1)).2 ≤ (path k).2 :=
      htime.monotone (Nat.succ_le_iff.mpr hnk)
    exact (not_lt_of_ge hk) (hupper.trans_le hnext)
  · intro hkn
    exact (htime.monotone hkn).trans hlower

theorem lastTimedCandidateIndex_eq
    (path : ℕ → TimedAgeState V)
    (htime : StrictMono fun n => (path n).2)
    (n : ℕ) (T : ℝ)
    (hlower : (path n).2 ≤ T) (hupper : T < (path (n + 1)).2) :
    lastTimedCandidateIndex path T = n := by
  unfold lastTimedCandidateIndex
  rw [timedCandidateIndicesUpTo_eq_Iic path htime n T hlower hupper]
  exact csSup_Iic

/-- Between consecutive candidate times, the real-time path is exactly the
deterministic unit-speed age flow from the preceding post-candidate state. -/
theorem interpolatedAge_between_candidates
    (path : ℕ → TimedAgeState V)
    (htime : StrictMono fun n => (path n).2)
    (n : ℕ) (T : ℝ)
    (hlower : (path n).2 ≤ T) (hupper : T < (path (n + 1)).2) :
    interpolatedAge path T =
      ageFlow (path n).1 (T - (path n).2) := by
  unfold interpolatedAge
  rw [lastTimedCandidateIndex_eq path htime n T hlower hupper]

/-- The interpolation takes the post-candidate age vector at each candidate
timestamp. -/
theorem interpolatedAge_at_candidate
    (path : ℕ → TimedAgeState V)
    (htime : StrictMono fun n => (path n).2)
    (n : ℕ) :
    interpolatedAge path (path n).2 = (path n).1 := by
  rw [interpolatedAge_between_candidates path htime n (path n).2 le_rfl
    (htime (Nat.lt_succ_self n))]
  simp

theorem continuous_ageFlow_from_candidate
    (age : V → ℝ) (start : ℝ) :
    Continuous (fun T => ageFlow age (T - start)) := by
  apply continuous_pi
  intro u
  exact continuous_const.add (continuous_id.sub continuous_const)

/-- The interpolated age path is continuous on every half-open interval
between successive candidate times. -/
theorem continuousOn_interpolatedAge_between_candidates
    (path : ℕ → TimedAgeState V)
    (htime : StrictMono fun n => (path n).2)
    (n : ℕ) :
    ContinuousOn (interpolatedAge path)
      (Set.Ico (path n).2 (path (n + 1)).2) := by
  apply (continuous_ageFlow_from_candidate (path n).1 (path n).2).continuousOn.congr
  intro T hT
  exact interpolatedAge_between_candidates path htime n T hT.1 hT.2

/-- The interpolated path is right-continuous at every candidate timestamp. -/
theorem interpolatedAge_tendsto_right_candidate
    (path : ℕ → TimedAgeState V)
    (htime : StrictMono fun n => (path n).2)
    (n : ℕ) :
    Tendsto (interpolatedAge path)
      (nhdsWithin (path n).2 (Set.Ici (path n).2))
      (nhds (path n).1) := by
  let base : ℝ → V → ℝ := fun T =>
    ageFlow (path n).1 (T - (path n).2)
  have hstrict : (path n).2 < (path (n + 1)).2 :=
    htime (Nat.lt_succ_self n)
  have heq : interpolatedAge path =ᶠ[
      nhdsWithin (path n).2 (Set.Ici (path n).2)] base := by
    filter_upwards [Ico_mem_nhdsGE hstrict] with T hT
    exact interpolatedAge_between_candidates path htime n T hT.1 hT.2
  have hbase : Tendsto base
      (nhdsWithin (path n).2 (Set.Ici (path n).2))
      (nhds (base (path n).2)) :=
    (continuous_ageFlow_from_candidate (path n).1 (path n).2).continuousAt.mono_left
      nhdsWithin_le_nhds
  have htend := hbase.congr' heq.symm
  simpa [base] using htend

/-- The left limit at candidate `n+1` is the deterministic pre-reset age
obtained by flowing from the preceding post-candidate state. -/
theorem interpolatedAge_tendsto_left_candidate
    (path : ℕ → TimedAgeState V)
    (htime : StrictMono fun n => (path n).2)
    (n : ℕ) :
    Tendsto (interpolatedAge path)
      (nhdsWithin (path (n + 1)).2 (Set.Iio (path (n + 1)).2))
      (nhds (ageFlow (path n).1 ((path (n + 1)).2 - (path n).2))) := by
  let base : ℝ → V → ℝ := fun T =>
    ageFlow (path n).1 (T - (path n).2)
  have hstrict : (path n).2 < (path (n + 1)).2 :=
    htime (Nat.lt_succ_self n)
  have heq : interpolatedAge path =ᶠ[
      nhdsWithin (path (n + 1)).2 (Set.Iio (path (n + 1)).2)] base := by
    filter_upwards [Ico_mem_nhdsLT hstrict] with T hT
    exact interpolatedAge_between_candidates path htime n T hT.1 hT.2
  have hbase : Tendsto base
      (nhdsWithin (path (n + 1)).2 (Set.Iio (path (n + 1)).2))
      (nhds (base (path (n + 1)).2)) :=
    (continuous_ageFlow_from_candidate (path n).1 (path n).2).continuousAt.mono_left
      nhdsWithin_le_nhds
  exact hbase.congr' heq.symm

end RealTimeInterpolation

end CandidateTimes

theorem continuous_totalIntensity_along_flow
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (hhazard : ∀ u, Continuous (hazard u))
    (age : V → ℝ) :
    Continuous (fun t => totalIntensity H coefficient hazard (ageFlow age t)) := by
  unfold totalIntensity edgeIntensity
  apply continuous_finsetSum
  intro edge hedge
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro u hu
  exact (hhazard u).comp (continuous_const.add continuous_id)

/-- The bounded-hazard case of the manuscript's local-integrability
requirement: the cumulative no-jump intensity on `[0,T]` is finite and at
most `T` times the explicit total-rate bound. -/
theorem integratedIntensity_le
    (H : Hypergraph V) (coefficient : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (M T : ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hT : 0 ≤ T)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hcontinuous : ∀ u, Continuous (hazard u))
    (age : V → ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..T,
        totalIntensity H coefficient hazard (ageFlow age t) ∧
      (∫ t in (0 : ℝ)..T,
        totalIntensity H coefficient hazard (ageFlow age t)) ≤
        T * totalIntensityBound H coefficient M := by
  let intensity : ℝ → ℝ := fun t =>
    totalIntensity H coefficient hazard (ageFlow age t)
  let bound := totalIntensityBound H coefficient M
  have hintensity : Continuous intensity := by
    simpa [intensity] using
      continuous_totalIntensity_along_flow H coefficient hazard hcontinuous age
  have hint : IntervalIntegrable intensity volume 0 T :=
    hintensity.intervalIntegrable 0 T
  have hconst : IntervalIntegrable (fun _ : ℝ => bound) volume 0 T :=
    continuous_const.intervalIntegrable 0 T
  have hzero : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 T :=
    continuous_const.intervalIntegrable 0 T
  constructor
  · have h := intervalIntegral.integral_mono hT hzero hint (fun t => by
      exact totalIntensity_nonneg H coefficient hazard hcoefficient
        (fun u a => (hhazard u a).1) (ageFlow age t))
    simpa using h
  · have h := intervalIntegral.integral_mono hT hint hconst (fun t => by
      exact totalIntensity_le_bound H coefficient hazard M hcoefficient
        hhazard (ageFlow age t))
    simpa [bound] using h

/-- Complete bounded-hazard uniformization package proved in this module:
finite integrated intensity on deterministic segments, a normalized Markov
candidate transition, an infinite Ionescu--Tulcea candidate-chain law, and
almost-sure non-explosion of the dominating exponential clock. -/
theorem bounded_uniformization_construction
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) [MeasurableSpace (Option ↥H)]
    [MeasurableSingletonClass (Option ↥H)]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hcontinuous : ∀ u, Continuous (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    (∀ (age : V → ℝ) (T : ℝ), 0 ≤ T →
      0 ≤ ∫ t in (0 : ℝ)..T,
          totalIntensity H coefficient hazard (ageFlow age t) ∧
        (∫ t in (0 : ℝ)..T,
          totalIntensity H coefficient hazard (ageFlow age t)) ≤
          T * totalIntensityBound H coefficient M) ∧
    IsMarkovKernel
      (boundedUniformizedCandidateKernel H coefficient hazard M Λ hΛ hcoefficient
        hhazard (fun u => (hcontinuous u).measurable) hglobal) ∧
    IsProbabilityMeasure
      (boundedUniformizedCandidateTrajectoryMeasure H coefficient hazard M Λ hΛ
        hcoefficient hhazard (fun u => (hcontinuous u).measurable) hglobal initial) ∧
    (∀ᵐ gap ∂Measure.infinitePi (fun _ : ℕ => expMeasure Λ),
      ∀ T : ℝ, (candidateIndicesUpTo gap T).Finite) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro age T hT
    exact integratedIntensity_le H coefficient hazard M T hcoefficient hT hhazard
      hcontinuous age
  · exact boundedUniformizedCandidateKernel_isMarkov H coefficient hazard M Λ hΛ
      hcoefficient hhazard (fun u => (hcontinuous u).measurable) hglobal
  · exact boundedUniformizedCandidateTrajectoryMeasure_isProbability H coefficient hazard
      M Λ hΛ hcoefficient hhazard (fun u => (hcontinuous u).measurable) hglobal initial
  · exact ae_exponential_candidates_nonexplosive Λ hΛ

end Renewal.FinitePDMP
