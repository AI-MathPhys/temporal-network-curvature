import Renewal.AttractiveCandidateTrajectory

/-!
# Exponential-time attractive candidate chain

This module inserts the physical exponential aging segment before every
state-dependent common/excess thinning transition.  The waiting time is
clamped at zero only to make the deterministic map total; the exponential
law is supported on nonnegative times.
-/

open MeasureTheory ProbabilityTheory

namespace Renewal.FinitePDMP

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Simultaneous aging of an ordered pair by the nonnegative part of a real
waiting-time input. -/
def orderedPairFlow
    (input : OrderedPairState V × ℝ) : OrderedPairState V :=
  ⟨(ageFlow input.1.1.1 (max input.2 0),
      ageFlow input.1.1.2 (max input.2 0)),
    by
      constructor
      · intro u
        exact add_nonneg (input.1.property.1 u) (le_max_right _ _)
      · exact ageFlow_mono input.1.1.1 input.1.1.2
          (max input.2 0) input.1.property.2⟩

omit [Fintype V] [DecidableEq V] in
theorem orderedPairFlow_of_nonneg
    (state : OrderedPairState V) {t : ℝ} (ht : 0 ≤ t) :
    (orderedPairFlow (state, t)).1 =
      (ageFlow state.1.1 t, ageFlow state.1.2 t) := by
  simp [orderedPairFlow, max_eq_left ht]

omit [DecidableEq V] in
theorem measurable_orderedPairFlow :
    Measurable (orderedPairFlow :
      OrderedPairState V × ℝ → OrderedPairState V) := by
  apply Measurable.subtype_mk
  apply Measurable.prodMk
  · exact measurable_ageFlow.comp
      (((measurable_fst.comp measurable_subtype_coe).comp measurable_fst).prodMk
        (measurable_snd.max measurable_const))
  · exact measurable_ageFlow.comp
      (((measurable_snd.comp measurable_subtype_coe).comp measurable_fst).prodMk
        (measurable_snd.max measurable_const))

/-- Exponential physical aging of both coupled copies before one candidate. -/
noncomputable def attractiveExponentialFlowKernel
    (Λ : ℝ) :
    Kernel (OrderedPairState V) (OrderedPairState V) := by
  let waitKernel : Kernel (OrderedPairState V) ℝ :=
    Kernel.const (OrderedPairState V) (expMeasure Λ)
  exact Kernel.map
    (Kernel.compProd
      (Kernel.id : Kernel (OrderedPairState V) (OrderedPairState V))
      (Kernel.prodMkLeft (OrderedPairState V) waitKernel))
    orderedPairFlow

omit [DecidableEq V] in
theorem attractiveExponentialFlowKernel_isMarkov
    (Λ : ℝ) (hΛ : 0 < Λ) :
    IsMarkovKernel (attractiveExponentialFlowKernel (V := V) Λ) := by
  letI : IsProbabilityMeasure (expMeasure Λ) :=
    isProbabilityMeasure_expMeasure hΛ
  let waitKernel : Kernel (OrderedPairState V) ℝ :=
    Kernel.const (OrderedPairState V) (expMeasure Λ)
  change IsMarkovKernel
    (Kernel.map
      (Kernel.compProd
        (Kernel.id : Kernel (OrderedPairState V) (OrderedPairState V))
        (Kernel.prodMkLeft (OrderedPairState V) waitKernel))
      orderedPairFlow)
  exact Kernel.IsMarkovKernel.map _ measurable_orderedPairFlow

/-- One complete physical candidate: wait exponentially, age both copies,
then sample the state-dependent attractive thinning mark for the chosen
edge. -/
noncomputable def timedEdgeAttractiveCandidateKernel
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ state : OrderedPairState V,
      edgeIntensity coefficient hazard state.1.1 edge ≤ Λ) :
    Kernel (OrderedPairState V) (OrderedPairState V) :=
  Kernel.comp
    (edgeAttractiveTransitionKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti edge Λ hΛ hBound)
    (attractiveExponentialFlowKernel Λ)

theorem timedEdgeAttractiveCandidateKernel_isMarkov
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ state : OrderedPairState V,
      edgeIntensity coefficient hazard state.1.1 edge ≤ Λ) :
    IsMarkovKernel
      (timedEdgeAttractiveCandidateKernel coefficient hazard hcoefficient
        hhazard hhazardMeasurable hanti edge Λ hΛ hBound) := by
  letI : IsMarkovKernel (attractiveExponentialFlowKernel
      (V := V) Λ) :=
    attractiveExponentialFlowKernel_isMarkov Λ hΛ
  letI : IsMarkovKernel
      (edgeAttractiveTransitionKernel coefficient hazard hcoefficient
        hhazard hhazardMeasurable hanti edge Λ hΛ hBound) :=
    edgeAttractiveTransitionKernel_isMarkov coefficient hazard hcoefficient
      hhazard hhazardMeasurable hanti edge Λ hΛ hBound
  unfold timedEdgeAttractiveCandidateKernel
  exact Kernel.IsMarkovKernel.comp _ _

/-- Candidate-indexed sequence of complete physical attractive transitions. -/
noncomputable def timedEdgeAttractiveKernelSequence
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (state : OrderedPairState V),
      edgeIntensity coefficient hazard state.1.1 (edge n) ≤ Λ) :
    ℕ → Kernel (OrderedPairState V) (OrderedPairState V) :=
  fun n =>
    timedEdgeAttractiveCandidateKernel coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti (edge n) Λ hΛ (hBound n)

theorem timedEdgeAttractiveKernelSequence_isMarkov
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (state : OrderedPairState V),
      edgeIntensity coefficient hazard state.1.1 (edge n) ≤ Λ) :
    ∀ n, IsMarkovKernel
      (timedEdgeAttractiveKernelSequence coefficient hazard hcoefficient
        hhazard hhazardMeasurable hanti edge Λ hΛ hBound n) := by
  intro n
  exact timedEdgeAttractiveCandidateKernel_isMarkov coefficient hazard
    hcoefficient hhazard hhazardMeasurable hanti (edge n) Λ hΛ (hBound n)

/-- Probability law of the complete exponential-time attractive candidate
trajectory. -/
noncomputable def timedEdgeAttractiveTrajectoryMeasure
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (state : OrderedPairState V),
      edgeIntensity coefficient hazard state.1.1 (edge n) ≤ Λ)
    (initial : OrderedPairState V) :
    Measure (ℕ → OrderedPairState V) :=
  inhomogeneousTrajectoryMeasure
    (timedEdgeAttractiveKernelSequence coefficient hazard hcoefficient hhazard
      hhazardMeasurable hanti edge Λ hΛ hBound)
    (timedEdgeAttractiveKernelSequence_isMarkov coefficient hazard
      hcoefficient hhazard hhazardMeasurable hanti edge Λ hΛ hBound)
    initial

theorem timedEdgeAttractiveTrajectoryMeasure_isProbability
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hanti : ∀ u, Antitone (hazard u))
    (edge : ℕ → Hyperedge V) (Λ : ℝ) (hΛ : 0 < Λ)
    (hBound : ∀ n (state : OrderedPairState V),
      edgeIntensity coefficient hazard state.1.1 (edge n) ≤ Λ)
    (initial : OrderedPairState V) :
    IsProbabilityMeasure
      (timedEdgeAttractiveTrajectoryMeasure coefficient hazard hcoefficient
        hhazard hhazardMeasurable hanti edge Λ hΛ hBound initial) :=
  inhomogeneousTrajectoryMeasure_isProbability _ _ initial

end

end Renewal.FinitePDMP
