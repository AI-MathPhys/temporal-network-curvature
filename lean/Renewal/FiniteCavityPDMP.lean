import Renewal.FinitePDMPIntensity

/-! # Bounded finite cavity PDMP

For a focal vertex, the cavity hypergraph is obtained by deleting every edge
incident to that vertex.  The bounded finite-PDMP construction therefore
applies directly, with no analytic interface assumption.
-/

open scoped BigOperators ProbabilityTheory ENNReal
open Finset Set MeasureTheory

namespace Renewal.FinitePDMP

variable {V : Type*}

/-- Delete all hyperedges incident to the focal vertex. -/
def cavityHypergraph [DecidableEq V] (H : Hypergraph V) (i : V) : Hypergraph V :=
  H.filter fun edge => i ∉ edge

@[simp] theorem mem_cavityHypergraph [DecidableEq V]
    {H : Hypergraph V} {i : V} {edge : Hyperedge V} :
    edge ∈ cavityHypergraph H i ↔ edge ∈ H ∧ i ∉ edge := by
  simp [cavityHypergraph]

/-- The cavity uniformization bound is no larger than the full bound. -/
theorem cavity_totalIntensityBound_le
    [DecidableEq V] (H : Hypergraph V) (i : V)
    (coefficient : Hyperedge V → ℝ) (M : ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge) (hM : 0 ≤ M) :
    totalIntensityBound (cavityHypergraph H i) coefficient M ≤
      totalIntensityBound H coefficient M := by
  unfold totalIntensityBound cavityHypergraph
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro edge hedgeFull hedgeCavity
  exact mul_nonneg (hcoefficient edge) (pow_nonneg hM _)

/-- Every retained cavity edge avoids the focal vertex. -/
theorem cavity_edge_avoids_focal [DecidableEq V]
    (H : Hypergraph V) (i : V) (edge : ↑(cavityHypergraph H i)) :
    i ∉ (edge : Hyperedge V) := by
  exact (mem_cavityHypergraph.mp edge.property).2

/-- The bounded focal-cavity process is a concrete marked finite PDMP.  Its
accepted edges are exactly the original edges that avoid the focal vertex. -/
theorem bounded_cavity_pdmp_semantics
    [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (i : V)
    [MeasurableSpace (Option ↑(cavityHypergraph H i))]
    [MeasurableSingletonClass (Option ↑(cavityHypergraph H i))]
    [StandardBorelSpace (Option ↑(cavityHypergraph H i))]
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (M Λ : ℝ) (hM : 0 ≤ M) (hΛ : 0 < Λ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a ∧ hazard u a ≤ M)
    (hhazardMeasurable : ∀ u, Measurable (hazard u))
    (hglobal : totalIntensityBound H coefficient M ≤ Λ)
    (initial : V → ℝ) :
    BoundedFinitePDMPSemantics (cavityHypergraph H i) coefficient hazard M Λ hΛ
      hcoefficient hhazard hhazardMeasurable
      ((cavity_totalIntensityBound_le H i coefficient M hcoefficient hM).trans hglobal)
      initial :=
  bounded_finite_pdmp_semantics (cavityHypergraph H i) coefficient hazard M Λ hΛ
    hcoefficient hhazard hhazardMeasurable
    ((cavity_totalIntensityBound_le H i coefficient M hcoefficient hM).trans hglobal)
    initial

end Renewal.FinitePDMP
