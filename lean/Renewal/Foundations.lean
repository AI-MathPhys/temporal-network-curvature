import Mathlib

/-! # Foundations
Finite hypergraphs, renewal data, partner products, aggregate hazards, and KS distance. -/

open scoped BigOperators
open Finset

namespace Renewal

/-- A finite hyperedge is represented by the finite set of its vertices. -/
abbrev Hyperedge (V : Type*) := Finset V

/-- The finite collection of admissible hyperedges. -/
abbrev Hypergraph (V : Type*) := Finset (Hyperedge V)

/-- Minimal algebraic data attached to a renewal target.  Analytic compatibility
between the three fields is recorded separately, so finite algebraic results do
not inherit unnecessary measure-theoretic hypotheses. -/
structure RenewalData where
  hazard : ℝ → ℝ
  survival : ℝ → ℝ
  density : ℝ → ℝ

/-- Pointwise compatibility of density, hazard, and survival. -/
def RenewalCompatible (R : RenewalData) : Prop :=
  ∀ t, R.density t = R.hazard t * R.survival t

/-- The product of partner hazards in an incident hyperedge. -/
def partnerProduct {V : Type*} [DecidableEq V]
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (i : V) (σ : Hyperedge V) : ℝ :=
  ∏ j ∈ σ.erase i, hazard j (age j)

/-- The incident partner factor appearing in the multiplicative kernel. -/
def incidentFactor {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (i : V) : ℝ :=
  ∑ σ ∈ H.filter (fun σ => i ∈ σ), C σ * partnerProduct hazard age i σ

/-- Aggregate incident intensity: focal hazard times incident partner factor. -/
def aggregateIncidentHazard {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (i : V) : ℝ :=
  hazard i (age i) * incidentFactor H C hazard age i

@[simp] theorem aggregateIncidentHazard_eq {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V → ℝ)
    (hazard : V → ℝ → ℝ) (age : V → ℝ) (i : V) :
    aggregateIncidentHazard H C hazard age i =
      hazard i (age i) * incidentFactor H C hazard age i := rfl

/-- Kolmogorov--Smirnov distance expressed through survival functions. -/
noncomputable def ksDistance (S₁ S₂ : ℝ → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ t, x = |S₁ t - S₂ t|}

end Renewal
