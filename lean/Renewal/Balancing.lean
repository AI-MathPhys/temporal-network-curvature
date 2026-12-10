import Renewal.Foundations
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Static balancing
Finite algebra for nodewise balancing and mean aggregate-hazard preservation. -/

open scoped BigOperators
open Finset
open MeasureTheory

namespace Renewal

/-- Static balancing at a node, written only in terms of mean partner products. -/
def BalancedAt {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V → ℝ)
    (partnerMean : V → Hyperedge V → ℝ) (i : V) : Prop :=
  ∑ σ ∈ H.filter (fun σ => i ∈ σ), C σ * partnerMean i σ = 1

/-- Static balancing at every node. -/
def Balanced {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V → ℝ)
    (partnerMean : V → Hyperedge V → ℝ) : Prop :=
  ∀ i, BalancedAt H C partnerMean i

/-- Algebraic core of static mean aggregate-hazard preservation. -/
theorem static_mean_preservation {V : Type*} [DecidableEq V]
    (H : Hypergraph V) (C : Hyperedge V → ℝ)
    (partnerMean : V → Hyperedge V → ℝ)
    (targetHazard : V → ℝ → ℝ) (i : V) (a : ℝ)
    (hbal : BalancedAt H C partnerMean i) :
    targetHazard i a *
      (∑ σ ∈ H.filter (fun σ => i ∈ σ), C σ * partnerMean i σ)
      = targetHazard i a := by
  rw [hbal]
  ring

/-- In a homogeneous regular model, the coefficient `1/(d R)` balances `d`
identical mean partner products `R`. -/
theorem homogeneous_normalization
    (d : ℕ) (R : ℝ) (hd : 0 < d) (hR : R ≠ 0) :
    (d : ℝ) * ((1 : ℝ) / ((d : ℝ) * R)) * R = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  field_simp [hd0, hR]

/-- The finitely generated nonnegative cone spanned by the columns of `B`. -/
def nonnegativeColumnCone {I J : Type*} [Fintype J]
    (B : I → J → ℝ) : Set (I → ℝ) :=
  {y | ∃ C : J → ℝ, (∀ j, 0 ≤ C j) ∧
    ∀ i, y i = ∑ j, B i j * C j}

/-- Feasibility of the finite static balancing equations `B C = 1`, with
nonnegative coefficients. -/
def MatrixBalancingFeasible {I J : Type*} [Fintype J]
    (B : I → J → ℝ) : Prop :=
  ∃ C : J → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ i, ∑ j, B i j * C j = 1

theorem balancingFeasible_iff_mem_columnCone
    {I J : Type*} [Fintype J] (B : I → J → ℝ) :
    MatrixBalancingFeasible B ↔
      (fun _ : I => (1 : ℝ)) ∈ nonnegativeColumnCone B := by
  constructor
  · rintro ⟨C, hC, hbal⟩
    exact ⟨C, hC, fun i => (hbal i).symm⟩
  · rintro ⟨C, hC, hcone⟩
    exact ⟨C, hC, fun i => (hcone i).symm⟩

/-- Both claims in the manuscript's finite balancing-feasibility proposition:
feasibility is cone membership, and the regular homogeneous coefficient is
exactly normalized. -/
theorem balancing_feasibility_and_homogeneous_normalization
    {I J : Type*} [Fintype J] (B : I → J → ℝ)
    (d : ℕ) (R : ℝ) (hd : 0 < d) (hR : R ≠ 0) :
    (MatrixBalancingFeasible B ↔
      (fun _ : I => (1 : ℝ)) ∈ nonnegativeColumnCone B) ∧
    (d : ℝ) * ((1 : ℝ) / ((d : ℝ) * R)) * R = 1 :=
  ⟨balancingFeasible_iff_mem_columnCone B,
    homogeneous_normalization d R hd hR⟩

/-- The balancing theorem remains valid with an explicit deterministic defect. -/
theorem approximate_mean_preservation
    (rate z ε : ℝ) (hz : z = 1 + ε) :
    rate * z - rate = rate * ε := by
  rw [hz]
  ring

/-- Probability-level form of static mean preservation.  The measure `μ`
is the conditional partner law at a fixed focal age.  This formulation avoids
conditioning on the generally null event `Aᵢ = a` and instead takes a regular
conditional law as the mathematical input.

This is the expectation calculation in `thm:sup-static-mean-preservation`:
the only probabilistic assumptions needed by the proof are integrability and
the specified partner-product means. -/
theorem static_mean_preservation_integral
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Hypergraph V) (C : Hyperedge V → ℝ)
    (partnerMean : V → Hyperedge V → ℝ)
    (partnerProductValue : Ω → V → Hyperedge V → ℝ)
    (targetHazard : V → ℝ → ℝ) (i : V) (a : ℝ)
    (hbal : BalancedAt H C partnerMean i)
    (hInt : ∀ σ ∈ H.filter (fun σ => i ∈ σ),
      Integrable (fun ω => partnerProductValue ω i σ) μ)
    (hMean : ∀ σ ∈ H.filter (fun σ => i ∈ σ),
      ∫ ω, partnerProductValue ω i σ ∂μ = partnerMean i σ) :
    ∫ ω, targetHazard i a *
        (∑ σ ∈ H.filter (fun σ => i ∈ σ), C σ * partnerProductValue ω i σ) ∂μ
      = targetHazard i a := by
  rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_finsetSum]
  · calc
      targetHazard i a * (∑ σ ∈ H.filter (fun σ => i ∈ σ),
          ∫ ω, C σ * partnerProductValue ω i σ ∂μ)
          = targetHazard i a *
              (∑ σ ∈ H.filter (fun σ => i ∈ σ), C σ * partnerMean i σ) := by
                congr 1
                apply Finset.sum_congr rfl
                intro σ hσ
                rw [MeasureTheory.integral_const_mul, hMean σ hσ]
      _ = targetHazard i a :=
        static_mean_preservation H C partnerMean targetHazard i a hbal
  · intro σ hσ
    exact (hInt σ hσ).const_mul (C σ)

end Renewal
