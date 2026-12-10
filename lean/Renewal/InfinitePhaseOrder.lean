import Renewal.InfiniteMergedProcess

/-!
# Order and disagreement principles for infinite-volume phases

This file isolates the deterministic order-theoretic conclusions used after
an infinite-volume graphical process and its invariant extremal laws have been
constructed.  No existence or invariance assumption is hidden here: those are
explicit premises, while the extremal-uniqueness and disagreement-erasure
arguments are fully kernel-checked.
-/

open Filter
open scoped Topology

namespace Renewal.InfinitePhaseOrder

/-- Fixed points of an abstract phase evolution. -/
def IsInvariant {Phase : Type*} (evolution : Phase → Phase)
    (phase : Phase) : Prop :=
  evolution phase = phase

/-- If two invariant extremal phases sandwich every invariant phase, then
equality of the extremal pair is equivalent to uniqueness of the invariant
phase.  This is the order-theoretic final step in the manuscript's extremal
phase theorem. -/
theorem extremal_eq_iff_unique_invariant
    {Phase : Type*} [PartialOrder Phase]
    (evolution : Phase → Phase) (lower upper : Phase)
    (hlower : IsInvariant evolution lower)
    (hupper : IsInvariant evolution upper)
    (hsandwich : ∀ phase, IsInvariant evolution phase →
      lower ≤ phase ∧ phase ≤ upper) :
    lower = upper ↔ ∃! phase, IsInvariant evolution phase := by
  constructor
  · intro hextremal
    refine ⟨lower, hlower, ?_⟩
    intro phase hphase
    have hbounds := hsandwich phase hphase
    exact le_antisymm (hextremal ▸ hbounds.2) hbounds.1
  · rintro ⟨phase, hphase, hunique⟩
    rw [hunique lower hlower, hunique upper hupper]

/-- A monotone lower/upper boundary chain automatically sandwiches every
intermediate phase at each finite volume. -/
theorem four_phase_boundary_chain
    {Phase : Type*} [Preorder Phase]
    {lowerL lowerNext upperNext upperL phase : Phase}
    (hchain :
      lowerL ≤ lowerNext ∧ lowerNext ≤ upperNext ∧ upperNext ≤ upperL)
    (hphase : lowerNext ≤ phase ∧ phase ≤ upperNext) :
    lowerL ≤ phase ∧ phase ≤ upperL := by
  exact ⟨hchain.1.trans hphase.1, hphase.2.trans hchain.2.2⟩

/-- The scalar core of disagreement erasure.  If nonnegative disagreement
probabilities approach their supremum and stationary balance bounds erasure
by a strictly smaller creation coefficient, then the supremum and every
coordinate disagreement vanish. -/
theorem disagreement_vanishes_of_uniform_stationary_balance
    {V : Type*} [Nonempty V]
    (p : V → ℝ) (pStar erase creation : ℝ)
    (hpNonneg : ∀ u, 0 ≤ p u)
    (hpUpper : ∀ u, p u ≤ pStar)
    (hpStarNonneg : 0 ≤ pStar)
    (happroach : ∃ vertices : ℕ → V,
      Tendsto (fun n => p (vertices n)) atTop (𝓝 pStar))
    (hbalance : ∀ u, erase * p u ≤ creation * pStar)
    (hstrict : creation < erase) :
    pStar = 0 ∧ ∀ u, p u = 0 := by
  obtain ⟨vertices, hvertices⟩ := happroach
  have hscaled :
      Tendsto (fun n => erase * p (vertices n))
        atTop (𝓝 (erase * pStar)) :=
    tendsto_const_nhds.mul hvertices
  have hlimit : erase * pStar ≤ creation * pStar :=
    le_of_tendsto' hscaled fun n => hbalance (vertices n)
  have hpStarZero : pStar = 0 := by
    nlinarith
  refine ⟨hpStarZero, ?_⟩
  intro u
  apply le_antisymm
  · simpa [hpStarZero] using hpUpper u
  · exact hpNonneg u

/-- The manuscript's local stationary generator balance implies the uniform
scalar inequality required by `disagreement_vanishes_of_uniform_stationary_balance`.
The variable `neighborMass u` represents the double incident-edge sum of
neighbor disagreement probabilities. -/
theorem stationary_generator_balance_to_uniform
    {V : Type*}
    (p neighborMass degree : V → ℝ)
    (pStar qMinus contrast branch dMin dMax : ℝ)
    (hqMinus : 0 ≤ qMinus) (hcontrast : 0 ≤ contrast)
    (hbranch : 0 ≤ branch)
    (hpNonneg : ∀ u, 0 ≤ p u)
    (hpStarNonneg : 0 ≤ pStar)
    (hdegreeLower : ∀ u, dMin ≤ degree u)
    (hdegreeUpper : ∀ u, degree u ≤ dMax)
    (hneighbor : ∀ u,
      neighborMass u ≤ branch * degree u * pStar)
    (hstationary : ∀ u,
      0 ≤ -(qMinus * degree u * p u) +
        contrast * neighborMass u) :
    ∀ u,
      (qMinus * dMin) * p u ≤
        (contrast * branch * dMax) * pStar := by
  intro u
  have herase :
      qMinus * dMin * p u ≤ qMinus * degree u * p u := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hdegreeLower u) hqMinus)
      (hpNonneg u)
  have hcreate :
      contrast * neighborMass u ≤
          contrast * (branch * degree u * pStar) :=
    mul_le_mul_of_nonneg_left (hneighbor u) hcontrast
  have hdegree :
      branch * degree u * pStar ≤ branch * dMax * pStar := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hdegreeUpper u) hbranch)
      hpStarNonneg
  calc
    (qMinus * dMin) * p u =
        qMinus * dMin * p u := by ring
    _ ≤ qMinus * degree u * p u := herase
    _ ≤ contrast * neighborMass u := by
      linarith [hstationary u]
    _ ≤ contrast * (branch * degree u * pStar) := hcreate
    _ ≤ contrast * (branch * dMax * pStar) :=
      mul_le_mul_of_nonneg_left hdegree hcontrast
    _ = (contrast * branch * dMax) * pStar := by ring

/-- Complete disagreement-erasure conclusion from the stationary local
balance and the strict manuscript coefficient inequality. -/
theorem disagreement_erasure_uniqueness_core
    {V : Type*} [Nonempty V]
    (p neighborMass degree : V → ℝ)
    (pStar qMinus contrast branch dMin dMax : ℝ)
    (hqMinus : 0 ≤ qMinus) (hcontrast : 0 ≤ contrast)
    (hbranch : 0 ≤ branch)
    (hpNonneg : ∀ u, 0 ≤ p u)
    (hpUpper : ∀ u, p u ≤ pStar)
    (hpStarNonneg : 0 ≤ pStar)
    (happroach : ∃ vertices : ℕ → V,
      Tendsto (fun n => p (vertices n)) atTop (𝓝 pStar))
    (hdegreeLower : ∀ u, dMin ≤ degree u)
    (hdegreeUpper : ∀ u, degree u ≤ dMax)
    (hneighbor : ∀ u,
      neighborMass u ≤ branch * degree u * pStar)
    (hstationary : ∀ u,
      0 ≤ -(qMinus * degree u * p u) +
        contrast * neighborMass u)
    (hstrict : contrast * branch * dMax < qMinus * dMin) :
    pStar = 0 ∧ ∀ u, p u = 0 := by
  apply disagreement_vanishes_of_uniform_stationary_balance
    p pStar (qMinus * dMin) (contrast * branch * dMax)
    hpNonneg hpUpper hpStarNonneg happroach
  · exact stationary_generator_balance_to_uniform
      p neighborMass degree pStar qMinus contrast branch dMin dMax
      hqMinus hcontrast hbranch hpNonneg hpStarNonneg
      hdegreeLower hdegreeUpper hneighbor hstationary
  · exact hstrict

/-- Cancellation of the common positive coefficient and regular degree in
the homogeneous product-rate specialization. -/
theorem homogeneous_disagreement_gap_iff
    (coefficient degree hazardMinus hazardPlus : ℝ)
    (order : ℕ)
    (hcoefficient : 0 < coefficient) (hdegree : 0 < degree) :
    (order : ℝ) * coefficient *
          (hazardPlus ^ order - hazardMinus ^ order) * degree <
        coefficient * hazardMinus ^ order * degree ↔
      (order : ℝ) *
          (hazardPlus ^ order - hazardMinus ^ order) <
        hazardMinus ^ order := by
  constructor <;> intro h
  · have hnormalized :
        (coefficient * ((order : ℝ) *
            (hazardPlus ^ order - hazardMinus ^ order))) * degree <
          (coefficient * hazardMinus ^ order) * degree := by
      calc
        (coefficient * ((order : ℝ) *
            (hazardPlus ^ order - hazardMinus ^ order))) * degree =
            (order : ℝ) * coefficient *
              (hazardPlus ^ order - hazardMinus ^ order) * degree := by ring
        _ < coefficient * hazardMinus ^ order * degree := h
        _ = (coefficient * hazardMinus ^ order) * degree := by ring
    have hcancelDegree :=
      lt_of_mul_lt_mul_right hnormalized hdegree.le
    exact lt_of_mul_lt_mul_left (by
      simpa [mul_assoc] using hcancelDegree) hcoefficient.le
  · have hcoefficientGap :
        coefficient * ((order : ℝ) *
            (hazardPlus ^ order - hazardMinus ^ order)) <
          coefficient * hazardMinus ^ order :=
      mul_lt_mul_of_pos_left h hcoefficient
    have hdegreeGap :
        (coefficient * ((order : ℝ) *
            (hazardPlus ^ order - hazardMinus ^ order))) * degree <
          (coefficient * hazardMinus ^ order) * degree :=
      mul_lt_mul_of_pos_right hcoefficientGap hdegree
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdegreeGap

end Renewal.InfinitePhaseOrder
