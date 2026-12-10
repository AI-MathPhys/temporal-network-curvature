import Renewal.FinitePDMP

/-!
# Algebraic core of the attractive graphical coupling

For a nonincreasing hazard, the edge rate is antitone in the coordinatewise
age order.  This file proves that the manuscript's common-rate plus
lower-excess reset rule preserves that order at every deterministic flow and
jump.  Constructing the consistent infinite-volume graphical process remains
a separate project.
-/

open scoped BigOperators

namespace Renewal.FinitePDMP

variable {V : Type*}

theorem ageFlow_mono (x y : V → ℝ) (t : ℝ) (hxy : x ≤ y) :
    ageFlow x t ≤ ageFlow y t := by
  intro u
  simp only [ageFlow]
  linarith [hxy u]

theorem edgeIntensity_antitone
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (x y : V → ℝ) (hxy : x ≤ y) (edge : Hyperedge V) :
    edgeIntensity coefficient hazard y edge ≤
      edgeIntensity coefficient hazard x edge := by
  unfold edgeIntensity
  apply mul_le_mul_of_nonneg_left _ (hcoefficient edge)
  apply Finset.prod_le_prod
  · intro u hu
    exact hhazard u (y u)
  · intro u hu
    exact hanti u (hxy u)

section Reset

variable [DecidableEq V]

theorem resetEdge_mono (edge : Hyperedge V) (x y : V → ℝ) (hxy : x ≤ y) :
    resetEdge edge x ≤ resetEdge edge y := by
  intro u
  by_cases hu : u ∈ edge <;> simp [resetEdge, hu, hxy u]

/-- An excess event in the lower-age copy preserves order because it only
replaces some lower coordinates by zero. -/
theorem resetEdge_lower_le_upper (edge : Hyperedge V) (x y : V → ℝ)
    (hxy : x ≤ y) (hy : ∀ u, 0 ≤ y u) :
    resetEdge edge x ≤ y := by
  intro u
  by_cases hu : u ∈ edge
  · simp [resetEdge, hu, hy u]
  · simpa [resetEdge, hu] using hxy u

/-- One mark of the attractive basic coupling: a common event resets both
copies, while an excess event resets only the lower copy. -/
def attractiveResetPair (edge : Hyperedge V) (common : Bool)
    (pair : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  if common then (resetEdge edge pair.1, resetEdge edge pair.2)
  else (resetEdge edge pair.1, pair.2)

theorem attractiveResetPair_preserves_order
    (edge : Hyperedge V) (common : Bool) (x y : V → ℝ)
    (hxy : x ≤ y) (hy : ∀ u, 0 ≤ y u) :
    (attractiveResetPair edge common (x, y)).1 ≤
      (attractiveResetPair edge common (x, y)).2 := by
  cases common
  · exact resetEdge_lower_le_upper edge x y hxy hy
  · exact resetEdge_mono edge x y hxy

end Reset

/-- Exact common/excess decomposition of the ordered edge rates. -/
theorem attractive_edge_rate_decomposition
    (coefficient : Hyperedge V → ℝ) (hazard : V → ℝ → ℝ)
    (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hhazard : ∀ u a, 0 ≤ hazard u a)
    (hanti : ∀ u, Antitone (hazard u))
    (x y : V → ℝ) (hxy : x ≤ y) (edge : Hyperedge V) :
    0 ≤ edgeIntensity coefficient hazard y edge ∧
      0 ≤ edgeIntensity coefficient hazard x edge -
        edgeIntensity coefficient hazard y edge ∧
      edgeIntensity coefficient hazard y edge +
          (edgeIntensity coefficient hazard x edge -
            edgeIntensity coefficient hazard y edge) =
        edgeIntensity coefficient hazard x edge := by
  have horder := edgeIntensity_antitone coefficient hazard hcoefficient
    hhazard hanti x y hxy edge
  exact ⟨edgeIntensity_nonneg coefficient hazard hcoefficient hhazard y edge,
    sub_nonneg.mpr horder, by ring⟩

/-! ## Finite graphical schedules -/

inductive AttractiveOperation (V : Type*) where
  | flow (gap : ℝ)
  | commonReset (edge : Hyperedge V)
  | lowerReset (edge : Hyperedge V)

def AttractiveOperation.Valid (op : AttractiveOperation V) : Prop :=
  match op with
  | .flow gap => 0 ≤ gap
  | .commonReset _ => True
  | .lowerReset _ => True

def OrderedNonnegativePair (pair : (V → ℝ) × (V → ℝ)) : Prop :=
  (∀ u, 0 ≤ pair.1 u) ∧ pair.1 ≤ pair.2

theorem OrderedNonnegativePair.upper_nonneg
    {pair : (V → ℝ) × (V → ℝ)} (hpair : OrderedNonnegativePair pair) :
    ∀ u, 0 ≤ pair.2 u := by
  intro u
  exact (hpair.1 u).trans (hpair.2 u)

section GraphicalSchedule

variable [DecidableEq V]

def applyAttractiveOperation (op : AttractiveOperation V)
    (pair : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  match op with
  | .flow gap => (ageFlow pair.1 gap, ageFlow pair.2 gap)
  | .commonReset edge => (resetEdge edge pair.1, resetEdge edge pair.2)
  | .lowerReset edge => (resetEdge edge pair.1, pair.2)

theorem applyAttractiveOperation_preserves_order
    (op : AttractiveOperation V) (pair : (V → ℝ) × (V → ℝ))
    (hop : op.Valid) (hpair : OrderedNonnegativePair pair) :
    OrderedNonnegativePair (applyAttractiveOperation op pair) := by
  cases op with
  | flow gap =>
      constructor
      · intro u
        simp only [applyAttractiveOperation, ageFlow]
        exact add_nonneg (hpair.1 u) hop
      · exact ageFlow_mono pair.1 pair.2 gap hpair.2
  | commonReset edge =>
      constructor
      · intro u
        by_cases hu : u ∈ edge
        · simp [applyAttractiveOperation, resetEdge, hu]
        · simpa [applyAttractiveOperation, resetEdge, hu] using hpair.1 u
      · exact resetEdge_mono edge pair.1 pair.2 hpair.2
  | lowerReset edge =>
      constructor
      · intro u
        by_cases hu : u ∈ edge
        · simp [applyAttractiveOperation, resetEdge, hu]
        · simpa [applyAttractiveOperation, resetEdge, hu] using hpair.1 u
      · exact resetEdge_lower_le_upper edge pair.1 pair.2 hpair.2
          hpair.upper_nonneg

def applyAttractiveSchedule (operations : List (AttractiveOperation V))
    (pair : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  operations.foldl (fun current op => applyAttractiveOperation op current) pair

/-- Every finite valid graphical schedule preserves pathwise age order.  This
is the deterministic induction used on each finite space--time window of the
infinite-volume construction. -/
theorem applyAttractiveSchedule_preserves_order
    (operations : List (AttractiveOperation V))
    (hoperations : ∀ op ∈ operations, op.Valid)
    (pair : (V → ℝ) × (V → ℝ))
    (hpair : OrderedNonnegativePair pair) :
    OrderedNonnegativePair (applyAttractiveSchedule operations pair) := by
  induction operations generalizing pair with
  | nil => simpa [applyAttractiveSchedule] using hpair
  | cons op operations ih =>
      rw [applyAttractiveSchedule, List.foldl_cons]
      apply ih
      · intro next hnext
        exact hoperations next (by simp [hnext])
      · exact applyAttractiveOperation_preserves_order op pair
          (hoperations op (by simp)) hpair

end GraphicalSchedule

end Renewal.FinitePDMP
