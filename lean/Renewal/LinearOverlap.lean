import Renewal.AgePDEContraction
import Renewal.TransportReward

/-!
# Linear overlap transport

This file formalizes the finite capacitated transport functional used in the
manuscript's linearized shape-mode discussion.  The two conclusions below are
pure finite optimization facts: a collective incidence mode has no negative
capacity, whereas one oppositely signed overlapping edge pair gives a
strictly positive feasible reward.
-/

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

namespace Renewal
namespace LinearOverlap

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- The edge coordinate `(Hᵀ z)\_e`. -/
def incidenceCoordinate (edge : E → Finset V) (z : V → ℝ) (e : E) : ℝ :=
  ∑ u ∈ edge e, z u

/-- Positive residual capacity on the first side of the transport problem. -/
def positiveCapacity (edge : E → Finset V) (z : V → ℝ) (e : E) : ℝ :=
  max (incidenceCoordinate edge z e) 0

/-- Negative residual capacity on the second side of the transport problem. -/
def negativeCapacity (edge : E → Finset V) (z : V → ℝ) (e : E) : ℝ :=
  max (-incidenceCoordinate edge z e) 0

/-- The reset-aware overlap reward between two edge firings. -/
def overlapReward (edge : E → Finset V) (weight : V → ℝ)
    (eta age : ℝ) (e f : E) : ℝ :=
  2 * AgePDE.boundedAgeCost eta 0 age * ∑ u ∈ edge e ∩ edge f, weight u

/-- Feasibility for a finite transport problem with row and column capacity
inequalities (rather than prescribed equal marginals). -/
def CapacityFeasible (row column : E → ℝ) (plan : E → E → ℝ) : Prop :=
  (∀ e f, 0 ≤ plan e f) ∧
  (∀ e, ∑ f, plan e f ≤ row e) ∧
  (∀ f, ∑ e, plan e f ≤ column f)

/-- Values attained by feasible capacitated plans. -/
def capacityRewardValues (row column : E → ℝ) (reward : E → E → ℝ) :
    Set ℝ :=
  {value | ∃ plan, CapacityFeasible row column plan ∧
    Renewal.TransportOptimization.rewardValue plan reward = value}

theorem zeroPlan_feasible (row column : E → ℝ)
    (hrow : ∀ e, 0 ≤ row e) (hcolumn : ∀ f, 0 ≤ column f) :
    CapacityFeasible row column (fun _ _ ↦ 0) := by
  refine ⟨fun _ _ ↦ le_rfl, ?_, ?_⟩
  · intro e
    simpa using hrow e
  · intro f
    simpa using hcolumn f

theorem capacityRewardValues_nonempty (row column : E → ℝ)
    (reward : E → E → ℝ)
    (hrow : ∀ e, 0 ≤ row e) (hcolumn : ∀ f, 0 ≤ column f) :
    (capacityRewardValues row column reward).Nonempty := by
  refine ⟨0, fun _ _ ↦ 0, zeroPlan_feasible row column hrow hcolumn, ?_⟩
  simp [Renewal.TransportOptimization.rewardValue]

theorem plan_entry_le_row {row column : E → ℝ} {plan : E → E → ℝ}
    (hplan : CapacityFeasible row column plan) (e f : E) : plan e f ≤ row e := by
  exact le_trans (Finset.single_le_sum (fun j _ ↦ hplan.1 e j) (Finset.mem_univ f))
    (hplan.2.1 e)

theorem capacityRewardValues_bddAbove (row column : E → ℝ)
    (reward : E → E → ℝ) :
    BddAbove (capacityRewardValues row column reward) := by
  refine ⟨∑ e, row e * ∑ f, |reward e f|, ?_⟩
  rintro value ⟨plan, hplan, rfl⟩
  unfold Renewal.TransportOptimization.rewardValue
  apply Finset.sum_le_sum
  intro e _
  calc
    ∑ f, plan e f * reward e f ≤
        ∑ f, row e * |reward e f| := by
      apply Finset.sum_le_sum
      intro f _
      calc
        plan e f * reward e f ≤ plan e f * |reward e f| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hplan.1 e f)
        _ ≤ row e * |reward e f| :=
          mul_le_mul_of_nonneg_right (plan_entry_le_row hplan e f) (abs_nonneg _)
    _ = row e * ∑ f, |reward e f| := by rw [Finset.mul_sum]

/-- The manuscript's finite linear overlap functional. -/
noncomputable def linearOverlapFunctional (edge : E → Finset V)
    (weight : V → ℝ) (eta age : ℝ) (z : V → ℝ) : ℝ :=
  sSup (capacityRewardValues (positiveCapacity edge z) (negativeCapacity edge z)
    (overlapReward edge weight eta age))

theorem positiveCapacity_nonneg (edge : E → Finset V) (z : V → ℝ) (e : E) :
    0 ≤ positiveCapacity edge z e := le_max_right _ _

theorem negativeCapacity_nonneg (edge : E → Finset V) (z : V → ℝ) (e : E) :
    0 ≤ negativeCapacity edge z e := le_max_right _ _

/-- A uniform hyperedge sends the collective vector to the constant edge
coordinate `m`. -/
theorem incidenceCoordinate_one (edge : E → Finset V) (m : ℕ)
    (huniform : ∀ e, (edge e).card = m) (e : E) :
    incidenceCoordinate edge (fun _ ↦ 1) e = m := by
  simp [incidenceCoordinate, huniform e]

/-- Collective modes have zero overlap-transport value. -/
theorem collective_mode_zero (edge : E → Finset V) (weight : V → ℝ)
    (eta age : ℝ) (m : ℕ) (huniform : ∀ e, (edge e).card = m) :
    linearOverlapFunctional edge weight eta age (fun _ ↦ 1) = 0 := by
  let row := positiveCapacity edge (fun _ ↦ (1 : ℝ))
  let column := negativeCapacity edge (fun _ ↦ (1 : ℝ))
  let reward := overlapReward edge weight eta age
  have hcolumn : ∀ f, column f = 0 := by
    intro f
    simp [column, negativeCapacity, incidenceCoordinate_one edge m huniform f]
  have hvalues : capacityRewardValues row column reward = {0} := by
    ext value
    constructor
    · rintro ⟨plan, hplan, hvalue⟩
      have hzero : ∀ e f, plan e f = 0 := by
        intro e f
        apply le_antisymm
        · exact le_trans
            (Finset.single_le_sum (fun i _ ↦ hplan.1 i f) (Finset.mem_univ e))
            ((hplan.2.2 f).trans_eq (hcolumn f))
        · exact hplan.1 e f
      have hrewardZero : Renewal.TransportOptimization.rewardValue plan reward = 0 := by
        simp [Renewal.TransportOptimization.rewardValue, hzero]
      change value = 0
      exact hvalue.symm.trans hrewardZero
    · intro hvalue
      change value = 0 at hvalue
      have hv : value = 0 := hvalue
      subst value
      refine ⟨fun _ _ ↦ 0, zeroPlan_feasible row column ?_ ?_, ?_⟩
      · exact positiveCapacity_nonneg edge _
      · intro f
        rw [hcolumn f]
      · simp [Renewal.TransportOptimization.rewardValue]
  change sSup (capacityRewardValues row column reward) = 0
  rw [hvalues]
  exact csSup_singleton 0

/-- One oppositely signed overlapping edge pair gives a strictly positive
overlap-transport value. -/
theorem overlap_visible_shape_mode_positive
    (edge : E → Finset V) (weight : V → ℝ) (eta age : ℝ) (z : V → ℝ)
    (heta : 0 < eta) (hage : 0 < age) (hweight : ∀ u, 0 < weight u)
    (e f : E) (he : 0 < incidenceCoordinate edge z e)
    (hf : incidenceCoordinate edge z f < 0)
    (hoverlap : (edge e ∩ edge f).Nonempty) :
    0 < linearOverlapFunctional edge weight eta age z := by
  let row := positiveCapacity edge z
  let column := negativeCapacity edge z
  let reward := overlapReward edge weight eta age
  let delta := min (row e) (column f)
  have hrowe : 0 < row e := by simp [row, positiveCapacity, he]
  have hcolumnf : 0 < column f := by simp [column, negativeCapacity, hf]
  have hdelta : 0 < delta := lt_min hrowe hcolumnf
  let plan : E → E → ℝ := fun i j ↦ if i = e ∧ j = f then delta else 0
  have hplan : CapacityFeasible row column plan := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      simp only [plan]
      split_ifs
      · exact hdelta.le
      · exact le_rfl
    · intro i
      by_cases hi : i = e
      · subst i
        simp [plan, delta]
      · simp [plan, hi]
        exact positiveCapacity_nonneg edge z i
    · intro j
      by_cases hj : j = f
      · subst j
        simp [plan, delta]
      · simp [plan, hj]
        exact negativeCapacity_nonneg edge z j
  have hcost : 0 < AgePDE.boundedAgeCost eta 0 age := by
    have habs : |(0 : ℝ) - age| = age := by
      rw [abs_sub_comm, sub_zero, abs_of_pos hage]
    rw [AgePDE.boundedAgeCost, habs]
    exact lt_min zero_lt_one (mul_pos heta hage)
  have hsum : 0 < ∑ u ∈ edge e ∩ edge f, weight u := by
    exact Finset.sum_pos (fun u _ ↦ hweight u) hoverlap
  have hreward : 0 < reward e f := by
    exact mul_pos (mul_pos (by norm_num) hcost) hsum
  have hvalue : Renewal.TransportOptimization.rewardValue plan reward = delta * reward e f := by
    unfold Renewal.TransportOptimization.rewardValue
    calc
      (∑ i, ∑ j, plan i j * reward i j) =
          ∑ j, plan e j * reward e j := by
        apply Finset.sum_eq_single e
        · intro i _ hie
          simp [plan, hie]
        · simp
      _ = plan e f * reward e f := by
        apply Finset.sum_eq_single f
        · intro j _ hjf
          simp [plan, hjf]
        · simp
      _ = delta * reward e f := by simp [plan]
  have hmember : delta * reward e f ∈ capacityRewardValues row column reward := by
    exact ⟨plan, hplan, hvalue⟩
  have hbdd := capacityRewardValues_bddAbove row column reward
  have hle : delta * reward e f ≤
      sSup (capacityRewardValues row column reward) := le_csSup hbdd hmember
  have hpositive : 0 < delta * reward e f := mul_pos hdelta hreward
  exact hpositive.trans_le hle

/-- Exact finite content of the manuscript corollary: collective modes are
invisible, while every overlap-visible oppositely signed shape mode has a
strict transport gain. -/
theorem collective_shape_ot
    (edge : E → Finset V) (weight : V → ℝ) (eta age : ℝ) (m : ℕ)
    (huniform : ∀ e, (edge e).card = m)
    (heta : 0 < eta) (hage : 0 < age) (hweight : ∀ u, 0 < weight u) :
    linearOverlapFunctional edge weight eta age (fun _ ↦ 1) = 0 ∧
      ∀ (z : V → ℝ) (e f : E),
        0 < incidenceCoordinate edge z e →
        incidenceCoordinate edge z f < 0 →
        (edge e ∩ edge f).Nonempty →
        0 < linearOverlapFunctional edge weight eta age z := by
  refine ⟨collective_mode_zero edge weight eta age m huniform, ?_⟩
  intro z e f he hf hoverlap
  exact overlap_visible_shape_mode_positive edge weight eta age z heta hage hweight
    e f he hf hoverlap

end LinearOverlap
end Renewal
