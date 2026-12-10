import Renewal.Foundations

/-! # Finite reset-coupling reward

The metric-drift gain obtained by pairing two reset jumps is supported exactly
on the intersection of their hyperedges.  This is the finite algebraic core of
the manuscript's exact overlap-reward lemma.
-/

open scoped BigOperators
open Finset

namespace Renewal.TransportReward

variable {V A : Type*} [Fintype V] [DecidableEq V] [Zero A]

/-- Reset every coordinate in `e` to the distinguished reset state. -/
def reset (e : Finset V) (x : V → A) (u : V) : A :=
  if u ∈ e then 0 else x u

/-- A coordinate-additive weighted cost. -/
def weightedCost (weight : V → ℝ) (cost : A → A → ℝ)
    (x y : V → A) : ℝ :=
  ∑ u, weight u * cost (x u) (y u)

/-- Gain from pairing resets of `e` and `f` instead of applying them as two
separate one-sided jumps. -/
def overlapReward (weight : V → ℝ) (cost : A → A → ℝ)
    (e f : Finset V) (x y : V → A) : ℝ :=
  ∑ u, ((weight u * cost (reset e x u) (y u) - weight u * cost (x u) (y u)) +
      (weight u * cost (x u) (reset f y u) - weight u * cost (x u) (y u)) -
      (weight u * cost (reset e x u) (reset f y u) -
        weight u * cost (x u) (y u)))

/-- The triangle slack through the reset state. -/
def triangleSlack (cost : A → A → ℝ) (a b : A) : ℝ :=
  cost 0 b + cost a 0 - cost a b

/-- Exact coordinatewise cancellation: only coordinates reset by both jumps
contribute to the pairing reward. -/
theorem overlapReward_eq_intersection
    (weight : V → ℝ) (cost : A → A → ℝ)
    (hzero : cost 0 0 = 0)
    (e f : Finset V) (x y : V → A) :
    overlapReward weight cost e f x y =
      ∑ u ∈ e ∩ f, weight u * triangleSlack cost (x u) (y u) := by
  classical
  unfold overlapReward
  calc
    (∑ u, ((weight u * cost (reset e x u) (y u) - weight u * cost (x u) (y u)) +
        (weight u * cost (x u) (reset f y u) - weight u * cost (x u) (y u)) -
        (weight u * cost (reset e x u) (reset f y u) -
          weight u * cost (x u) (y u)))) =
        ∑ u ∈ e ∩ f, ((weight u * cost (reset e x u) (y u) - weight u * cost (x u) (y u)) +
            (weight u * cost (x u) (reset f y u) - weight u * cost (x u) (y u)) -
            (weight u * cost (reset e x u) (reset f y u) -
              weight u * cost (x u) (y u))) := by
      symm
      apply Finset.sum_subset (by simp)
      intro u _ hu
      by_cases hue : u ∈ e
      · have huf : u ∉ f := by
          intro huf
          exact hu (Finset.mem_inter.mpr ⟨hue, huf⟩)
        simp [reset, hue, huf]
      · simp [reset, hue]
    _ = ∑ u ∈ e ∩ f, weight u * triangleSlack cost (x u) (y u) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hue : u ∈ e := Finset.mem_of_mem_inter_left hu
      have huf : u ∈ f := Finset.mem_of_mem_inter_right hu
      simp [reset, triangleSlack, hue, huf, hzero]
      ring

/-- For a genuine metric, every coordinate triangle slack is nonnegative. -/
theorem triangleSlack_dist_nonneg [PseudoMetricSpace A] (a b : A) :
    0 ≤ triangleSlack dist a b := by
  unfold triangleSlack
  linarith [dist_triangle a 0 b]

/-- The exact overlap reward for a weighted metric is nonnegative when all
coordinate weights are nonnegative. -/
theorem exact_overlap_reward [PseudoMetricSpace A]
    (weight : V → ℝ) (hweight : ∀ u, 0 ≤ weight u)
    (e f : Finset V) (x y : V → A) :
    overlapReward weight dist e f x y =
        ∑ u ∈ e ∩ f, weight u * triangleSlack dist (x u) (y u) ∧
      0 ≤ overlapReward weight dist e f x y := by
  rw [overlapReward_eq_intersection weight dist (dist_self 0)]
  refine ⟨rfl, Finset.sum_nonneg fun u _ => ?_⟩
  exact mul_nonneg (hweight u) (triangleSlack_dist_nonneg (x u) (y u))

/-- An overlap reward is bounded by the diagonal reward of its right edge. -/
theorem overlapReward_le_right_diagonal [PseudoMetricSpace A]
    (weight : V → ℝ) (hweight : ∀ u, 0 ≤ weight u)
    (e f : Finset V) (x y : V → A) :
    overlapReward weight dist e f x y ≤
      overlapReward weight dist f f x y := by
  rw [overlapReward_eq_intersection weight dist (dist_self 0),
    overlapReward_eq_intersection weight dist (dist_self 0)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    simp only [Finset.mem_inter] at hu ⊢
    exact ⟨hu.2, hu.2⟩
  · intro u _ _
    exact mul_nonneg (hweight u) (triangleSlack_dist_nonneg (x u) (y u))

/-- An overlap reward is bounded by the diagonal reward of its left edge. -/
theorem overlapReward_le_left_diagonal [PseudoMetricSpace A]
    (weight : V → ℝ) (hweight : ∀ u, 0 ≤ weight u)
    (e f : Finset V) (x y : V → A) :
    overlapReward weight dist e f x y ≤
      overlapReward weight dist e e x y := by
  rw [overlapReward_eq_intersection weight dist (dist_self 0),
    overlapReward_eq_intersection weight dist (dist_self 0)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    simp only [Finset.mem_inter] at hu ⊢
    exact ⟨hu.1, hu.1⟩
  · intro u _ _
    exact mul_nonneg (hweight u) (triangleSlack_dist_nonneg (x u) (y u))

/-! ## Exact common/excess block generator -/

/-- Weighted cost carried by the coordinates of one firing edge. -/
def edgeDisagreementCost (weight : V → ℝ) (cost : A → A → ℝ)
    (edge : Finset V) (x y : V → A) : ℝ :=
  ∑ u ∈ edge, weight u * cost (x u) (y u)

/-- Exact weighted-cost increment when only the first copy fires `edge`. -/
def firstEdgeResetChange (weight : V → ℝ) (cost : A → A → ℝ)
    (edge : Finset V) (x y : V → A) : ℝ :=
  weightedCost weight cost (reset edge x) y - weightedCost weight cost x y

/-- Exact weighted-cost increment when only the second copy fires `edge`. -/
def secondEdgeResetChange (weight : V → ℝ) (cost : A → A → ℝ)
    (edge : Finset V) (x y : V → A) : ℝ :=
  weightedCost weight cost x (reset edge y) - weightedCost weight cost x y

/-- Operational generator of the common/excess coupling on a finite block.
For each edge the common clock has rate `min (rate x edge) (rate y edge)`;
the two excess clocks have the positive parts of the signed rate
differences. -/
def commonExcessBlockGenerator
    (edges : Finset (Finset V)) (rate : (V → A) → Finset V → ℝ)
    (weight : V → ℝ) (cost : A → A → ℝ) (x y : V → A) : ℝ :=
  ∑ edge ∈ edges, (
      min (rate x edge) (rate y edge) *
        (weightedCost weight cost (reset edge x) (reset edge y) -
          weightedCost weight cost x y) +
      max (rate x edge - rate y edge) 0 *
        firstEdgeResetChange weight cost edge x y +
      max (rate y edge - rate x edge) 0 *
        secondEdgeResetChange weight cost edge x y)

/-- A simultaneous reset removes exactly the disagreement cost carried by
the firing edge. -/
theorem weightedCost_common_reset_sub
    (weight : V → ℝ) (cost : A → A → ℝ) (hzero : cost 0 0 = 0)
    (edge : Finset V) (x y : V → A) :
    weightedCost weight cost (reset edge x) (reset edge y) -
        weightedCost weight cost x y =
      -edgeDisagreementCost weight cost edge x y := by
  classical
  unfold weightedCost edgeDisagreementCost
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ u, (weight u * cost (reset edge x u) (reset edge y u) -
        weight u * cost (x u) (y u))) =
        ∑ u ∈ edge,
          (weight u * cost (reset edge x u) (reset edge y u) -
            weight u * cost (x u) (y u)) := by
      symm
      apply Finset.sum_subset (by simp)
      intro u _ hu
      have hue : u ∉ edge := by simpa using hu
      simp [reset, hue]
    _ = ∑ u ∈ edge, -(weight u * cost (x u) (y u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      simp [reset, hu, hzero]
    _ = -(∑ u ∈ edge, weight u * cost (x u) (y u)) := by
      rw [Finset.sum_neg_distrib]

/-- Exact signed block-generator identity from the manuscript.  Negative
one-sided reset increments are retained with their signs; no absolute-value
or positive-part estimate is introduced. -/
theorem exact_signed_block_generator
    (edges : Finset (Finset V)) (rate : (V → A) → Finset V → ℝ)
    (weight : V → ℝ) (cost : A → A → ℝ) (hzero : cost 0 0 = 0)
    (x y : V → A) :
    commonExcessBlockGenerator edges rate weight cost x y =
      -(∑ edge ∈ edges,
          min (rate x edge) (rate y edge) *
            edgeDisagreementCost weight cost edge x y) +
      ∑ edge ∈ edges,
        max (rate x edge - rate y edge) 0 *
          firstEdgeResetChange weight cost edge x y +
      ∑ edge ∈ edges,
        max (rate y edge - rate x edge) 0 *
          secondEdgeResetChange weight cost edge x y := by
  classical
  unfold commonExcessBlockGenerator
  simp_rw [weightedCost_common_reset_sub weight cost hzero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [mul_neg, Finset.sum_neg_distrib]

end Renewal.TransportReward

namespace Renewal.TransportReward

variable {V A : Type*}

/-- Multiplicative firing rate of a finite edge. -/
def multiplicativeEdgeRate (coefficient : Finset V → ℝ)
    (hazard : A → ℝ) (age : V → A) (edge : Finset V) : ℝ :=
  coefficient edge * ∏ u ∈ edge, hazard (age u)

theorem multiplicativeEdgeRate_nonneg
    (coefficient : Finset V → ℝ) (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hazard : A → ℝ) (hhazard : ∀ a, 0 ≤ hazard a)
    (age : V → A) (edge : Finset V) :
    0 ≤ multiplicativeEdgeRate coefficient hazard age edge := by
  exact mul_nonneg (hcoefficient edge)
    (Finset.prod_nonneg fun u _ => hhazard (age u))

/-- Coordinatewise order is inherited by multiplicative edge rates when the
hazard is nonnegative and increasing. -/
theorem multiplicativeEdgeRate_mono
    [Preorder A]
    (coefficient : Finset V → ℝ) (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hazard : A → ℝ) (hhazard : ∀ a, 0 ≤ hazard a) (hmono : Monotone hazard)
    (x y : V → A) (hxy : ∀ u, x u ≤ y u) (edge : Finset V) :
    multiplicativeEdgeRate coefficient hazard x edge ≤
      multiplicativeEdgeRate coefficient hazard y edge := by
  unfold multiplicativeEdgeRate
  apply mul_le_mul_of_nonneg_left _ (hcoefficient edge)
  exact Finset.prod_le_prod
    (fun u _ => hhazard (x u))
    (fun u _ => hmono (hxy u))

/-- Coordinatewise order reverses multiplicative edge rates for a
nonnegative decreasing hazard. -/
theorem multiplicativeEdgeRate_antitone
    [Preorder A]
    (coefficient : Finset V → ℝ) (hcoefficient : ∀ edge, 0 ≤ coefficient edge)
    (hazard : A → ℝ) (hhazard : ∀ a, 0 ≤ hazard a) (hanti : Antitone hazard)
    (x y : V → A) (hxy : ∀ u, x u ≤ y u) (edge : Finset V) :
    multiplicativeEdgeRate coefficient hazard y edge ≤
      multiplicativeEdgeRate coefficient hazard x edge := by
  unfold multiplicativeEdgeRate
  apply mul_le_mul_of_nonneg_left _ (hcoefficient edge)
  exact Finset.prod_le_prod
    (fun u _ => hhazard (y u))
    (fun u _ => hanti (hxy u))

end Renewal.TransportReward

namespace Renewal.TransportOptimization

open scoped BigOperators
open Finset

variable {E F : Type*} [Fintype E] [Fintype F]

/-- Row/column-substochastic transport plans with prescribed capacities. -/
def Feasible (p : E → ℝ) (q : F → ℝ) (plan : E → F → ℝ) : Prop :=
  (∀ e f, 0 ≤ plan e f) ∧
    (∀ e, ∑ f, plan e f ≤ p e) ∧
    (∀ f, ∑ e, plan e f ≤ q f)

/-- Reward of a finite transport plan. -/
def rewardValue (plan : E → F → ℝ) (reward : E → F → ℝ) : ℝ :=
  ∑ e, ∑ f, plan e f * reward e f

/-- A value is the attained maximum transport reward. -/
def IsOptimalReward (p : E → ℝ) (q : F → ℝ)
    (reward : E → F → ℝ) (value : ℝ) : Prop :=
  (∃ plan, Feasible p q plan ∧ rewardValue plan reward = value) ∧
    ∀ plan, Feasible p q plan → rewardValue plan reward ≤ value

/-- The feasible set of the finite row/column-substochastic transport program. -/
def feasibleSet (p : E → ℝ) (q : F → ℝ) : Set (E → F → ℝ) :=
  {plan | Feasible p q plan}

/-- Finite transport feasibility is a closed condition. -/
theorem isClosed_feasibleSet (p : E → ℝ) (q : F → ℝ) :
    IsClosed (feasibleSet p q) := by
  have hentry (e : E) (f : F) : Continuous (fun plan : E → F → ℝ => plan e f) :=
    (continuous_apply f).comp (continuous_apply e)
  have hrow (e : E) : Continuous (fun plan : E → F → ℝ => ∑ f, plan e f) :=
    continuous_finsetSum _ fun f _ => hentry e f
  have hcol (f : F) : Continuous (fun plan : E → F → ℝ => ∑ e, plan e f) :=
    continuous_finsetSum _ fun e _ => hentry e f
  unfold feasibleSet Feasible
  change IsClosed
    ({plan : E → F → ℝ | ∀ e f, 0 ≤ plan e f} ∩
      ({plan | ∀ e, ∑ f, plan e f ≤ p e} ∩
        {plan | ∀ f, ∑ e, plan e f ≤ q f}))
  have hnonneg : IsClosed {plan : E → F → ℝ | ∀ e f, 0 ≤ plan e f} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro e
    rw [Set.setOf_forall]
    exact isClosed_iInter fun f =>
      isClosed_le
        (continuous_const : Continuous (fun _ : E → F → ℝ => (0 : ℝ)))
        (hentry e f)
  have hrows : IsClosed {plan : E → F → ℝ | ∀ e, ∑ f, plan e f ≤ p e} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun e => isClosed_le (hrow e)
      (continuous_const : Continuous (fun _ : E → F → ℝ => p e))
  have hcols : IsClosed {plan : E → F → ℝ | ∀ f, ∑ e, plan e f ≤ q f} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun f => isClosed_le (hcol f)
      (continuous_const : Continuous (fun _ : E → F → ℝ => q f))
  exact hnonneg.inter (hrows.inter hcols)

/-- With nonnegative capacities, the finite feasible transport polytope is compact. -/
theorem isCompact_feasibleSet
    (p : E → ℝ) (q : F → ℝ) :
    IsCompact (feasibleSet p q) := by
  let lower : E → F → ℝ := fun _ _ => 0
  let upper : E → F → ℝ := fun e _ => p e
  refine (isCompact_Icc (a := lower) (b := upper)).of_isClosed_subset
    (isClosed_feasibleSet p q) ?_
  intro plan hplan
  refine ⟨hplan.1, ?_⟩
  intro e f
  calc
    plan e f ≤ ∑ g, plan e g :=
      Finset.single_le_sum (fun g _ => hplan.1 e g) (Finset.mem_univ f)
    _ ≤ p e := hplan.2.1 e

/-- The finite transport reward is a continuous linear expression in the plan. -/
theorem continuous_rewardValue (reward : E → F → ℝ) :
    Continuous (fun plan : E → F → ℝ => rewardValue plan reward) := by
  unfold rewardValue
  apply continuous_finsetSum
  intro e _
  apply continuous_finsetSum
  intro f _
  have hentry : Continuous (fun plan : E → F → ℝ => plan e f) :=
    (continuous_apply f).comp (continuous_apply e)
  exact hentry.mul continuous_const

/-- Feasibility for the dual finite transport program. -/
def DualFeasible (reward : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ) : Prop :=
  (∀ e, 0 ≤ α e) ∧ (∀ f, 0 ≤ β f) ∧
    ∀ e f, reward e f ≤ α e + β f

/-- Objective of the dual finite transport program. -/
def dualValue (p : E → ℝ) (q : F → ℝ)
    (α : E → ℝ) (β : F → ℝ) : ℝ :=
  (∑ e, p e * α e) + ∑ f, q f * β f

/-- A value is an attained minimum of the finite transport dual. -/
def IsOptimalDual (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (value : ℝ) : Prop :=
  (∃ α β, DualFeasible reward α β ∧ dualValue p q α β = value) ∧
    ∀ α β, DualFeasible reward α β → value ≤ dualValue p q α β

/-- A finite, nonnegative upper bound for every reward coefficient. -/
def rewardBound (reward : E → F → ℝ) : ℝ :=
  ∑ e, ∑ f, max (reward e f) 0

theorem rewardBound_nonneg (reward : E → F → ℝ) :
    0 ≤ rewardBound reward :=
  Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ =>
    (show 0 ≤ max (reward e f) 0 from le_max_right _ _)

theorem reward_le_rewardBound (reward : E → F → ℝ) (e : E) (f : F) :
    reward e f ≤ rewardBound reward := by
  calc
    reward e f ≤ max (reward e f) 0 := le_max_left _ _
    _ ≤ ∑ g, max (reward e g) 0 :=
      Finset.single_le_sum (fun g _ => le_max_right _ _) (Finset.mem_univ f)
    _ ≤ ∑ i, ∑ g, max (reward i g) 0 :=
      Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun g _ => le_max_right _ _)
        (Finset.mem_univ e)
    _ = rewardBound reward := rfl

/-- Coordinatewise truncation used to compactify the dual program. -/
def truncateDual (bound : ℝ) (potential : E → ℝ) : E → ℝ :=
  fun e => min (potential e) bound

omit [Fintype E] in theorem truncateDual_nonneg (bound : ℝ) (potential : E → ℝ)
    (hbound : 0 ≤ bound) (hpotential : ∀ e, 0 ≤ potential e) :
    ∀ e, 0 ≤ truncateDual bound potential e := by
  intro e
  exact le_min (hpotential e) hbound

omit [Fintype E] [Fintype F] in
/-- Truncating both dual potentials at a common coefficient bound preserves
dual feasibility. -/
theorem truncateDual_feasible
    (reward : E → F → ℝ) (bound : ℝ)
    (hbound : 0 ≤ bound) (hreward : ∀ e f, reward e f ≤ bound)
    (α : E → ℝ) (β : F → ℝ) (hdual : DualFeasible reward α β) :
    DualFeasible reward (truncateDual bound α) (truncateDual bound β) := by
  refine ⟨truncateDual_nonneg bound α hbound hdual.1,
    truncateDual_nonneg bound β hbound hdual.2.1, ?_⟩
  intro e f
  change reward e f ≤ min (α e) bound + min (β f) bound
  rcases le_total (α e) bound with hα | hα
  · rcases le_total (β f) bound with hβ | hβ
    · simpa [truncateDual, min_eq_left hα, min_eq_left hβ] using hdual.2.2 e f
    · rw [min_eq_right hβ]
      exact (hreward e f).trans
        (le_add_of_nonneg_left (le_min (hdual.1 e) hbound))
  · have hα' : min (α e) bound = bound := min_eq_right hα
    rw [hα']
    exact (hreward e f).trans (le_add_of_nonneg_right
      (le_min (hdual.2.1 f) hbound))

theorem dualValue_truncateDual_le
    (p : E → ℝ) (q : F → ℝ) (bound : ℝ)
    (α : E → ℝ) (β : F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f) :
    dualValue p q (truncateDual bound α) (truncateDual bound β) ≤
      dualValue p q α β := by
  apply add_le_add <;> apply Finset.sum_le_sum
  · intro e _
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hp e)
  · intro f _
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hq f)

/-- Dual-feasible potentials truncated to the canonical finite coefficient
bound. -/
def boundedDualSet (reward : E → F → ℝ) :
    Set ((E → ℝ) × (F → ℝ)) :=
  {z | DualFeasible reward z.1 z.2 ∧
    (∀ e, z.1 e ≤ rewardBound reward) ∧
    (∀ f, z.2 f ≤ rewardBound reward)}

theorem isClosed_boundedDualSet (reward : E → F → ℝ) :
    IsClosed (boundedDualSet reward) := by
  have hα (e : E) : Continuous (fun z : (E → ℝ) × (F → ℝ) => z.1 e) :=
    (continuous_apply e).comp continuous_fst
  have hβ (f : F) : Continuous (fun z : (E → ℝ) × (F → ℝ) => z.2 f) :=
    (continuous_apply f).comp continuous_snd
  unfold boundedDualSet DualFeasible
  change IsClosed
    (({z : (E → ℝ) × (F → ℝ) | ∀ e, 0 ≤ z.1 e} ∩
        ({z | ∀ f, 0 ≤ z.2 f} ∩
          {z | ∀ e f, reward e f ≤ z.1 e + z.2 f})) ∩
      ({z | ∀ e, z.1 e ≤ rewardBound reward} ∩
        {z | ∀ f, z.2 f ≤ rewardBound reward}))
  have hαnonneg : IsClosed {z : (E → ℝ) × (F → ℝ) | ∀ e, 0 ≤ z.1 e} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun e => isClosed_le
      (continuous_const : Continuous
        (fun _ : (E → ℝ) × (F → ℝ) => (0 : ℝ))) (hα e)
  have hβnonneg : IsClosed {z : (E → ℝ) × (F → ℝ) | ∀ f, 0 ≤ z.2 f} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun f => isClosed_le
      (continuous_const : Continuous
        (fun _ : (E → ℝ) × (F → ℝ) => (0 : ℝ))) (hβ f)
  have hcover : IsClosed
      {z : (E → ℝ) × (F → ℝ) | ∀ e f, reward e f ≤ z.1 e + z.2 f} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro e
    rw [Set.setOf_forall]
    exact isClosed_iInter fun f =>
      isClosed_le
        (continuous_const : Continuous
          (fun _ : (E → ℝ) × (F → ℝ) => reward e f))
        ((hα e).add (hβ f))
  have hαbound : IsClosed
      {z : (E → ℝ) × (F → ℝ) | ∀ e, z.1 e ≤ rewardBound reward} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun e => isClosed_le (hα e)
      (continuous_const : Continuous
        (fun _ : (E → ℝ) × (F → ℝ) => rewardBound reward))
  have hβbound : IsClosed
      {z : (E → ℝ) × (F → ℝ) | ∀ f, z.2 f ≤ rewardBound reward} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun f => isClosed_le (hβ f)
      (continuous_const : Continuous
        (fun _ : (E → ℝ) × (F → ℝ) => rewardBound reward))
  exact (hαnonneg.inter (hβnonneg.inter hcover)).inter (hαbound.inter hβbound)

theorem isCompact_boundedDualSet (reward : E → F → ℝ) :
    IsCompact (boundedDualSet reward) := by
  let lower : (E → ℝ) × (F → ℝ) := (fun _ => 0, fun _ => 0)
  let upper : (E → ℝ) × (F → ℝ) :=
    (fun _ => rewardBound reward, fun _ => rewardBound reward)
  refine (isCompact_Icc (a := lower) (b := upper)).of_isClosed_subset
    (isClosed_boundedDualSet reward) ?_
  intro z hz
  exact ⟨⟨hz.1.1, hz.1.2.1⟩, ⟨hz.2.1, hz.2.2⟩⟩

theorem continuous_dualValue (p : E → ℝ) (q : F → ℝ) :
    Continuous (fun z : (E → ℝ) × (F → ℝ) => dualValue p q z.1 z.2) := by
  apply Continuous.add
  · apply continuous_finsetSum
    intro e _
    exact continuous_const.mul ((continuous_apply e).comp continuous_fst)
  · apply continuous_finsetSum
    intro f _
    exact continuous_const.mul ((continuous_apply f).comp continuous_snd)

/-- Every finite transport dual with nonnegative capacities has an attained
minimum.  Compactness is obtained by truncating potentials at the sum of the
positive reward coefficients. -/
theorem exists_isOptimalDual
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f) :
    ∃ value, IsOptimalDual p q reward value := by
  let bound := rewardBound reward
  let α₀ : E → ℝ := fun _ => bound
  let β₀ : F → ℝ := fun _ => 0
  have hbound : 0 ≤ bound := rewardBound_nonneg reward
  have hdual₀ : DualFeasible reward α₀ β₀ := by
    refine ⟨fun _ => hbound, fun _ => le_rfl, ?_⟩
    intro e f
    simpa [α₀, β₀, bound] using reward_le_rewardBound reward e f
  have hmem₀ : (α₀, β₀) ∈ boundedDualSet reward := by
    refine ⟨hdual₀, fun _ => le_rfl, ?_⟩
    intro f
    exact hbound
  obtain ⟨z, hz, hmin⟩ := (isCompact_boundedDualSet reward).exists_isMinOn
    ⟨(α₀, β₀), hmem₀⟩ (continuous_dualValue p q).continuousOn
  refine ⟨dualValue p q z.1 z.2, ⟨⟨z.1, z.2, hz.1, rfl⟩, ?_⟩⟩
  intro α β hdual
  let α' := truncateDual bound α
  let β' := truncateDual bound β
  have hdual' : DualFeasible reward α' β' :=
    truncateDual_feasible reward bound hbound
      (fun e f => reward_le_rewardBound reward e f) α β hdual
  have hmem' : (α', β') ∈ boundedDualSet reward := by
    refine ⟨hdual', fun e => min_le_right _ _, fun f => min_le_right _ _⟩
  exact (hmin hmem').trans (dualValue_truncateDual_le p q bound α β hp hq)

/-- Weak duality for the row/column-substochastic packing program. -/
theorem rewardValue_le_dualValue
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ)
    (hplan : Feasible p q plan) (hdual : DualFeasible reward α β) :
    rewardValue plan reward ≤ dualValue p q α β := by
  calc
    rewardValue plan reward ≤
        ∑ e, ∑ f, plan e f * (α e + β f) := by
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro f _
      exact mul_le_mul_of_nonneg_left (hdual.2.2 e f) (hplan.1 e f)
    _ = (∑ e, (∑ f, plan e f) * α e) +
        ∑ f, (∑ e, plan e f) * β f := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
    _ ≤ (∑ e, p e * α e) + ∑ f, q f * β f := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro e _
        exact mul_le_mul_of_nonneg_right (hplan.2.1 e) (hdual.1 e)
      · apply Finset.sum_le_sum
        intro f _
        exact mul_le_mul_of_nonneg_right (hplan.2.2 f) (hdual.2.1 f)
    _ = dualValue p q α β := rfl

/-- Complementary slackness for the finite row/column-substochastic transport
program: unused row or column capacity has zero dual price, and every paired
entry with positive mass saturates its dual reward constraint. -/
def ComplementarySlackness
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ) : Prop :=
  (∀ e, (p e - ∑ f, plan e f) * α e = 0) ∧
    (∀ f, (q f - ∑ e, plan e f) * β f = 0) ∧
    ∀ e f, plan e f * (α e + β f - reward e f) = 0

/-- The primal--dual gap is exactly the sum of the three complementary
slackness defects. -/
theorem dualValue_sub_rewardValue_eq_slack
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ) :
    dualValue p q α β - rewardValue plan reward =
      (∑ e, (p e - ∑ f, plan e f) * α e) +
      (∑ f, (q f - ∑ e, plan e f) * β f) +
      ∑ e, ∑ f, plan e f * (α e + β f - reward e f) := by
  have hAlpha : (∑ e, ∑ f, plan e f * α e) =
      ∑ e, (∑ f, plan e f) * α e := by
    apply Finset.sum_congr rfl
    intro e _
    symm
    rw [Finset.sum_mul]
  have hBeta : (∑ e, ∑ f, plan e f * β f) =
      ∑ f, (∑ e, plan e f) * β f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    symm
    rw [Finset.sum_mul]
  unfold dualValue rewardValue
  simp only [sub_mul, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hAlpha, hBeta]
  ring

/-- A feasible primal/dual pair satisfying complementary slackness has equal
objective values. -/
theorem rewardValue_eq_dualValue_of_complementarySlackness
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ)
    (hslack : ComplementarySlackness p q reward plan α β) :
    rewardValue plan reward = dualValue p q α β := by
  have hgap := dualValue_sub_rewardValue_eq_slack p q reward plan α β
  have hzeroRows : (∑ e, (p e - ∑ f, plan e f) * α e) = 0 := by
    exact Finset.sum_eq_zero fun e _ => hslack.1 e
  have hzeroCols : (∑ f, (q f - ∑ e, plan e f) * β f) = 0 := by
    exact Finset.sum_eq_zero fun f _ => hslack.2.1 f
  have hzeroEntries : (∑ e, ∑ f,
      plan e f * (α e + β f - reward e f)) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    exact Finset.sum_eq_zero fun f _ => hslack.2.2 e f
  rw [hzeroRows, hzeroCols, hzeroEntries] at hgap
  linarith

/-- Equality in weak duality forces all complementary-slackness defects to
vanish.  This is the rigidity direction used to characterize optimal finite
transport plans once primal--dual equality is known. -/
theorem complementarySlackness_of_rewardValue_eq_dualValue
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ)
    (hplan : Feasible p q plan) (hdual : DualFeasible reward α β)
    (heq : rewardValue plan reward = dualValue p q α β) :
    ComplementarySlackness p q reward plan α β := by
  let rowDefect : E → ℝ := fun e => (p e - ∑ f, plan e f) * α e
  let columnDefect : F → ℝ := fun f => (q f - ∑ e, plan e f) * β f
  let entryDefect : E → F → ℝ :=
    fun e f => plan e f * (α e + β f - reward e f)
  have hrowNonneg (e : E) : 0 ≤ rowDefect e := by
    exact mul_nonneg (sub_nonneg.mpr (hplan.2.1 e)) (hdual.1 e)
  have hcolumnNonneg (f : F) : 0 ≤ columnDefect f := by
    exact mul_nonneg (sub_nonneg.mpr (hplan.2.2 f)) (hdual.2.1 f)
  have hentryNonneg (e : E) (f : F) : 0 ≤ entryDefect e f := by
    exact mul_nonneg (hplan.1 e f) (sub_nonneg.mpr (hdual.2.2 e f))
  have hgap := dualValue_sub_rewardValue_eq_slack p q reward plan α β
  have hsum :
      (∑ e, rowDefect e) + (∑ f, columnDefect f) +
        ∑ e, ∑ f, entryDefect e f = 0 := by
    rw [heq] at hgap
    simpa [rowDefect, columnDefect, entryDefect] using hgap.symm
  have hrowSumNonneg : 0 ≤ ∑ e, rowDefect e :=
    Finset.sum_nonneg fun e _ => hrowNonneg e
  have hcolumnSumNonneg : 0 ≤ ∑ f, columnDefect f :=
    Finset.sum_nonneg fun f _ => hcolumnNonneg f
  have hentrySumNonneg : 0 ≤ ∑ e, ∑ f, entryDefect e f :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => hentryNonneg e f
  have hrowSum : (∑ e, rowDefect e) = 0 := by linarith
  have hcolumnSum : (∑ f, columnDefect f) = 0 := by linarith
  have hentrySum : (∑ e, ∑ f, entryDefect e f) = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro e
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => hrowNonneg i)).mp hrowSum e (Finset.mem_univ e)
  · intro f
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hcolumnNonneg j)).mp hcolumnSum f (Finset.mem_univ f)
  · intro e f
    have he : (∑ f, entryDefect e f) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => hentryNonneg i j)).mp
          hentrySum e (Finset.mem_univ e)
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hentryNonneg e j)).mp he f (Finset.mem_univ f)

/-- Positive transported mass can occur only on a tight dual constraint. -/
theorem dual_tight_of_plan_pos
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ)
    (hplan : Feasible p q plan) (hdual : DualFeasible reward α β)
    (heq : rewardValue plan reward = dualValue p q α β)
    {e : E} {f : F} (hpos : 0 < plan e f) :
    reward e f = α e + β f := by
  have hslack := (complementarySlackness_of_rewardValue_eq_dualValue
    p q reward plan α β hplan hdual heq).2.2 e f
  have : α e + β f - reward e f = 0 := by
    exact (mul_eq_zero.mp hslack).resolve_left hpos.ne'
  linarith

/-- A row carrying positive dual price must use all of its capacity. -/
theorem row_saturated_of_dual_pos
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ)
    (hplan : Feasible p q plan) (hdual : DualFeasible reward α β)
    (heq : rewardValue plan reward = dualValue p q α β)
    {e : E} (hpos : 0 < α e) :
    ∑ f, plan e f = p e := by
  have hslack := (complementarySlackness_of_rewardValue_eq_dualValue
    p q reward plan α β hplan hdual heq).1 e
  have : p e - ∑ f, plan e f = 0 := by
    exact (mul_eq_zero.mp hslack).resolve_right hpos.ne'
  linarith

/-- A column carrying positive dual price must use all of its capacity. -/
theorem column_saturated_of_dual_pos
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ)
    (hplan : Feasible p q plan) (hdual : DualFeasible reward α β)
    (heq : rewardValue plan reward = dualValue p q α β)
    {f : F} (hpos : 0 < β f) :
    ∑ e, plan e f = q f := by
  have hslack := (complementarySlackness_of_rewardValue_eq_dualValue
    p q reward plan α β hplan hdual heq).2.1 f
  have : q f - ∑ e, plan e f = 0 := by
    exact (mul_eq_zero.mp hslack).resolve_right hpos.ne'
  linarith

/-- Complementary slackness simultaneously certifies global primal and dual
optimality, using only weak duality. -/
theorem optimality_of_complementarySlackness
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ)
    (hplan : Feasible p q plan) (hdual : DualFeasible reward α β)
    (hslack : ComplementarySlackness p q reward plan α β) :
    IsOptimalReward p q reward (rewardValue plan reward) ∧
      IsOptimalDual p q reward (dualValue p q α β) := by
  have heq := rewardValue_eq_dualValue_of_complementarySlackness
    p q reward plan α β hslack
  constructor
  · refine ⟨⟨plan, hplan, rfl⟩, ?_⟩
    intro candidate hcandidate
    rw [heq]
    exact rewardValue_le_dualValue p q reward candidate α β hcandidate hdual
  · refine ⟨⟨α, β, hdual, rfl⟩, ?_⟩
    intro α' β' hdual'
    rw [← heq]
    exact rewardValue_le_dualValue p q reward plan α' β' hplan hdual'

theorem optimalReward_le_optimalDual
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (primalValue dualOptimum : ℝ)
    (hprimal : IsOptimalReward p q reward primalValue)
    (hdual : IsOptimalDual p q reward dualOptimum) :
    primalValue ≤ dualOptimum := by
  obtain ⟨plan, hplan, hplanValue⟩ := hprimal.1
  obtain ⟨α, β, hαβ, hdualValue⟩ := hdual.1
  rw [← hplanValue, ← hdualValue]
  exact rewardValue_le_dualValue p q reward plan α β hplan hαβ

def totalMass (p : E → ℝ) : ℝ := ∑ e, p e

def productRewardNumerator (p : E → ℝ) (q : F → ℝ)
    (reward : E → F → ℝ) : ℝ :=
  ∑ e, ∑ f, p e * q f * reward e f

/-- Residual-product average, set to zero when either residual mass vanishes. -/
noncomputable def meanProductReward (p : E → ℝ) (q : F → ℝ)
    (reward : E → F → ℝ) : ℝ :=
  if totalMass p * totalMass q = 0 then 0
  else productRewardNumerator p q reward / (totalMass p * totalMass q)

/-- A pointwise lower bound on every positively weighted pair passes to the
residual-product average. -/
theorem le_meanProductReward_of_le_on_positive_support
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ) (lower : ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (hP : 0 < totalMass p) (hQ : 0 < totalMass q)
    (hlower : ∀ e f, 0 < p e → 0 < q f → lower ≤ reward e f) :
    lower ≤ meanProductReward p q reward := by
  have hmass : 0 < totalMass p * totalMass q := mul_pos hP hQ
  simp only [meanProductReward, hmass.ne', if_false]
  apply (le_div_iff₀ hmass).2
  calc
    lower * (totalMass p * totalMass q) =
        ∑ e, ∑ f, p e * q f * lower := by
      simp only [totalMass]
      calc
        lower * ((∑ e, p e) * ∑ f, q f) =
            (∑ e, p e) * ((∑ f, q f) * lower) := by ring
        _ = ∑ e, p e * ((∑ f, q f) * lower) := by
          rw [Finset.sum_mul]
        _ = ∑ e, ∑ f, p e * (q f * lower) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = ∑ e, ∑ f, p e * q f * lower := by
          apply Finset.sum_congr rfl
          intro e _
          apply Finset.sum_congr rfl
          intro f _
          ring
    _ ≤ productRewardNumerator p q reward := by
      unfold productRewardNumerator
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro f _
      by_cases hpe : p e = 0
      · simp [hpe]
      by_cases hqf : q f = 0
      · simp [hqf]
      exact mul_le_mul_of_nonneg_left
        (hlower e f (lt_of_le_of_ne (hp e) (Ne.symm hpe))
          (lt_of_le_of_ne (hq f) (Ne.symm hqf)))
        (mul_nonneg (hp e) (hq f))

theorem zero_plan_feasible (p : E → ℝ) (q : F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f) :
    Feasible p q (fun _ _ => 0) := by
  refine ⟨fun _ _ => le_rfl, ?_, ?_⟩
  · intro e
    simpa using hp e
  · intro f
    simpa using hq f

/-- Every finite transport program with nonnegative capacities has an attained
primal optimum. -/
theorem exists_isOptimalReward
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f) :
    ∃ value, IsOptimalReward p q reward value := by
  have hcompact : IsCompact (feasibleSet p q) := isCompact_feasibleSet p q
  have hnonempty : (feasibleSet p q).Nonempty :=
    ⟨fun _ _ => 0, zero_plan_feasible p q hp hq⟩
  obtain ⟨plan, hplan, hmax⟩ :=
    hcompact.exists_isMaxOn hnonempty (continuous_rewardValue reward).continuousOn
  refine ⟨rewardValue plan reward, ⟨⟨plan, hplan, rfl⟩, ?_⟩⟩
  intro candidate hcandidate
  exact hmax hcandidate

/-- Canonical value of the finite primal transport problem. -/
noncomputable def optimalRewardValue
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ) : ℝ :=
  sSup {value | ∃ plan, Feasible p q plan ∧ rewardValue plan reward = value}

/-- The canonical supremum value is the attained finite optimum. -/
theorem optimalRewardValue_isOptimal
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f) :
    IsOptimalReward p q reward (optimalRewardValue p q reward) := by
  obtain ⟨value, hvalue⟩ := exists_isOptimalReward p q reward hp hq
  let values : Set ℝ :=
    {v | ∃ plan, Feasible p q plan ∧ rewardValue plan reward = v}
  have hgreatest : IsGreatest values value := by
    constructor
    · obtain ⟨plan, hplan, hplanValue⟩ := hvalue.1
      exact ⟨plan, hplan, hplanValue⟩
    · rintro candidate ⟨plan, hplan, rfl⟩
      exact hvalue.2 plan hplan
  have heq : optimalRewardValue p q reward = value := by
    exact hgreatest.csSup_eq
  rw [heq]
  exact hvalue

/-- A canonical (classically chosen) optimizer for the finite statewise
transport program.  This is a pointwise choice; no measurability claim is
made here. -/
noncomputable def optimalPlan
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f) : E → F → ℝ :=
  Classical.choose
    (optimalRewardValue_isOptimal p q reward hp hq).1

theorem optimalPlan_feasible
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f) :
    Feasible p q (optimalPlan p q reward hp hq) :=
  (Classical.choose_spec
    (optimalRewardValue_isOptimal p q reward hp hq).1).1

theorem optimalPlan_reward
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f) :
    rewardValue (optimalPlan p q reward hp hq) reward =
      optimalRewardValue p q reward :=
  (Classical.choose_spec
    (optimalRewardValue_isOptimal p q reward hp hq).1).2

/-- Metric drift of a finite coupling plan, expressed relative to the
all-one-sided drift and the paired-jump reward. -/
def coupledDrift (separateDrift : ℝ) (plan reward : E → F → ℝ) : ℝ :=
  separateDrift - rewardValue plan reward

/-- The chosen optimal finite transport plan attains the smallest coupled
drift among all feasible statewise plans. -/
theorem optimalPlan_minimizes_coupledDrift
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (separateDrift : ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f) :
    coupledDrift separateDrift (optimalPlan p q reward hp hq) reward =
        separateDrift - optimalRewardValue p q reward ∧
      ∀ plan, Feasible p q plan →
        coupledDrift separateDrift (optimalPlan p q reward hp hq) reward ≤
          coupledDrift separateDrift plan reward := by
  have hopt := optimalRewardValue_isOptimal p q reward hp hq
  constructor
  · simp [coupledDrift, optimalPlan_reward]
  · intro plan hplan
    unfold coupledDrift
    linarith [hopt.2 plan hplan,
      optimalPlan_reward p q reward hp hq]

theorem optimalReward_nonneg
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ) (value : ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (hopt : IsOptimalReward p q reward value) : 0 ≤ value := by
  have h := hopt.2 (fun _ _ => 0) (zero_plan_feasible p q hp hq)
  simpa [rewardValue] using h

/-- The explicit product plan when the row mass is the smaller mass. -/
noncomputable def rowProductPlan (p : E → ℝ) (q : F → ℝ) : E → F → ℝ :=
  fun e f => p e * q f / totalMass q

/-- The explicit product plan when the column mass is the smaller mass. -/
noncomputable def columnProductPlan (p : E → ℝ) (q : F → ℝ) : E → F → ℝ :=
  fun e f => p e * q f / totalMass p

theorem rowProductPlan_feasible
    (p : E → ℝ) (q : F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (hQ : 0 < totalMass q) (hPQ : totalMass p ≤ totalMass q) :
    Feasible p q (rowProductPlan p q) := by
  have hQ0 : totalMass q ≠ 0 := ne_of_gt hQ
  refine ⟨?_, ?_, ?_⟩
  · intro e f
    exact div_nonneg (mul_nonneg (hp e) (hq f)) hQ.le
  · intro e
    rw [show (∑ f, rowProductPlan p q e f) =
        p e * (∑ f, q f) / totalMass q by
      simp only [rowProductPlan]
      rw [← Finset.sum_div, ← Finset.mul_sum]]
    unfold totalMass at hQ0 ⊢
    field_simp
    exact le_rfl
  · intro f
    rw [show (∑ e, rowProductPlan p q e f) =
        totalMass p * q f / totalMass q by
      simp only [rowProductPlan]
      rw [← Finset.sum_div, ← Finset.sum_mul]
      rfl]
    apply (div_le_iff₀ hQ).2
    nlinarith [mul_le_mul_of_nonneg_right hPQ (hq f)]

theorem columnProductPlan_feasible
    (p : E → ℝ) (q : F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (hP : 0 < totalMass p) (hQP : totalMass q ≤ totalMass p) :
    Feasible p q (columnProductPlan p q) := by
  have hP0 : totalMass p ≠ 0 := ne_of_gt hP
  refine ⟨?_, ?_, ?_⟩
  · intro e f
    exact div_nonneg (mul_nonneg (hp e) (hq f)) hP.le
  · intro e
    rw [show (∑ f, columnProductPlan p q e f) =
        p e * totalMass q / totalMass p by
      simp only [columnProductPlan]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      rfl]
    apply (div_le_iff₀ hP).2
    nlinarith [mul_le_mul_of_nonneg_left hQP (hp e)]
  · intro f
    rw [show (∑ e, columnProductPlan p q e f) =
        (∑ e, p e) * q f / totalMass p by
      simp only [columnProductPlan]
      rw [← Finset.sum_div, ← Finset.sum_mul]]
    unfold totalMass at hP0 ⊢
    field_simp
    exact le_rfl

theorem rowProductPlan_reward
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    :
    rewardValue (rowProductPlan p q) reward =
      productRewardNumerator p q reward / totalMass q := by
  simp only [rewardValue, rowProductPlan, productRewardNumerator]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro f _
  ring

theorem columnProductPlan_reward
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    :
    rewardValue (columnProductPlan p q) reward =
      productRewardNumerator p q reward / totalMass p := by
  simp only [rewardValue, columnProductPlan, productRewardNumerator]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- Universal constructive reward bound from the manuscript's residual-product
plan. -/
theorem universal_constructive_reward_bound
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ) (value : ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (hopt : IsOptimalReward p q reward value) :
    min (totalMass p) (totalMass q) * meanProductReward p q reward ≤ value := by
  by_cases hzero : totalMass p * totalMass q = 0
  · simp [meanProductReward, hzero, optimalReward_nonneg p q reward value hp hq hopt]
  have hP : 0 < totalMass p := by
    have : 0 ≤ totalMass p := Finset.sum_nonneg fun e _ => hp e
    have hne : totalMass p ≠ 0 := by
      intro h
      exact hzero (by rw [h, zero_mul])
    exact lt_of_le_of_ne this hne.symm
  have hQ : 0 < totalMass q := by
    have : 0 ≤ totalMass q := Finset.sum_nonneg fun f _ => hq f
    have hne : totalMass q ≠ 0 := by
      intro h
      exact hzero (by rw [h, mul_zero])
    exact lt_of_le_of_ne this hne.symm
  simp only [meanProductReward, hzero, if_false]
  rcases le_total (totalMass p) (totalMass q) with hPQ | hQP
  · rw [min_eq_left hPQ]
    rw [show totalMass p *
        (productRewardNumerator p q reward / (totalMass p * totalMass q)) =
        productRewardNumerator p q reward / totalMass q by field_simp]
    rw [← rowProductPlan_reward p q reward]
    exact hopt.2 _ (rowProductPlan_feasible p q hp hq hQ hPQ)
  · rw [min_eq_right hQP]
    have heq : totalMass q *
        (productRewardNumerator p q reward / (totalMass p * totalMass q)) =
        productRewardNumerator p q reward / totalMass p := by
      field_simp
    rw [heq, ← columnProductPlan_reward p q reward]
    exact hopt.2 _ (columnProductPlan_feasible p q hp hq hP hQP)

section SameIndex

variable {I : Type*} [Fintype I] [DecidableEq I]

def commonMass (a b : I → ℝ) (i : I) : ℝ := min (a i) (b i)

def residualRow (a b : I → ℝ) (i : I) : ℝ :=
  a i - commonMass a b i

def residualColumn (a b : I → ℝ) (i : I) : ℝ :=
  b i - commonMass a b i

/-- Add the same-edge common mass to a residual shape plan. -/
def augmentDiagonal (a b : I → ℝ) (plan : I → I → ℝ) : I → I → ℝ :=
  fun i j => (if i = j then commonMass a b i else 0) + plan i j

theorem augmentDiagonal_feasible
    (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (plan : I → I → ℝ)
    (hplan : Feasible (residualRow a b) (residualColumn a b) plan) :
    Feasible a b (augmentDiagonal a b plan) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact add_nonneg (by split <;> simp [commonMass, ha, hb]) (hplan.1 i j)
  · intro i
    rw [show (∑ j, augmentDiagonal a b plan i j) =
        commonMass a b i + ∑ j, plan i j by
      unfold augmentDiagonal
      rw [Finset.sum_add_distrib]
      simp]
    have hrow := hplan.2.1 i
    unfold residualRow at hrow
    linarith
  · intro j
    rw [show (∑ i, augmentDiagonal a b plan i j) =
        commonMass a b j + ∑ i, plan i j by
      unfold augmentDiagonal
      rw [Finset.sum_add_distrib]
      simp [eq_comm]]
    have hcol := hplan.2.2 j
    unfold residualColumn at hcol
    linarith

theorem augmentDiagonal_reward
    (a b : I → ℝ) (plan reward : I → I → ℝ) :
    rewardValue (augmentDiagonal a b plan) reward =
      (∑ i, commonMass a b i * reward i i) + rewardValue plan reward := by
  simp only [rewardValue, augmentDiagonal, add_mul, Finset.sum_add_distrib]
  congr 1
  simp

/-- The primal part of the manuscript's canonical transport decomposition:
the full optimum dominates the diagonal common reward plus the residual shape
optimum. -/
theorem canonical_transport_decomposition_lower_bound
    (a b : I → ℝ) (reward : I → I → ℝ) (fullValue shapeValue : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hfull : IsOptimalReward a b reward fullValue)
    (hshape : IsOptimalReward (residualRow a b) (residualColumn a b)
      reward shapeValue) :
    (∑ i, commonMass a b i * reward i i) + shapeValue ≤ fullValue := by
  obtain ⟨plan, hplan, hvalue⟩ := hshape.1
  have hbound := hfull.2 (augmentDiagonal a b plan)
    (augmentDiagonal_feasible a b ha hb plan hplan)
  rw [augmentDiagonal_reward, hvalue] at hbound
  exact hbound

/-- Certificate form of the complete finite canonical decomposition.  A
feasible residual plan and feasible dual potentials satisfying complementary
slackness certify the residual primal/dual equality, and the certified shape
value augments the same-edge diagonal plan inside the full program. -/
theorem canonical_transport_decomposition_of_complementarySlackness
    (a b : I → ℝ) (reward : I → I → ℝ) (fullValue : ℝ)
    (plan : I → I → ℝ) (α β : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hfull : IsOptimalReward a b reward fullValue)
    (hplan : Feasible (residualRow a b) (residualColumn a b) plan)
    (hdual : DualFeasible reward α β)
    (hslack : ComplementarySlackness (residualRow a b)
      (residualColumn a b) reward plan α β) :
    (∑ i, commonMass a b i * reward i i) + rewardValue plan reward ≤
        fullValue ∧
      rewardValue plan reward = dualValue (residualRow a b)
        (residualColumn a b) α β ∧
      IsOptimalReward (residualRow a b) (residualColumn a b)
        reward (rewardValue plan reward) ∧
      IsOptimalDual (residualRow a b) (residualColumn a b)
        reward (rewardValue plan reward) := by
  have hoptimal := optimality_of_complementarySlackness
    (residualRow a b) (residualColumn a b) reward plan α β
      hplan hdual hslack
  have heq := rewardValue_eq_dualValue_of_complementarySlackness
    (residualRow a b) (residualColumn a b) reward plan α β hslack
  refine ⟨?_, heq, hoptimal.1, ?_⟩
  · exact canonical_transport_decomposition_lower_bound a b reward fullValue
      (rewardValue plan reward) ha hb hfull hoptimal.1
  · simpa [heq] using hoptimal.2

/-- Generator-drift consequence of the canonical reward lower bound. -/
theorem canonical_transport_drift_bound
    (separateDrift commonExcessDrift fullDrift diagonalReward shapeValue : ℝ)
    (hcommon : commonExcessDrift = separateDrift - diagonalReward)
    (hfull : fullDrift = separateDrift -
      (diagonalReward + shapeValue)) :
    fullDrift ≤ commonExcessDrift - shapeValue := by
  rw [hcommon, hfull]
  linarith

/-- Pointwise balanced-region improvement obtained by combining the exact
canonical transport decomposition with the residual product-plan reward.
The hypotheses `hcanonical` and `hproduct` are precisely the two finite
transport conclusions proved above; the result packages their uniform use on
a state-space region. -/
theorem balanced_region_contraction
    {X : Type*} (balanced : Set (X × X))
    (distance commonExcessDrift optimalDrift shapeReward
      shapeBalance rateBalance meanShapeReward : X × X → ℝ)
    (beta b0 nu0 s0 : ℝ)
    (hb0 : 0 < b0) (hnu0 : 0 < nu0) (hs0 : 0 < s0)
    (hdistance : ∀ p, 0 ≤ distance p)
    (hbalance : ∀ p ∈ balanced,
      b0 ≤ shapeBalance p ∧ nu0 ≤ rateBalance p ∧
        s0 ≤ meanShapeReward p)
    (hbaseline : ∀ p ∈ balanced,
      commonExcessDrift p ≤ -beta * distance p)
    (hcanonical : ∀ p ∈ balanced,
      optimalDrift p ≤ commonExcessDrift p - shapeReward p)
    (hproduct : ∀ p ∈ balanced,
      (1 / 2 : ℝ) * shapeBalance p * rateBalance p *
          meanShapeReward p * distance p ≤ shapeReward p) :
    (∀ p ∈ balanced,
      optimalDrift p ≤
        -(beta + (1 / 2 : ℝ) * b0 * nu0 * s0) * distance p) ∧
    (((1 / 2 : ℝ) * b0 * nu0 * s0 > -beta) →
      ∀ p ∈ balanced, 0 < distance p → optimalDrift p < 0) := by
  have hgain : ∀ p ∈ balanced,
      (1 / 2 : ℝ) * b0 * nu0 * s0 * distance p ≤ shapeReward p := by
    intro p hp
    rcases hbalance p hp with ⟨hb, hnu, hs⟩
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hshape0 : 0 ≤ shapeBalance p := hb0.le.trans hb
    have hrate0 : 0 ≤ rateBalance p := hnu0.le.trans hnu
    have hmean0 : 0 ≤ meanShapeReward p := hs0.le.trans hs
    have hfirst : (1 / 2 : ℝ) * b0 * nu0 * s0 ≤
        (1 / 2 : ℝ) * shapeBalance p * rateBalance p * meanShapeReward p := by
      gcongr
    exact (mul_le_mul_of_nonneg_right hfirst (hdistance p)).trans
      (hproduct p hp)
  constructor
  · intro p hp
    have hc := hcanonical p hp
    have hb := hbaseline p hp
    have hg := hgain p hp
    calc
      optimalDrift p ≤ commonExcessDrift p - shapeReward p := hc
      _ ≤ (-beta - (1 / 2 : ℝ) * b0 * nu0 * s0) * distance p := by
        nlinarith
      _ = -(beta + (1 / 2 : ℝ) * b0 * nu0 * s0) * distance p := by
        ring
  · intro hstrict p hp hdist
    have hbound := (show ∀ p ∈ balanced,
      optimalDrift p ≤
        -(beta + (1 / 2 : ℝ) * b0 * nu0 * s0) * distance p from by
          intro q hq
          have hc := hcanonical q hq
          have hb := hbaseline q hq
          have hg := hgain q hq
          calc
            optimalDrift q ≤ commonExcessDrift q - shapeReward q := hc
            _ ≤ (-beta - (1 / 2 : ℝ) * b0 * nu0 * s0) * distance q := by
              nlinarith
            _ = -(beta + (1 / 2 : ℝ) * b0 * nu0 * s0) * distance q := by ring) p hp
    have hmargin : 0 < beta + (1 / 2 : ℝ) * b0 * nu0 * s0 := by
      linarith
    exact hbound.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hmargin) hdist)

def diagonalPlan (mass : I → ℝ) : I → I → ℝ :=
  fun i j => if i = j then mass i else 0

theorem diagonalPlan_feasible
    (a b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i ≤ a i) :
    Feasible a b (diagonalPlan b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      simpa [diagonalPlan] using hb i
    · simp [diagonalPlan, hij]
  · intro i
    simpa [diagonalPlan] using hab i
  · intro j
    simp [diagonalPlan, eq_comm]

theorem diagonalPlan_reward (mass : I → ℝ) (reward : I → I → ℝ) :
    rewardValue (diagonalPlan mass) reward = ∑ i, mass i * reward i i := by
  simp [rewardValue, diagonalPlan]

omit [DecidableEq I] in theorem rewardValue_le_diagonalColumn
    (b : I → ℝ) (reward plan : I → I → ℝ)
    (hplan0 : ∀ i j, 0 ≤ plan i j)
    (hcol : ∀ j, ∑ i, plan i j ≤ b j)
    (hdiag0 : ∀ j, 0 ≤ reward j j)
    (hdom : ∀ i j, reward i j ≤ reward j j) :
    rewardValue plan reward ≤ ∑ j, b j * reward j j := by
  rw [rewardValue, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  calc
    ∑ i, plan i j * reward i j ≤ ∑ i, plan i j * reward j j := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hdom i j) (hplan0 i j)
    _ = (∑ i, plan i j) * reward j j := by rw [Finset.sum_mul]
    _ ≤ b j * reward j j := mul_le_mul_of_nonneg_right (hcol j) (hdiag0 j)

omit [DecidableEq I] in theorem rewardValue_le_diagonalRow
    (a : I → ℝ) (reward plan : I → I → ℝ)
    (hplan0 : ∀ i j, 0 ≤ plan i j)
    (hrow : ∀ i, ∑ j, plan i j ≤ a i)
    (hdiag0 : ∀ i, 0 ≤ reward i i)
    (hdom : ∀ i j, reward i j ≤ reward i i) :
    rewardValue plan reward ≤ ∑ i, a i * reward i i := by
  rw [rewardValue]
  apply Finset.sum_le_sum
  intro i _
  calc
    ∑ j, plan i j * reward i j ≤ ∑ j, plan i j * reward i i := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hdom i j) (hplan0 i j)
    _ = (∑ j, plan i j) * reward i i := by rw [Finset.sum_mul]
    _ ≤ a i * reward i i := mul_le_mul_of_nonneg_right (hrow i) (hdiag0 i)

theorem ordered_full_optimum
    (a b : I → ℝ) (reward : I → I → ℝ) (value : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i ≤ a i)
    (hdiag0 : ∀ j, 0 ≤ reward j j)
    (hdom : ∀ i j, reward i j ≤ reward j j)
    (hopt : IsOptimalReward a b reward value) :
    value = ∑ i, b i * reward i i := by
  apply le_antisymm
  · obtain ⟨plan, hfeas, hvalue⟩ := hopt.1
    rw [← hvalue]
    exact rewardValue_le_diagonalColumn b reward plan hfeas.1 hfeas.2.2 hdiag0 hdom
  · rw [← diagonalPlan_reward]
    exact hopt.2 _ (diagonalPlan_feasible a b hb hab)

/-- Symmetric ordered optimum when every row capacity is at most its matching
column capacity. -/
theorem ordered_full_optimum_symmetric
    (a b : I → ℝ) (reward : I → I → ℝ) (value : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hdiag0 : ∀ i, 0 ≤ reward i i)
    (hdom : ∀ i j, reward i j ≤ reward i i)
    (hopt : IsOptimalReward a b reward value) :
    value = ∑ i, a i * reward i i := by
  apply le_antisymm
  · obtain ⟨plan, hfeas, hvalue⟩ := hopt.1
    rw [← hvalue]
    exact rewardValue_le_diagonalRow a reward plan hfeas.1 hfeas.2.1 hdiag0 hdom
  · rw [← diagonalPlan_reward]
    have hdiag : Feasible a b (diagonalPlan a) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        by_cases hij : i = j
        · subst j; simpa [diagonalPlan] using ha i
        · simp [diagonalPlan, hij]
      · intro i; simp [diagonalPlan]
      · intro j; simpa [diagonalPlan, eq_comm] using hab j
    exact hopt.2 _ hdiag

omit [DecidableEq I] in theorem feasible_zero_of_zero_columns
    (p : I → ℝ) (plan : I → I → ℝ)
    (hplan : Feasible p (fun _ => 0) plan) : plan = fun _ _ => 0 := by
  funext i j
  apply le_antisymm
  · have hsingle : plan i j ≤ ∑ k, plan k j := by
      exact Finset.single_le_sum (fun k _ => hplan.1 k j) (Finset.mem_univ i)
    exact hsingle.trans (hplan.2.2 j)
  · exact hplan.1 i j

omit [DecidableEq I] in theorem optimal_zero_of_zero_columns
    (p : I → ℝ) (reward : I → I → ℝ) (value : ℝ)
    (hopt : IsOptimalReward p (fun _ => 0) reward value) : value = 0 := by
  obtain ⟨plan, hplan, hvalue⟩ := hopt.1
  rw [feasible_zero_of_zero_columns p plan hplan] at hvalue
  simpa [rewardValue] using hvalue.symm

/-- Ordered-rate obstruction: when every row capacity dominates its matching
column capacity, the full optimum is exactly diagonal and the residual shape
optimum vanishes. -/
theorem ordered_state_transport_obstruction
    (a b : I → ℝ) (reward : I → I → ℝ) (fullValue shapeValue : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i ≤ a i)
    (hdiag0 : ∀ j, 0 ≤ reward j j)
    (hdom : ∀ i j, reward i j ≤ reward j j)
    (hfull : IsOptimalReward a b reward fullValue)
    (hshape : IsOptimalReward (residualRow a b) (residualColumn a b)
      reward shapeValue) :
    fullValue = ∑ i, b i * reward i i ∧ shapeValue = 0 := by
  refine ⟨ordered_full_optimum a b reward fullValue hb hab hdiag0 hdom hfull, ?_⟩
  have hcol : residualColumn a b = fun _ => 0 := by
    funext i
    simp [residualColumn, commonMass, min_eq_right (hab i)]
  rw [hcol] at hshape
  exact optimal_zero_of_zero_columns _ reward shapeValue hshape

/-- Symmetric ordered-rate obstruction. -/
theorem ordered_state_transport_obstruction_symmetric
    (a b : I → ℝ) (reward : I → I → ℝ) (fullValue shapeValue : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hdiag0 : ∀ i, 0 ≤ reward i i)
    (hdom : ∀ i j, reward i j ≤ reward i i)
    (hfull : IsOptimalReward a b reward fullValue)
    (hshape : IsOptimalReward (residualRow a b) (residualColumn a b)
      reward shapeValue) :
    fullValue = ∑ i, a i * reward i i ∧ shapeValue = 0 := by
  refine ⟨ordered_full_optimum_symmetric a b reward fullValue
    ha hab hdiag0 hdom hfull, ?_⟩
  have hrow : residualRow a b = fun _ => 0 := by
    funext i
    simp [residualRow, commonMass, min_eq_left (hab i)]
  rw [hrow] at hshape
  obtain ⟨plan, hplan, hvalue⟩ := hshape.1
  have hplanZero : plan = fun _ _ => 0 := by
    funext i j
    apply le_antisymm
    · have hsingle : plan i j ≤ ∑ k, plan i k :=
        Finset.single_le_sum (fun k _ => hplan.1 i k) (Finset.mem_univ j)
      exact hsingle.trans (hplan.2.1 i)
    · exact hplan.1 i j
  rw [hplanZero] at hvalue
  simpa [rewardValue] using hvalue.symm

end SameIndex

section ExactOverlapNoGo

variable {W B : Type*} [Fintype W] [DecidableEq W] [PseudoMetricSpace B] [Zero B]

/-- The finite, model-specific ordered-state obstruction: for the exact
overlap reward, coordinatewise domination of the edge rates forces the full
optimal transport reward to be the diagonal common reward and leaves zero
residual shape reward.  The reward domination used here is derived from edge
intersection, not assumed separately. -/
theorem exact_overlap_ordered_transport_obstruction
    (weight : W → ℝ) (hweight : ∀ u, 0 ≤ weight u)
    (x y : W → B)
    (a b : Finset W → ℝ) (fullValue shapeValue : ℝ)
    (hb : ∀ e, 0 ≤ b e) (hab : ∀ e, b e ≤ a e)
    (hfull : IsOptimalReward a b
      (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
      fullValue)
    (hshape : IsOptimalReward (residualRow a b) (residualColumn a b)
      (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
      shapeValue) :
    fullValue = ∑ e, b e *
        Renewal.TransportReward.overlapReward weight dist e e x y ∧
      shapeValue = 0 := by
  exact ordered_state_transport_obstruction a b
    (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
    fullValue shapeValue hb hab
    (fun e => (Renewal.TransportReward.exact_overlap_reward
      weight hweight e e x y).2)
    (fun e f => Renewal.TransportReward.overlapReward_le_right_diagonal
      weight hweight e f x y) hfull hshape

/-- Symmetric model-specific obstruction when every row rate is at most its
matching column rate. -/
theorem exact_overlap_ordered_transport_obstruction_symmetric
    (weight : W → ℝ) (hweight : ∀ u, 0 ≤ weight u)
    (x y : W → B)
    (a b : Finset W → ℝ) (fullValue shapeValue : ℝ)
    (ha : ∀ e, 0 ≤ a e) (hab : ∀ e, a e ≤ b e)
    (hfull : IsOptimalReward a b
      (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
      fullValue)
    (hshape : IsOptimalReward (residualRow a b) (residualColumn a b)
      (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
      shapeValue) :
    fullValue = ∑ e, a e *
        Renewal.TransportReward.overlapReward weight dist e e x y ∧
      shapeValue = 0 := by
  exact ordered_state_transport_obstruction_symmetric a b
    (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
    fullValue shapeValue ha hab
    (fun e => (Renewal.TransportReward.exact_overlap_reward
      weight hweight e e x y).2)
    (fun e f => Renewal.TransportReward.overlapReward_le_left_diagonal
      weight hweight e f x y) hfull hshape

/-- Increasing nonnegative hazards turn coordinatewise ordered ages into the
ordered edge-rate vectors required by the exact OT obstruction.  In
particular, the residual shape optimum exists and is exactly zero. -/
theorem monotone_hazard_zero_shape_reward
    [Preorder B]
    (coefficient : Finset W → ℝ) (hcoefficient : ∀ e, 0 ≤ coefficient e)
    (hazard : B → ℝ) (hhazard : ∀ z, 0 ≤ hazard z)
    (hmono : Monotone hazard)
    (weight : W → ℝ) (hweight : ∀ u, 0 ≤ weight u)
    (x y : W → B) (hxy : ∀ u, x u ≤ y u) :
    let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
      coefficient hazard x e
    let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
      coefficient hazard y e
    ∃ fullValue shapeValue,
      IsOptimalReward a b
          (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
          fullValue ∧
        IsOptimalReward (residualRow a b) (residualColumn a b)
          (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
          shapeValue ∧
        shapeValue = 0 := by
  dsimp only
  let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard x e
  let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard y e
  have ha : ∀ e, 0 ≤ a e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_nonneg
      coefficient hcoefficient hazard hhazard x e
  have hb : ∀ e, 0 ≤ b e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_nonneg
      coefficient hcoefficient hazard hhazard y e
  have hab : ∀ e, a e ≤ b e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_mono
      coefficient hcoefficient hazard hhazard hmono x y hxy e
  obtain ⟨fullValue, hfull⟩ := exists_isOptimalReward a b
    (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y) ha hb
  have hp : ∀ e, 0 ≤ residualRow a b e := by
    intro e
    exact sub_nonneg.mpr (min_le_left _ _)
  have hq : ∀ e, 0 ≤ residualColumn a b e := by
    intro e
    exact sub_nonneg.mpr (min_le_right _ _)
  obtain ⟨shapeValue, hshape⟩ := exists_isOptimalReward
    (residualRow a b) (residualColumn a b)
    (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y) hp hq
  have hzero := (exact_overlap_ordered_transport_obstruction_symmetric
    weight hweight x y a b fullValue shapeValue ha hab hfull hshape).2
  exact ⟨fullValue, shapeValue, hfull, hshape, hzero⟩

/-- Decreasing nonnegative hazards give the reverse ordered edge-rate vector
and the same zero residual shape optimum. -/
theorem antitone_hazard_zero_shape_reward
    [Preorder B]
    (coefficient : Finset W → ℝ) (hcoefficient : ∀ e, 0 ≤ coefficient e)
    (hazard : B → ℝ) (hhazard : ∀ z, 0 ≤ hazard z)
    (hanti : Antitone hazard)
    (weight : W → ℝ) (hweight : ∀ u, 0 ≤ weight u)
    (x y : W → B) (hxy : ∀ u, x u ≤ y u) :
    let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
      coefficient hazard x e
    let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
      coefficient hazard y e
    ∃ fullValue shapeValue,
      IsOptimalReward a b
          (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
          fullValue ∧
        IsOptimalReward (residualRow a b) (residualColumn a b)
          (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
          shapeValue ∧
        shapeValue = 0 := by
  dsimp only
  let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard x e
  let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard y e
  have ha : ∀ e, 0 ≤ a e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_nonneg
      coefficient hcoefficient hazard hhazard x e
  have hb : ∀ e, 0 ≤ b e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_nonneg
      coefficient hcoefficient hazard hhazard y e
  have hba : ∀ e, b e ≤ a e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_antitone
      coefficient hcoefficient hazard hhazard hanti x y hxy e
  obtain ⟨fullValue, hfull⟩ := exists_isOptimalReward a b
    (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y) ha hb
  have hp : ∀ e, 0 ≤ residualRow a b e := by
    intro e
    exact sub_nonneg.mpr (min_le_left _ _)
  have hq : ∀ e, 0 ≤ residualColumn a b e := by
    intro e
    exact sub_nonneg.mpr (min_le_right _ _)
  obtain ⟨shapeValue, hshape⟩ := exists_isOptimalReward
    (residualRow a b) (residualColumn a b)
    (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y) hp hq
  have hzero := (exact_overlap_ordered_transport_obstruction
    weight hweight x y a b fullValue shapeValue hb hba hfull hshape).2
  exact ⟨fullValue, shapeValue, hfull, hshape, hzero⟩

/-- Canonical full transport reward for multiplicative edge rates. -/
noncomputable def multiplicativeFullReward
    (coefficient : Finset W → ℝ) (hazard : B → ℝ) (weight : W → ℝ)
    (x y : W → B) : ℝ :=
  let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard x e
  let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard y e
  optimalRewardValue a b
    (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)

/-- Canonical residual shape reward for multiplicative edge rates. -/
noncomputable def multiplicativeShapeReward
    (coefficient : Finset W → ℝ) (hazard : B → ℝ) (weight : W → ℝ)
    (x y : W → B) : ℝ :=
  let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard x e
  let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard y e
  optimalRewardValue (residualRow a b) (residualColumn a b)
    (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)

theorem multiplicativeShapeReward_isOptimal
    (coefficient : Finset W → ℝ) (hazard : B → ℝ)
    (weight : W → ℝ) (x y : W → B) :
    let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
      coefficient hazard x e
    let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
      coefficient hazard y e
    IsOptimalReward (residualRow a b) (residualColumn a b)
      (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
      (multiplicativeShapeReward coefficient hazard weight x y) := by
  dsimp only
  apply optimalRewardValue_isOptimal
  · intro e
    exact sub_nonneg.mpr (min_le_left _ _)
  · intro e
    exact sub_nonneg.mpr (min_le_right _ _)

/-- On an ordered pair for an increasing hazard, the canonical full reward
is exactly the matching-edge diagonal reward. -/
theorem multiplicativeFullReward_eq_diagonal_of_monotone
    [Preorder B]
    (coefficient : Finset W → ℝ) (hcoefficient : ∀ e, 0 ≤ coefficient e)
    (hazard : B → ℝ) (hhazard : ∀ z, 0 ≤ hazard z)
    (hmono : Monotone hazard)
    (weight : W → ℝ) (hweight : ∀ u, 0 ≤ weight u)
    (x y : W → B) (hxy : ∀ u, x u ≤ y u) :
    multiplicativeFullReward coefficient hazard weight x y =
      ∑ e, Renewal.TransportReward.multiplicativeEdgeRate
        coefficient hazard x e *
          Renewal.TransportReward.overlapReward weight dist e e x y := by
  let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard x e
  let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard y e
  let reward := fun e f => Renewal.TransportReward.overlapReward weight dist e f x y
  have ha : ∀ e, 0 ≤ a e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_nonneg
      coefficient hcoefficient hazard hhazard x e
  have hb : ∀ e, 0 ≤ b e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_nonneg
      coefficient hcoefficient hazard hhazard y e
  have hab : ∀ e, a e ≤ b e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_mono
      coefficient hcoefficient hazard hhazard hmono x y hxy e
  have hfull := optimalRewardValue_isOptimal a b reward ha hb
  have hshape := multiplicativeShapeReward_isOptimal
    coefficient hazard weight x y
  have hresult := (exact_overlap_ordered_transport_obstruction_symmetric
    weight hweight x y a b (optimalRewardValue a b reward)
      (multiplicativeShapeReward coefficient hazard weight x y)
      ha hab hfull hshape).1
  exact hresult

/-- The canonical shape-reward function vanishes on every coordinatewise
ordered pair for an increasing hazard. -/
theorem multiplicativeShapeReward_eq_zero_of_monotone
    [Preorder B]
    (coefficient : Finset W → ℝ) (hcoefficient : ∀ e, 0 ≤ coefficient e)
    (hazard : B → ℝ) (hhazard : ∀ z, 0 ≤ hazard z)
    (hmono : Monotone hazard)
    (weight : W → ℝ) (hweight : ∀ u, 0 ≤ weight u)
    (x y : W → B) (hxy : ∀ u, x u ≤ y u) :
    multiplicativeShapeReward coefficient hazard weight x y = 0 := by
  let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard x e
  let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard y e
  let reward := fun e f => Renewal.TransportReward.overlapReward weight dist e f x y
  have ha : ∀ e, 0 ≤ a e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_nonneg
      coefficient hcoefficient hazard hhazard x e
  have hb : ∀ e, 0 ≤ b e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_nonneg
      coefficient hcoefficient hazard hhazard y e
  have hab : ∀ e, a e ≤ b e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_mono
      coefficient hcoefficient hazard hhazard hmono x y hxy e
  have hfull := optimalRewardValue_isOptimal a b reward ha hb
  have hshape := multiplicativeShapeReward_isOptimal
    coefficient hazard weight x y
  exact (exact_overlap_ordered_transport_obstruction_symmetric
    weight hweight x y a b (optimalRewardValue a b reward)
      (multiplicativeShapeReward coefficient hazard weight x y)
      ha hab hfull hshape).2

/-- The canonical shape-reward function also vanishes on ordered pairs for
a decreasing hazard. -/
theorem multiplicativeShapeReward_eq_zero_of_antitone
    [Preorder B]
    (coefficient : Finset W → ℝ) (hcoefficient : ∀ e, 0 ≤ coefficient e)
    (hazard : B → ℝ) (hhazard : ∀ z, 0 ≤ hazard z)
    (hanti : Antitone hazard)
    (weight : W → ℝ) (hweight : ∀ u, 0 ≤ weight u)
    (x y : W → B) (hxy : ∀ u, x u ≤ y u) :
    multiplicativeShapeReward coefficient hazard weight x y = 0 := by
  let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard x e
  let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
    coefficient hazard y e
  let reward := fun e f => Renewal.TransportReward.overlapReward weight dist e f x y
  have ha : ∀ e, 0 ≤ a e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_nonneg
      coefficient hcoefficient hazard hhazard x e
  have hb : ∀ e, 0 ≤ b e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_nonneg
      coefficient hcoefficient hazard hhazard y e
  have hba : ∀ e, b e ≤ a e := fun e =>
    Renewal.TransportReward.multiplicativeEdgeRate_antitone
      coefficient hcoefficient hazard hhazard hanti x y hxy e
  have hfull := optimalRewardValue_isOptimal a b reward ha hb
  have hshape := multiplicativeShapeReward_isOptimal
    coefficient hazard weight x y
  exact (exact_overlap_ordered_transport_obstruction
    weight hweight x y a b (optimalRewardValue a b reward)
      (multiplicativeShapeReward coefficient hazard weight x y)
      hb hba hfull hshape).2

end ExactOverlapNoGo

section StateSpace

variable {X : Type*} [MetricSpace X]

noncomputable def offDiagonalRewardInf (shapeReward : X → X → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x y : X, x ≠ y ∧
    r = shapeReward x y / dist x y}

/-- A nonnegative shape reward with one distinct zero-reward pair has no
strictly positive state-uniform coercivity constant. -/
theorem offDiagonalRewardInf_eq_zero
    (shapeReward : X → X → ℝ)
    (hshape : ∀ x y, 0 ≤ shapeReward x y)
    (hwitness : ∃ x y : X, x ≠ y ∧ shapeReward x y = 0) :
    offDiagonalRewardInf shapeReward = 0 := by
  let values : Set ℝ := {r : ℝ | ∃ x y : X, x ≠ y ∧
    r = shapeReward x y / dist x y}
  obtain ⟨x, y, hxy, hzero⟩ := hwitness
  have hmem : (0 : ℝ) ∈ values := by
    refine ⟨x, y, hxy, ?_⟩
    simp [hzero]
  have hlower : ∀ r ∈ values, (0 : ℝ) ≤ r := by
    rintro r ⟨a, b, hab, rfl⟩
    exact div_nonneg (hshape a b) dist_nonneg
  change sInf values = 0
  exact le_antisymm (csInf_le ⟨0, hlower⟩ hmem) (le_csInf ⟨0, hmem⟩ hlower)

/-- Ordered pairs with zero residual shape reward occur arbitrarily close to
the diagonal for every increasing multiplicative hazard. -/
theorem monotone_zero_shape_arbitrarily_close
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (coefficient : Finset W → ℝ) (hcoefficient : ∀ e, 0 ≤ coefficient e)
    (hazard : ℝ → ℝ) (hhazard : ∀ z, 0 ≤ hazard z)
    (hmono : Monotone hazard)
    (weight : W → ℝ) (hweight : ∀ u, 0 ≤ weight u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : W → ℝ, x ≠ y ∧ dist x y < ε ∧
      multiplicativeShapeReward coefficient hazard weight x y = 0 := by
  let δ := ε / 2
  let x : W → ℝ := fun _ => 0
  let y : W → ℝ := fun _ => δ
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hxy : x ≠ y := by
    intro h
    have hpoint : (0 : ℝ) = δ := by
      simpa [x, y] using congrFun h (Classical.choice (inferInstance : Nonempty W))
    exact hδ.ne' hpoint.symm
  have hdist : dist x y < ε := by
    rw [show dist x y = dist (0 : ℝ) δ by exact dist_pi_const 0 δ]
    rw [Real.dist_eq]
    simp [δ, abs_of_pos hδ]
    linarith
  have hzero : multiplicativeShapeReward coefficient hazard weight x y = 0 :=
    multiplicativeShapeReward_eq_zero_of_monotone
      coefficient hcoefficient hazard hhazard hmono weight hweight x y
        (fun _ => hδ.le)
  exact ⟨x, y, hxy, hdist, hzero⟩

/-- For an increasing multiplicative hazard, the global off-diagonal
coercivity constant of the canonical residual shape reward is zero. -/
theorem monotone_multiplicativeShapeReward_inf_eq_zero
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (coefficient : Finset W → ℝ) (hcoefficient : ∀ e, 0 ≤ coefficient e)
    (hazard : ℝ → ℝ) (hhazard : ∀ z, 0 ≤ hazard z)
    (hmono : Monotone hazard)
    (weight : W → ℝ) (hweight : ∀ u, 0 ≤ weight u) :
    offDiagonalRewardInf
      (multiplicativeShapeReward coefficient hazard weight) = 0 := by
  apply offDiagonalRewardInf_eq_zero
  · intro x y
    let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
      coefficient hazard x e
    let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
      coefficient hazard y e
    have hp : ∀ e, 0 ≤ residualRow a b e := fun e =>
      sub_nonneg.mpr (min_le_left _ _)
    have hq : ∀ e, 0 ≤ residualColumn a b e := fun e =>
      sub_nonneg.mpr (min_le_right _ _)
    exact optimalReward_nonneg (residualRow a b) (residualColumn a b)
      (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
      (multiplicativeShapeReward coefficient hazard weight x y) hp hq
      (multiplicativeShapeReward_isOptimal
        coefficient hazard weight x y)
  · let x : W → ℝ := fun _ => 0
    let y : W → ℝ := fun _ => 1
    have hxy : x ≠ y := by
      intro h
      have hpoint := congrFun h (Classical.choice (inferInstance : Nonempty W))
      simp [x, y] at hpoint
    have hzero : multiplicativeShapeReward coefficient hazard weight x y = 0 :=
      multiplicativeShapeReward_eq_zero_of_monotone
        coefficient hcoefficient hazard hhazard hmono weight hweight x y
          (fun _ => by simp [x, y])
    exact ⟨x, y, hxy, hzero⟩

/-- Ordered-state no-go theorem for multiplicative reset rates.  It packages
the exact diagonal full optimum, vanishing residual shape reward, arbitrarily
near-diagonal zero-reward pairs, and the resulting zero global coercivity
constant. -/
theorem monotone_multiplicative_ot_no_go
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (coefficient : Finset W → ℝ) (hcoefficient : ∀ e, 0 ≤ coefficient e)
    (hazard : ℝ → ℝ) (hhazard : ∀ z, 0 ≤ hazard z)
    (hmono : Monotone hazard)
    (weight : W → ℝ) (hweight : ∀ u, 0 ≤ weight u) :
    (∀ x y : W → ℝ, (∀ u, x u ≤ y u) →
      multiplicativeFullReward coefficient hazard weight x y =
          ∑ e, Renewal.TransportReward.multiplicativeEdgeRate
            coefficient hazard x e *
              Renewal.TransportReward.overlapReward weight dist e e x y ∧
        multiplicativeShapeReward coefficient hazard weight x y = 0) ∧
      (∀ ε > 0, ∃ x y : W → ℝ, x ≠ y ∧ dist x y < ε ∧
        multiplicativeShapeReward coefficient hazard weight x y = 0) ∧
      offDiagonalRewardInf
        (multiplicativeShapeReward coefficient hazard weight) = 0 := by
  refine ⟨?_, ?_, monotone_multiplicativeShapeReward_inf_eq_zero
    coefficient hcoefficient hazard hhazard hmono weight hweight⟩
  · intro x y hxy
    exact ⟨multiplicativeFullReward_eq_diagonal_of_monotone
      coefficient hcoefficient hazard hhazard hmono weight hweight x y hxy,
      multiplicativeShapeReward_eq_zero_of_monotone
        coefficient hcoefficient hazard hhazard hmono weight hweight x y hxy⟩
  · intro ε hε
    exact monotone_zero_shape_arbitrarily_close
      coefficient hcoefficient hazard hhazard hmono weight hweight hε

/-- The same global obstruction holds for a decreasing multiplicative
hazard. -/
theorem antitone_multiplicativeShapeReward_inf_eq_zero
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (coefficient : Finset W → ℝ) (hcoefficient : ∀ e, 0 ≤ coefficient e)
    (hazard : ℝ → ℝ) (hhazard : ∀ z, 0 ≤ hazard z)
    (hanti : Antitone hazard)
    (weight : W → ℝ) (hweight : ∀ u, 0 ≤ weight u) :
    offDiagonalRewardInf
      (multiplicativeShapeReward coefficient hazard weight) = 0 := by
  apply offDiagonalRewardInf_eq_zero
  · intro x y
    let a := fun e => Renewal.TransportReward.multiplicativeEdgeRate
      coefficient hazard x e
    let b := fun e => Renewal.TransportReward.multiplicativeEdgeRate
      coefficient hazard y e
    have hp : ∀ e, 0 ≤ residualRow a b e := fun e =>
      sub_nonneg.mpr (min_le_left _ _)
    have hq : ∀ e, 0 ≤ residualColumn a b e := fun e =>
      sub_nonneg.mpr (min_le_right _ _)
    exact optimalReward_nonneg (residualRow a b) (residualColumn a b)
      (fun e f => Renewal.TransportReward.overlapReward weight dist e f x y)
      (multiplicativeShapeReward coefficient hazard weight x y) hp hq
      (multiplicativeShapeReward_isOptimal
        coefficient hazard weight x y)
  · let x : W → ℝ := fun _ => 0
    let y : W → ℝ := fun _ => 1
    have hxy : x ≠ y := by
      intro h
      have hpoint := congrFun h (Classical.choice (inferInstance : Nonempty W))
      simp [x, y] at hpoint
    have hzero : multiplicativeShapeReward coefficient hazard weight x y = 0 :=
      multiplicativeShapeReward_eq_zero_of_antitone
        coefficient hcoefficient hazard hhazard hanti weight hweight x y
          (fun _ => by simp [x, y])
    exact ⟨x, y, hxy, hzero⟩

end StateSpace

end Renewal.TransportOptimization
