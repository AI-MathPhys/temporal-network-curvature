import Renewal.TransportReward

/-! # Strong duality for finite transport packing

This module derives the missing finite linear-programming duality theorem from
Sion's minimax theorem.  Both sides are compactified by explicit boxes.  The
box bounds are chosen strictly larger than every reward coefficient and every
capacity; saddle-point optimality then forces primal and dual feasibility.
-/

open scoped BigOperators
open Finset Set

namespace Renewal.TransportOptimization

variable {E F : Type*} [Fintype E] [Fintype F]

abbrev DualPoint (E F : Type*) := (E → ℝ) × (F → ℝ)
abbrev PlanPoint (E F : Type*) := E → F → ℝ

def dualBox (bound : ℝ) : Set (DualPoint E F) :=
  Set.Icc (fun _ => 0, fun _ => 0) (fun _ => bound, fun _ => bound)

def planBox (bound : ℝ) : Set (PlanPoint E F) :=
  Set.Icc (fun _ _ => 0) (fun _ _ => bound)

def transportLagrangian
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (z : DualPoint E F) (plan : PlanPoint E F) : ℝ :=
  dualValue p q z.1 z.2 + rewardValue plan reward -
    (∑ e, (∑ f, plan e f) * z.1 e) -
    ∑ f, (∑ e, plan e f) * z.2 f

theorem continuous_transportLagrangian_left
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (plan : PlanPoint E F) :
    Continuous (fun z : DualPoint E F => transportLagrangian p q reward z plan) := by
  unfold transportLagrangian dualValue rewardValue
  fun_prop

theorem continuous_transportLagrangian_right
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (z : DualPoint E F) :
    Continuous (transportLagrangian p q reward z) := by
  unfold transportLagrangian dualValue rewardValue
  fun_prop

theorem transportLagrangian_left_affine
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (plan : PlanPoint E F) (x y : DualPoint E F)
    (a b : ℝ) (hab : a + b = 1) :
    transportLagrangian p q reward (a • x + b • y) plan =
      a * transportLagrangian p q reward x plan +
        b * transportLagrangian p q reward y plan := by
  have hconstant : rewardValue plan reward =
      a * rewardValue plan reward + b * rewardValue plan reward := by
    calc
      rewardValue plan reward = (a + b) * rewardValue plan reward := by rw [hab, one_mul]
      _ = _ := by ring
  unfold transportLagrangian dualValue
  nth_rewrite 1 [hconstant]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have sum_inner_E (c : ℝ) (u v : E → ℝ) :
      (∑ i, u i * (c * v i)) = c * ∑ i, u i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  have sum_inner_F (c : ℝ) (u v : F → ℝ) :
      (∑ i, u i * (c * v i)) = c * ∑ i, u i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [sum_inner_E a p x.1, sum_inner_E b p y.1,
    sum_inner_F a q x.2, sum_inner_F b q y.2,
    sum_inner_E a (fun e ↦ ∑ f, plan e f) x.1,
    sum_inner_E b (fun e ↦ ∑ f, plan e f) y.1,
    sum_inner_F a (fun f ↦ ∑ e, plan e f) x.2,
    sum_inner_F b (fun f ↦ ∑ e, plan e f) y.2]
  ring

theorem transportLagrangian_right_affine
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (z : DualPoint E F) (x y : PlanPoint E F)
    (a b : ℝ) (hab : a + b = 1) :
    transportLagrangian p q reward z (a • x + b • y) =
      a * transportLagrangian p q reward z x +
        b * transportLagrangian p q reward z y := by
  have hconstant : dualValue p q z.1 z.2 =
      a * dualValue p q z.1 z.2 + b * dualValue p q z.1 z.2 := by
    calc
      dualValue p q z.1 z.2 = (a + b) * dualValue p q z.1 z.2 := by rw [hab, one_mul]
      _ = _ := by ring
  unfold transportLagrangian rewardValue
  nth_rewrite 1 [hconstant]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]
  have ha_left (u v : ℝ) : a * u * v = a * (u * v) := by ring
  have hb_left (u v : ℝ) : b * u * v = b * (u * v) := by ring
  simp only [ha_left, hb_left, ← Finset.mul_sum]
  ring

omit [Fintype E] [Fintype F] in theorem convex_dualBox (bound : ℝ) :
    Convex ℝ (dualBox (E := E) (F := F) bound) :=
  convex_Icc _ _

omit [Fintype E] [Fintype F] in theorem convex_planBox (bound : ℝ) :
    Convex ℝ (planBox (E := E) (F := F) bound) :=
  convex_Icc _ _

omit [Fintype E] [Fintype F] in theorem compact_dualBox (bound : ℝ) :
    IsCompact (dualBox (E := E) (F := F) bound) :=
  isCompact_Icc

omit [Fintype E] [Fintype F] in theorem compact_planBox (bound : ℝ) :
    IsCompact (planBox (E := E) (F := F) bound) :=
  isCompact_Icc

theorem exists_transport_saddle
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (dualBound planBound : ℝ) (hdualBound : 0 ≤ dualBound)
    (hplanBound : 0 ≤ planBound) :
    ∃ z ∈ dualBox (E := E) (F := F) dualBound,
      ∃ plan ∈ planBox (E := E) (F := F) planBound,
        IsSaddlePointOn
          (dualBox (E := E) (F := F) dualBound)
          (planBox (E := E) (F := F) planBound)
          (transportLagrangian p q reward) z plan := by
  have hdualNonempty : (dualBox (E := E) (F := F) dualBound).Nonempty := by
    refine ⟨(fun _ => 0, fun _ => 0), ?_, ?_⟩
    · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · exact ⟨fun _ => hdualBound, fun _ => hdualBound⟩
  have hplanNonempty : (planBox (E := E) (F := F) planBound).Nonempty := by
    exact ⟨fun _ _ => 0, ⟨le_rfl, fun _ _ => hplanBound⟩⟩
  apply Sion.exists_isSaddlePointOn hdualNonempty (convex_dualBox dualBound)
    (compact_dualBox dualBound)
  · intro plan hplan
    exact (continuous_transportLagrangian_left p q reward plan).lowerSemicontinuous
      |>.lowerSemicontinuousOn _
  · intro plan hplan
    refine (show ConvexOn ℝ (dualBox (E := E) (F := F) dualBound)
      (fun z => transportLagrangian p q reward z plan) from ⟨convex_dualBox dualBound, ?_⟩).quasiconvexOn
    intro x hx y hy a b ha hb hab
    simpa only [smul_eq_mul] using
      (transportLagrangian_left_affine p q reward plan x y a b hab).le
  · exact convex_planBox planBound
  · exact hplanNonempty
  · exact compact_planBox planBound
  · intro z hz
    exact (continuous_transportLagrangian_right p q reward z).upperSemicontinuous
      |>.upperSemicontinuousOn _
  · intro z hz
    refine (show ConcaveOn ℝ (planBox (E := E) (F := F) planBound)
      (transportLagrangian p q reward z) from ⟨convex_planBox planBound, ?_⟩).quasiconcaveOn
    intro x hx y hy a b ha hb hab
    simpa only [smul_eq_mul] using
      (transportLagrangian_right_affine p q reward z x y a b hab).ge

def strongDualBound (reward : E → F → ℝ) : ℝ := rewardBound reward + 1

def strongPlanBound (p : E → ℝ) (q : F → ℝ) : ℝ :=
  totalMass p + totalMass q + 1

theorem reward_lt_strongDualBound (reward : E → F → ℝ) (e : E) (f : F) :
    reward e f < strongDualBound reward := by
  unfold strongDualBound
  linarith [reward_le_rewardBound reward e f]

theorem sum_update_univ {I : Type*} [Fintype I] [DecidableEq I]
    (g : I → ℝ) (i : I) (value : ℝ) :
    (∑ j, Function.update g i value j) = (∑ j, g j) + value - g i := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  rw [← Finset.sum_erase_add (Finset.univ) g (Finset.mem_univ i)]
  ring

theorem sum₂_update_univ [DecidableEq E] [DecidableEq F]
    (g : E → F → ℝ) (e : E) (f : F) (value : ℝ) :
    (∑ i, ∑ j, Function.update g e (Function.update (g e) f value) i j) =
      (∑ i, ∑ j, g i j) + value - g e f := by
  have hrow : (∑ j, Function.update (g e) f value j) =
      (∑ j, g e j) + value - g e f := sum_update_univ (g e) f value
  have houter : (fun i ↦ ∑ j, Function.update g e (Function.update (g e) f value) i j) =
      Function.update (fun i ↦ ∑ j, g i j) e ((∑ j, g e j) + value - g e f) := by
    funext i
    by_cases hie : i = e
    · subst i
      simp [hrow]
    · simp [Function.update, hie]
  rw [houter, sum_update_univ]
  ring

theorem transportLagrangian_update_alpha
    [DecidableEq E]
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ) (e : E) (value : ℝ) :
    transportLagrangian p q reward (Function.update α e value, β) plan =
      transportLagrangian p q reward (α, β) plan +
        (p e - ∑ f, plan e f) * (value - α e) := by
  unfold transportLagrangian dualValue
  have hpUpdate : (fun i ↦ p i * Function.update α e value i) =
      Function.update (fun i ↦ p i * α i) e (p e * value) := by
    funext i
    by_cases hie : i = e <;> simp [Function.update, *]
  have hrowUpdate : (fun i ↦ (∑ f, plan i f) * Function.update α e value i) =
      Function.update (fun i ↦ (∑ f, plan i f) * α i) e
        ((∑ f, plan e f) * value) := by
    funext i
    by_cases hie : i = e <;> simp [Function.update, *]
  rw [hpUpdate, sum_update_univ, hrowUpdate, sum_update_univ]
  ring

theorem transportLagrangian_update_beta
    [DecidableEq F]
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ) (f : F) (value : ℝ) :
    transportLagrangian p q reward (α, Function.update β f value) plan =
      transportLagrangian p q reward (α, β) plan +
        (q f - ∑ e, plan e f) * (value - β f) := by
  unfold transportLagrangian dualValue
  have hqUpdate : (fun j ↦ q j * Function.update β f value j) =
      Function.update (fun j ↦ q j * β j) f (q f * value) := by
    funext j
    by_cases hjf : j = f <;> simp [Function.update, *]
  have hcolUpdate : (fun j ↦ (∑ e, plan e j) * Function.update β f value j) =
      Function.update (fun j ↦ (∑ e, plan e j) * β j) f
        ((∑ e, plan e f) * value) := by
    funext j
    by_cases hjf : j = f <;> simp [Function.update, *]
  rw [hqUpdate, sum_update_univ, hcolUpdate, sum_update_univ]
  ring

theorem transportLagrangian_update_plan
    [DecidableEq E] [DecidableEq F]
    (p : E → ℝ) (q : F → ℝ) (reward plan : E → F → ℝ)
    (α : E → ℝ) (β : F → ℝ) (e : E) (f : F) (value : ℝ) :
    transportLagrangian p q reward (α, β)
        (Function.update plan e (Function.update (plan e) f value)) =
      transportLagrangian p q reward (α, β) plan +
        (value - plan e f) * (reward e f - α e - β f) := by
  unfold transportLagrangian rewardValue
  let updated := Function.update plan e (Function.update (plan e) f value)
  have hreward : (∑ i, ∑ j, updated i j * reward i j) =
      (∑ i, ∑ j, plan i j * reward i j) +
        value * reward e f - plan e f * reward e f := by
    have hmatrix : (fun i j ↦ updated i j * reward i j) =
        Function.update (fun i j ↦ plan i j * reward i j) e
          (Function.update (fun j ↦ plan e j * reward e j) f (value * reward e f)) := by
      funext i j
      by_cases hie : i = e
      · subst i
        by_cases hjf : j = f <;> simp [updated, Function.update, hjf]
      · simp [updated, Function.update, hie]
    have hsum := congrArg (fun h : E → F → ℝ ↦ ∑ i, ∑ j, h i j) hmatrix
    exact hsum.trans (sum₂_update_univ
      (fun i j ↦ plan i j * reward i j) e f (value * reward e f))
  have hrow : (∑ i, (∑ j, updated i j) * α i) =
      (∑ i, (∑ j, plan i j) * α i) + value * α e - plan e f * α e := by
    simp only [Finset.sum_mul]
    have hmatrix : (fun i j ↦ updated i j * α i) =
        Function.update (fun i j ↦ plan i j * α i) e
          (Function.update (fun j ↦ plan e j * α e) f (value * α e)) := by
      funext i j
      by_cases hie : i = e
      · subst i
        by_cases hjf : j = f <;> simp [updated, Function.update, hjf]
      · simp [updated, Function.update, hie]
    have hsum := congrArg (fun h : E → F → ℝ ↦ ∑ i, ∑ j, h i j) hmatrix
    exact hsum.trans (sum₂_update_univ
      (fun i j ↦ plan i j * α i) e f (value * α e))
  have hcol : (∑ j, (∑ i, updated i j) * β j) =
      (∑ j, (∑ i, plan i j) * β j) + value * β f - plan e f * β f := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun j i ↦ plan i j * β j)]
    have hmatrix : (fun i j ↦ updated i j * β j) =
        Function.update (fun i j ↦ plan i j * β j) e
          (Function.update (fun j ↦ plan e j * β j) f (value * β f)) := by
      funext i j
      by_cases hie : i = e
      · subst i
        by_cases hjf : j = f <;> simp [updated, Function.update, hjf]
      · simp [updated, Function.update, hie]
    have hsum := congrArg (fun h : E → F → ℝ ↦ ∑ i, ∑ j, h i j) hmatrix
    exact hsum.trans (sum₂_update_univ
      (fun i j ↦ plan i j * β j) e f (value * β f))
  change dualValue p q α β + (∑ i, ∑ j, updated i j * reward i j) -
      (∑ i, (∑ j, updated i j) * α i) -
      (∑ j, (∑ i, updated i j) * β j) = _
  rw [hreward, hrow, hcol]
  ring

theorem capacity_lt_strongPlanBound_left
    (p : E → ℝ) (q : F → ℝ) (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (e : E) : p e < strongPlanBound p q := by
  have hpe : p e ≤ totalMass p := by
    exact Finset.single_le_sum (fun i _ ↦ hp i) (Finset.mem_univ e)
  have hqsum : 0 ≤ totalMass q := Finset.sum_nonneg fun f _ ↦ hq f
  unfold strongPlanBound
  linarith

theorem capacity_lt_strongPlanBound_right
    (p : E → ℝ) (q : F → ℝ) (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (f : F) : q f < strongPlanBound p q := by
  have hqf : q f ≤ totalMass q := by
    exact Finset.single_le_sum (fun j _ ↦ hq j) (Finset.mem_univ f)
  have hpsum : 0 ≤ totalMass p := Finset.sum_nonneg fun e _ ↦ hp e
  unfold strongPlanBound
  linarith

omit [Fintype E] [Fintype F] in theorem update_alpha_mem_dualBox [DecidableEq E]
    {bound : ℝ} {z : DualPoint E F} (hz : z ∈ dualBox bound)
    (hbound : 0 ≤ bound) (e : E) :
    (Function.update z.1 e bound, z.2) ∈ dualBox bound := by
  rcases hz with ⟨hz0, hzB⟩
  refine ⟨⟨?_, hz0.2⟩, ⟨?_, hzB.2⟩⟩
  · intro i
    by_cases hie : i = e
    · simp [Function.update, hie, hbound]
    · simpa [Function.update, hie] using hz0.1 i
  · intro i
    by_cases hie : i = e
    · simp [Function.update, hie]
    · simpa [Function.update, hie] using hzB.1 i

omit [Fintype E] [Fintype F] in theorem update_beta_mem_dualBox [DecidableEq F]
    {bound : ℝ} {z : DualPoint E F} (hz : z ∈ dualBox bound)
    (hbound : 0 ≤ bound) (f : F) :
    (z.1, Function.update z.2 f bound) ∈ dualBox bound := by
  rcases hz with ⟨hz0, hzB⟩
  refine ⟨⟨hz0.1, ?_⟩, ⟨hzB.1, ?_⟩⟩
  · intro j
    by_cases hjf : j = f
    · simp [Function.update, hjf, hbound]
    · simpa [Function.update, hjf] using hz0.2 j
  · intro j
    by_cases hjf : j = f
    · simp [Function.update, hjf]
    · simpa [Function.update, hjf] using hzB.2 j

omit [Fintype E] [Fintype F] in theorem update_plan_mem_planBox
    [DecidableEq E] [DecidableEq F]
    {bound value : ℝ} {plan : PlanPoint E F} (hplan : plan ∈ planBox bound)
    (hvalue0 : 0 ≤ value) (hvalueB : value ≤ bound) (e : E) (f : F) :
    Function.update plan e (Function.update (plan e) f value) ∈ planBox bound := by
  rcases hplan with ⟨h0, hB⟩
  refine ⟨?_, ?_⟩ <;> intro i j
  · by_cases hie : i = e
    · subst i
      by_cases hjf : j = f
      · simpa [Function.update, hjf] using hvalue0
      · simpa [Function.update, hjf] using h0 e j
    · simpa [Function.update, hie] using h0 i j
  · by_cases hie : i = e
    · subst i
      by_cases hjf : j = f
      · simpa [Function.update, hjf] using hvalueB
      · simpa [Function.update, hjf] using hB e j
    · simpa [Function.update, hie] using hB i j

theorem primal_feasible_of_transport_saddle
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (z : DualPoint E F) (plan : PlanPoint E F)
    (hz : z ∈ dualBox (strongDualBound reward))
    (hplan : plan ∈ planBox (strongPlanBound p q))
    (hsaddle : IsSaddlePointOn (dualBox (strongDualBound reward))
      (planBox (strongPlanBound p q)) (transportLagrangian p q reward) z plan) :
    Feasible p q plan := by
  classical
  have hdualBound : 0 ≤ strongDualBound reward := by
    unfold strongDualBound
    linarith [rewardBound_nonneg reward]
  have hplanBound : 0 ≤ strongPlanBound p q := by
    have hpSum : 0 ≤ totalMass p := Finset.sum_nonneg fun e _ ↦ hp e
    have hqSum : 0 ≤ totalMass q := Finset.sum_nonneg fun f _ ↦ hq f
    unfold strongPlanBound
    linarith
  refine ⟨hplan.1, ?_, ?_⟩
  · intro e
    by_contra hrow
    have hrow' : p e < ∑ f, plan e f := lt_of_not_ge hrow
    have hAlphaEq : z.1 e = strongDualBound reward := by
      by_contra hne
      have hAlphaLt : z.1 e < strongDualBound reward :=
        lt_of_le_of_ne (hz.2.1 e) hne
      have hs := hsaddle
        (Function.update z.1 e (strongDualBound reward), z.2)
        (update_alpha_mem_dualBox hz hdualBound e) plan hplan
      rw [transportLagrangian_update_alpha] at hs
      nlinarith
    have hrowZero : ∀ f, plan e f = 0 := by
      intro f
      have hnonneg := hplan.1 e f
      by_contra hne
      have hpos : 0 < plan e f := lt_of_le_of_ne hnonneg (Ne.symm hne)
      have hcoeff : reward e f - z.1 e - z.2 f < 0 := by
        rw [hAlphaEq]
        have hzBeta : 0 ≤ z.2 f := hz.1.2 f
        linarith [reward_lt_strongDualBound reward e f]
      let plan' := Function.update plan e (Function.update (plan e) f 0)
      have hplan' : plan' ∈ planBox (strongPlanBound p q) :=
        update_plan_mem_planBox hplan le_rfl hplanBound e f
      have hs := hsaddle z hz plan' hplan'
      rw [show plan' = Function.update plan e (Function.update (plan e) f 0) from rfl,
        transportLagrangian_update_plan] at hs
      nlinarith
    have : (∑ f, plan e f) = 0 := Finset.sum_eq_zero fun f _ ↦ hrowZero f
    rw [this] at hrow'
    linarith [hp e]
  · intro f
    by_contra hcol
    have hcol' : q f < ∑ e, plan e f := lt_of_not_ge hcol
    have hBetaEq : z.2 f = strongDualBound reward := by
      by_contra hne
      have hBetaLt : z.2 f < strongDualBound reward :=
        lt_of_le_of_ne (hz.2.2 f) hne
      have hs := hsaddle
        (z.1, Function.update z.2 f (strongDualBound reward))
        (update_beta_mem_dualBox hz hdualBound f) plan hplan
      rw [transportLagrangian_update_beta] at hs
      nlinarith
    have hcolZero : ∀ e, plan e f = 0 := by
      intro e
      have hnonneg := hplan.1 e f
      by_contra hne
      have hpos : 0 < plan e f := lt_of_le_of_ne hnonneg (Ne.symm hne)
      have hcoeff : reward e f - z.1 e - z.2 f < 0 := by
        rw [hBetaEq]
        have hzAlpha : 0 ≤ z.1 e := hz.1.1 e
        linarith [reward_lt_strongDualBound reward e f]
      let plan' := Function.update plan e (Function.update (plan e) f 0)
      have hplan' : plan' ∈ planBox (strongPlanBound p q) :=
        update_plan_mem_planBox hplan le_rfl hplanBound e f
      have hs := hsaddle z hz plan' hplan'
      rw [show plan' = Function.update plan e (Function.update (plan e) f 0) from rfl,
        transportLagrangian_update_plan] at hs
      nlinarith
    have : (∑ e, plan e f) = 0 := Finset.sum_eq_zero fun e _ ↦ hcolZero e
    rw [this] at hcol'
    linarith [hq f]

theorem dual_feasible_of_transport_saddle
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (z : DualPoint E F) (plan : PlanPoint E F)
    (hz : z ∈ dualBox (strongDualBound reward))
    (hplan : plan ∈ planBox (strongPlanBound p q))
    (hsaddle : IsSaddlePointOn (dualBox (strongDualBound reward))
      (planBox (strongPlanBound p q)) (transportLagrangian p q reward) z plan) :
    DualFeasible reward z.1 z.2 := by
  classical
  have hprimal := primal_feasible_of_transport_saddle p q reward hp hq z plan hz hplan hsaddle
  have hplanBound : 0 ≤ strongPlanBound p q := by
    have hpSum : 0 ≤ totalMass p := Finset.sum_nonneg fun e _ ↦ hp e
    have hqSum : 0 ≤ totalMass q := Finset.sum_nonneg fun f _ ↦ hq f
    unfold strongPlanBound
    linarith
  refine ⟨hz.1.1, hz.1.2, ?_⟩
  intro e f
  by_contra hconstraint
  have hcoeff : 0 < reward e f - z.1 e - z.2 f := by
    linarith
  let plan' := Function.update plan e
    (Function.update (plan e) f (strongPlanBound p q))
  have hplan' : plan' ∈ planBox (strongPlanBound p q) :=
    update_plan_mem_planBox hplan hplanBound le_rfl e f
  have hs := hsaddle z hz plan' hplan'
  rw [show plan' = Function.update plan e
      (Function.update (plan e) f (strongPlanBound p q)) from rfl,
    transportLagrangian_update_plan] at hs
  have hentryBound : plan e f ≤ strongPlanBound p q := hplan.2 e f
  have hentryEq : plan e f = strongPlanBound p q := by
    nlinarith
  have hentryCapacity : plan e f ≤ p e := by
    calc
      plan e f ≤ ∑ j, plan e j :=
        Finset.single_le_sum (fun j _ ↦ hprimal.1 e j) (Finset.mem_univ f)
      _ ≤ p e := hprimal.2.1 e
  rw [hentryEq] at hentryCapacity
  linarith [capacity_lt_strongPlanBound_left p q hp hq e]

theorem saddle_objective_equality
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (z : DualPoint E F) (plan : PlanPoint E F)
    (hz : z ∈ dualBox (strongDualBound reward))
    (hplan : plan ∈ planBox (strongPlanBound p q))
    (hsaddle : IsSaddlePointOn (dualBox (strongDualBound reward))
      (planBox (strongPlanBound p q)) (transportLagrangian p q reward) z plan) :
    rewardValue plan reward = dualValue p q z.1 z.2 := by
  have hprimal := primal_feasible_of_transport_saddle p q reward hp hq z plan hz hplan hsaddle
  have hdual := dual_feasible_of_transport_saddle p q reward hp hq z plan hz hplan hsaddle
  have hdualBound : 0 ≤ strongDualBound reward := by
    unfold strongDualBound
    linarith [rewardBound_nonneg reward]
  have hplanBound : 0 ≤ strongPlanBound p q := by
    have hpSum : 0 ≤ totalMass p := Finset.sum_nonneg fun e _ ↦ hp e
    have hqSum : 0 ≤ totalMass q := Finset.sum_nonneg fun f _ ↦ hq f
    unfold strongPlanBound
    linarith
  have hzeroDual : ((fun _ ↦ 0, fun _ ↦ 0) : DualPoint E F) ∈
      dualBox (strongDualBound reward) := by
    exact ⟨⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
      ⟨fun _ ↦ hdualBound, fun _ ↦ hdualBound⟩⟩
  have hzeroPlan : (fun _ _ ↦ 0 : PlanPoint E F) ∈ planBox (strongPlanBound p q) :=
    ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ hplanBound⟩
  have hLleReward := hsaddle (fun _ ↦ 0, fun _ ↦ 0) hzeroDual plan hplan
  have hDualLeL := hsaddle z hz (fun _ _ ↦ 0) hzeroPlan
  have hRewardLeDual := rewardValue_le_dualValue p q reward plan z.1 z.2 hprimal hdual
  simp only [transportLagrangian, dualValue, rewardValue, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, sub_zero] at hLleReward hDualLeL
  unfold rewardValue dualValue at hRewardLeDual ⊢
  linarith

/-- Strong duality for every finite row/column-substochastic transport packing
program with nonnegative capacities.  The witnesses simultaneously attain the
primal maximum and dual minimum and satisfy complementary slackness. -/
theorem finite_transport_strong_duality
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f) :
    ∃ plan α β,
      Feasible p q plan ∧ DualFeasible reward α β ∧
      rewardValue plan reward = dualValue p q α β ∧
      IsOptimalReward p q reward (rewardValue plan reward) ∧
      IsOptimalDual p q reward (dualValue p q α β) ∧
      ComplementarySlackness p q reward plan α β := by
  have hdualBound : 0 ≤ strongDualBound reward := by
    unfold strongDualBound
    linarith [rewardBound_nonneg reward]
  have hplanBound : 0 ≤ strongPlanBound p q := by
    have hpSum : 0 ≤ totalMass p := Finset.sum_nonneg fun e _ ↦ hp e
    have hqSum : 0 ≤ totalMass q := Finset.sum_nonneg fun f _ ↦ hq f
    unfold strongPlanBound
    linarith
  obtain ⟨z, hz, plan, hplan, hsaddle⟩ := exists_transport_saddle
    p q reward (strongDualBound reward) (strongPlanBound p q) hdualBound hplanBound
  have hprimal := primal_feasible_of_transport_saddle p q reward hp hq z plan hz hplan hsaddle
  have hdual := dual_feasible_of_transport_saddle p q reward hp hq z plan hz hplan hsaddle
  have heq := saddle_objective_equality p q reward hp hq z plan hz hplan hsaddle
  have hslack := complementarySlackness_of_rewardValue_eq_dualValue
    p q reward plan z.1 z.2 hprimal hdual heq
  have hoptimal := optimality_of_complementarySlackness
    p q reward plan z.1 z.2 hprimal hdual hslack
  exact ⟨plan, z.1, z.2, hprimal, hdual, heq,
    hoptimal.1, hoptimal.2, hslack⟩

theorem finite_transport_optimal_values_eq
    (p : E → ℝ) (q : F → ℝ) (reward : E → F → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ f, 0 ≤ q f)
    (primalValue dualValue' : ℝ)
    (hprimal : IsOptimalReward p q reward primalValue)
    (hdual : IsOptimalDual p q reward dualValue') :
    primalValue = dualValue' := by
  obtain ⟨plan, α, β, hplan, hαβ, heq, hplanOpt, hdualOpt, hslack⟩ :=
    finite_transport_strong_duality p q reward hp hq
  obtain ⟨plan', hplan', hplanValue⟩ := hprimal.1
  obtain ⟨α', β', hdual', hdualValue⟩ := hdual.1
  have hprimalEq : primalValue = rewardValue plan reward := by
    apply le_antisymm
    · rw [← hplanValue]
      exact hplanOpt.2 plan' hplan'
    · exact hprimal.2 plan hplan
  have hdualEq : dualValue' = dualValue p q α β := by
    apply le_antisymm
    · exact hdual.2 α β hαβ
    · rw [← hdualValue]
      exact hdualOpt.2 α' β' hdual'
  rw [hprimalEq, hdualEq, heq]

section SameIndex

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Complete finite canonical decomposition: the residual shape program has
attained equal primal and dual values, a complementary-slackness certificate,
and its value augments the common diagonal reward inside the full program. -/
theorem canonical_transport_decomposition
    (a b : I → ℝ) (reward : I → I → ℝ) (fullValue : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hfull : IsOptimalReward a b reward fullValue) :
    ∃ plan α β,
      Feasible (residualRow a b) (residualColumn a b) plan ∧
      DualFeasible reward α β ∧
      rewardValue plan reward =
        dualValue (residualRow a b) (residualColumn a b) α β ∧
      IsOptimalReward (residualRow a b) (residualColumn a b)
        reward (rewardValue plan reward) ∧
      IsOptimalDual (residualRow a b) (residualColumn a b)
        reward (rewardValue plan reward) ∧
      ComplementarySlackness (residualRow a b) (residualColumn a b)
        reward plan α β ∧
      (∑ i, commonMass a b i * reward i i) + rewardValue plan reward ≤ fullValue := by
  have hp : ∀ i, 0 ≤ residualRow a b i := fun i ↦
    sub_nonneg.mpr (min_le_left _ _)
  have hq : ∀ i, 0 ≤ residualColumn a b i := fun i ↦
    sub_nonneg.mpr (min_le_right _ _)
  obtain ⟨plan, α, β, hplan, hdual, heq, hplanOpt, hdualOpt, hslack⟩ :=
    finite_transport_strong_duality (residualRow a b) (residualColumn a b)
      reward hp hq
  have hlower := canonical_transport_decomposition_lower_bound a b reward fullValue
    (rewardValue plan reward) ha hb hfull hplanOpt
  have hdualOpt' : IsOptimalDual (residualRow a b) (residualColumn a b)
      reward (rewardValue plan reward) := by
    simpa [heq] using hdualOpt
  exact ⟨plan, α, β, hplan, hdual, heq, hplanOpt, hdualOpt', hslack, hlower⟩

/-- The complete manuscript proposition in one declaration: the residual
packing optimum has its finite dual formula, augments the diagonal common
mass inside the full optimum, and yields the stated full-versus-common/excess
generator drift inequality. -/
theorem canonical_transport_decomposition_and_drift
    (a b : I → ℝ) (reward : I → I → ℝ) (fullValue : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hfull : IsOptimalReward a b reward fullValue) :
    ∃ plan α β,
      Feasible (residualRow a b) (residualColumn a b) plan ∧
      DualFeasible reward α β ∧
      rewardValue plan reward =
        dualValue (residualRow a b) (residualColumn a b) α β ∧
      IsOptimalReward (residualRow a b) (residualColumn a b)
        reward (rewardValue plan reward) ∧
      IsOptimalDual (residualRow a b) (residualColumn a b)
        reward (rewardValue plan reward) ∧
      ComplementarySlackness (residualRow a b) (residualColumn a b)
        reward plan α β ∧
      (∑ i, commonMass a b i * reward i i) + rewardValue plan reward ≤ fullValue ∧
      ∀ separateDrift commonExcessDrift fullDrift,
        commonExcessDrift = separateDrift -
          (∑ i, commonMass a b i * reward i i) →
        fullDrift = separateDrift -
          ((∑ i, commonMass a b i * reward i i) + rewardValue plan reward) →
        fullDrift ≤ commonExcessDrift - rewardValue plan reward := by
  obtain ⟨plan, α, β, hplan, hdual, heq, hplanOpt, hdualOpt, hslack, hlower⟩ :=
    canonical_transport_decomposition a b reward fullValue ha hb hfull
  refine ⟨plan, α, β, hplan, hdual, heq, hplanOpt, hdualOpt, hslack, hlower, ?_⟩
  intro separateDrift commonExcessDrift fullDrift hcommon hfullDrift
  exact canonical_transport_drift_bound separateDrift commonExcessDrift fullDrift
    (∑ i, commonMass a b i * reward i i) (rewardValue plan reward)
    hcommon hfullDrift

end SameIndex

end Renewal.TransportOptimization
